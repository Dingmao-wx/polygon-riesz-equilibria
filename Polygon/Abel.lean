import Polygon.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The right-sided Abel transform evaluated using the quadratic substitution.
The positive tail is compared by transport and the negative part by pointwise
monotonicity. This only requires monotonicity on the negative interval. -/

noncomputable section
open Real MeasureTheory Set

namespace Polygon

/-- The contribution of a nonnegative tail increases under transport toward it.
No monotonicity assumption on the values within the tail is needed. -/
private theorem abel_tail_mono {f : ℝ → ℝ} {x y : ℝ}
    (hxy : x < y) (hn : ∀ u, 0 ≤ f u) (hz : ∀ u, x ≤ u → u ≤ y → f u = 0)
    (hi : Integrable (fun t : ℝ => f (x + t^2)))
    (hj : Integrable (fun t : ℝ => f (y + t^2))) :
    (∫ t : ℝ, f (x + t^2)) ≤ ∫ t : ℝ, f (y + t^2) := by
  have ev (z : ℝ) : (∫ t : ℝ, f (z + t^2)) =
      2 * ∫ t in Ioi (0 : ℝ), f (z + t^2) := by
    refine Eq.trans ?_ (integral_comp_abs (f := fun t : ℝ => f (z + t^2)))
    apply integral_congr_ae
    filter_upwards with t
    rw [sq_abs]
  rw [ev x, ev y]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let w (t : ℝ) := √(y - x + t^2)
  have hd : 0 < y - x := sub_pos.mpr hxy
  have hw (t : ℝ) : 0 < w t := sqrt_pos.2 (by positivity)
  have hws (t : ℝ) : w t ^ 2 = y - x + t^2 := sq_sqrt (by positivity)
  have derivW : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt w (t / w t) (Ioi 0) t := by
    intro t _
    have h : HasDerivAt (fun s : ℝ => y - x + s^2) (2*t) t := by
      simpa using ((hasDerivAt_id' t).pow 2).const_add (y - x)
    convert (h.sqrt (by dsimp; positivity)).hasDerivWithinAt using 1
    dsimp [w]
    ring
  have injW : InjOn w (Ioi 0) := by
    intro t ht s hs he
    change 0 < t at ht
    change 0 < s at hs
    have ht2 := hws t
    rw [he, hws] at ht2
    nlinarith
  have subW : w '' Ioi 0 ⊆ Ioi 0 := by
    rintro _ ⟨t, _, rfl⟩
    exact hw t
  have zeroW : ∀ t ∈ Ioi 0 \ w '' Ioi 0, f (x + t^2) = 0 := by
    rintro t ⟨ht, hnt⟩
    change 0 < t at ht
    refine hz _ (by nlinarith) (le_of_not_gt ?_)
    intro h
    have h' : 0 < x + t^2 - y := sub_pos.mpr h
    apply hnt
    refine ⟨√(x + t^2 - y), sqrt_pos.mpr h', ?_⟩
    unfold w
    rw [sq_sqrt h'.le, show y - x + (x + t^2 - y) = t^2 by ring, sqrt_sq ht.le]
  let F (t : ℝ) := f (x + t^2)
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi subW zeroW,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi derivW injW F]
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi derivW injW F).mp hi.integrableOn
  apply setIntegral_mono_on hint hj.integrableOn measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  have hw1 : t / w t ≤ 1 := by
    apply (div_le_iff₀ (hw t)).mpr
    rw [one_mul]
    exact le_sqrt_of_sq_le (by linarith)
  have he : x + w t ^ 2 = y + t^2 := by rw [hws]; ring
  dsimp only [F]
  rw [smul_eq_mul, he, abs_of_pos (div_pos ht (hw t))]
  exact mul_le_of_le_one_left (hn _) hw1

/-- Once the Abel transform reaches zero it stays strictly positive. -/
theorem abel_transfer {q : ℝ → ℝ} {a x y : ℝ} (ha : 1 < a)
    (hc : ContinuousOn q (Ioi 1)) (hm : StrictMonoOn q (Ioo 1 a))
    (hn : ∀ z, 1 < z → z < a → q z < 0) (hz : q a = 0)
    (hp : ∀ z, a < z → 0 < q z)
    (hi : ∀ z, 1 < z → Integrable (fun t : ℝ => q (z + t^2)))
    (hx : 1 < x) (hxy : x < y) (h : 0 ≤ ∫ t : ℝ, q (x + t^2)) :
    0 < ∫ t : ℝ, q (y + t^2) := by
  have hy : 1 < y := hx.trans hxy
  have hq (z : ℝ) (hza : a ≤ z) : 0 ≤ q z := by
    rcases hza.eq_or_lt with h'|h'
    · rw [← h', hz]
    · exact (hp _ h').le
  have cont (z : ℝ) (hz : 1 < z) : Continuous (fun t : ℝ => q (z + t^2)) := by
    apply hc.comp_continuous (f := fun t : ℝ => z + t^2) (by fun_prop)
    intro t
    change 1 < z + t^2
    nlinarith
  by_cases hya : a ≤ y
  · refine integral_pos_of_integrable_nonneg_nonzero
      (cont y (ha.trans_le hya)) (hi y hy) ?_ (x := 1) ?_
    · exact fun t => hq _ (by nlinarith)
    · exact (hp _ (by norm_num; linarith)).ne'
  have hya' : y < a := lt_of_not_ge hya
  have hxa := hxy.trans hya'
  let P (z : ℝ) := max (q z) 0
  let N (z : ℝ) := max (-q z) 0
  have hpmono : (∫ t : ℝ, P (x + t^2)) ≤ ∫ t : ℝ, P (y + t^2) := by
    refine abel_tail_mono hxy (fun z => le_max_right _ _) ?_
      (hi x hx).pos_part (hi y hy).pos_part
    intro u hxu huy
    exact max_eq_right (hn _ (hx.trans_le hxu) (huy.trans_lt hya')).le
  have hnm : (∫ t : ℝ, N (y + t^2)) < ∫ t : ℝ, N (x + t^2) := by
    let diff (t : ℝ) := N (x + t^2) - N (y + t^2)
    have c : Continuous diff := ((cont x hx).neg.max continuous_const).sub
      ((cont y hy).neg.max continuous_const)
    have i : Integrable diff := (hi x hx).neg_part.sub (hi y hy).neg_part
    have nn : 0 ≤ diff := by
      intro t
      change 0 ≤ N (x + t^2) - N (y + t^2)
      apply sub_nonneg.mpr
      by_cases hyt : a ≤ y + t^2
      · unfold N
        rw [max_eq_right (neg_nonpos.mpr (hq _ hyt))]
        exact le_max_right _ _
      · have eq : q (x + t^2) < q (y + t^2) :=
          hm ⟨by nlinarith, by linarith⟩ ⟨by nlinarith, by linarith⟩ (by linarith)
        exact max_le_max (neg_le_neg eq.le) le_rfl
    have nz : diff 0 ≠ 0 := by
      simp only [diff, N, zero_pow (by decide : 2 ≠ 0), add_zero,
        max_eq_left (neg_nonneg.mpr (hn x hx hxa).le),
        max_eq_left (neg_nonneg.mpr (hn y hy hya').le)]
      exact (sub_pos.mpr (neg_lt_neg (hm ⟨hx, hxa⟩ ⟨hy, hya'⟩ hxy))).ne'
    have hpos := integral_pos_of_integrable_nonneg_nonzero c i nn nz
    apply sub_pos.mp
    rw [← integral_sub (hi x hx).neg_part (hi y hy).neg_part]
    exact hpos
  have split (z : ℝ) (hz : 1 < z) :
      (∫ t : ℝ, q (z + t^2)) = (∫ t : ℝ, P (z + t^2)) - ∫ t : ℝ, N (z + t^2) := by
    rw [← integral_sub (hi z hz).pos_part (hi z hz).neg_part]
    apply integral_congr_ae
    filter_upwards with t
    rcases le_total 0 (q (z + t^2)) with ht | ht
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]
      ring
  rw [split x hx] at h
  rw [split y hy]
  linarith

end Polygon
