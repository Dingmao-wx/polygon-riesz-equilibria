import Polygon.General
import Mathlib.MeasureTheory.Function.Jacobian

/-! The sign transition of a right-sided fractional integral. On the positive
tail we translate the integration variable. On the negative part a strict
inequality holds on a whole interval, so continuity of the integrand is not
required. -/

noncomputable section
open Real MeasureTheory Set

namespace Polygon.Riesz

private theorem integral_pos_Ioi {f : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d) (hi : IntegrableOn f (Ioi 0))
    (hn : ∀ t : ℝ, 0 < t → 0 ≤ f t) (hp : ∀ t : ℝ, 0 < t → t < d → 0 < f t) :
    0 < ∫ t in Ioi (0 : ℝ), f t := by
  have hae : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))]
      with t ht using hn t ht
  apply (setIntegral_pos_iff_support_of_nonneg_ae hae hi).mpr
  have sub : Ioo 0 d ⊆ Function.support f ∩ Ioi 0 :=
    fun t ht => ⟨(hp t ht.1 ht.2).ne', ht.1⟩
  apply lt_of_lt_of_le _ (measure_mono sub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr hd

private theorem tail_shift {k : ℝ → ℝ} (hk : ∀ t : ℝ, 0 < t → 0 < k t)
    (hm : AntitoneOn k (Ioi 0)) {q : ℝ → ℝ} {x y : ℝ}
    (hxy : x < y) (hg : ∀ u : ℝ, x < u → u ≤ y → q u ≤ 0)
    (hi : IntegrableOn (fun t : ℝ => k t * q (x + t)) (Ioi 0))
    (hj : IntegrableOn (fun t : ℝ => k t * q (y + t)) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), max (k t * q (x + t)) 0) ≤
      ∫ t in Ioi (0 : ℝ), max (k t * q (y + t)) 0 := by
  let w (t : ℝ) := t + (y - x)
  let F (t : ℝ) := max (k t * q (x + t)) 0
  have hw : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt w 1 (Ioi 0) t := by
    intro t _
    exact ((hasDerivAt_id' t).add_const (y - x)).hasDerivWithinAt
  have hinj : InjOn w (Ioi 0) := fun _ _ _ _ he => add_right_cancel he
  have hsub : w '' Ioi 0 ⊆ Ioi 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact add_pos ht (sub_pos.mpr hxy)
  have hzero : ∀ t ∈ Ioi 0 \ w '' Ioi 0, F t = 0 := by
    rintro t ⟨ht, hnt⟩
    change 0 < t at ht
    apply max_eq_right
    apply mul_nonpos_of_nonneg_of_nonpos ((hk t ht).le)
    refine hg _ (by linarith) (le_of_not_gt ?_)
    intro h
    exact hnt ⟨t - (y - x), show 0 < t - (y - x) by linarith, sub_add_cancel _ _⟩
  have hfi : IntegrableOn F (Ioi 0) := Integrable.pos_part hi
  have hfi' := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hw hinj F).mp (hfi.mono_set hsub)
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi hsub hzero,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hw hinj F]
  apply setIntegral_mono_on hfi' (Integrable.pos_part hj) measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  dsimp only [F, w]
  rw [abs_one, one_smul, show x + (t + (y - x)) = y + t by ring]
  have hw' : t ≤ t + (y - x) := by linarith
  rcases le_total 0 (q (y + t)) with h|h
  · exact max_le_max (mul_le_mul_of_nonneg_right
      (hm ht (ht.trans_le hw') hw') h) le_rfl
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos
        ((hk _ (ht.trans_le hw')).le) h)]
    exact le_max_right _ _

/-- A nonnegative value of the transform forces all later values to be positive.
The hypothesis on q only constrains pairs whose right endpoint is nonpositive. -/
theorem transfer_kernel {k : ℝ → ℝ} (hk : ∀ t : ℝ, 0 < t → 0 < k t)
    (hm : AntitoneOn k (Ioi 0)) {q : ℝ → ℝ}
    (hi : ∀ z, 1 < z → IntegrableOn (fun t : ℝ => k t * q (z + t)) (Ioi 0))
    (hs : ∀ {x y}, 1 < x → x < y → q y ≤ 0 → q x < q y)
    {x y : ℝ} (hx : 1 < x) (hxy : x < y)
    (h : 0 ≤ ∫ t in Ioi (0:ℝ), k t * q (x + t)) :
    0 < ∫ t in Ioi (0:ℝ), k t * q (y + t) := by
  have hy := hx.trans hxy
  by_cases hq : 0 ≤ q y
  · have hp (t : ℝ) (ht : 0 < t) : 0 < k t * q (y + t) := by
      refine mul_pos (hk t ht) (lt_of_not_ge ?_)
      intro hy'
      exact not_le_of_gt (hs hy (lt_add_of_pos_right y ht) hy') (hy'.trans hq)
    exact integral_pos_Ioi zero_lt_one (hi y hy) (fun t ht => (hp t ht).le)
      (fun t ht _ => hp t ht)
  have hqy := lt_of_not_ge hq
  have hg (z : ℝ) (hxz : x < z) (hzy : z ≤ y) : q z < 0 := by
    rcases hzy.eq_or_lt with rfl|hlt
    · exact hqy
    · exact (hs (hx.trans hxz) hlt hqy.le).trans hqy
  let A (z t : ℝ) := k t * q (z + t)
  let P (z t : ℝ) := max (A z t) 0
  let N (z t : ℝ) := max (-A z t) 0
  have ip (z : ℝ) (hz : 1 < z) : IntegrableOn (P z) (Ioi 0) :=
    Integrable.pos_part (hi z hz)
  have ine (z : ℝ) (hz : 1 < z) : IntegrableOn (N z) (Ioi 0) :=
    Integrable.neg_part (hi z hz)
  have hpmono : (∫ t in Ioi (0:ℝ), P x t) ≤ ∫ t in Ioi (0:ℝ), P y t :=
    tail_shift hk hm hxy (fun u hu hv => (hg u hu hv).le) (hi x hx) (hi y hy)
  have hnm : (∫ t in Ioi (0:ℝ), N y t) < ∫ t in Ioi (0:ℝ), N x t := by
    have hlt (t : ℝ) (ht : 0 < t) (he : q (y + t) ≤ 0) : N y t < N x t := by
      have hpow := hk t ht
      have hA : A x t < A y t := mul_lt_mul_of_pos_left
        (hs (by linarith : 1 < x + t) (by linarith : x + t < y + t) he) hpow
      have hN : A y t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpow.le he
      unfold N
      rw [max_eq_left (neg_nonneg.mpr hN)]
      exact (neg_lt_neg hA).trans_le (le_max_left _ _)
    have hz (t : ℝ) (ht : 0 < t) (he : 0 ≤ q (y + t)) : N y t = 0 :=
      max_eq_right (neg_nonpos.mpr (mul_nonneg ((hk t ht).le) he))
    apply sub_pos.mp
    rw [← integral_sub (ine x hx) (ine y hy)]
    apply integral_pos_Ioi (sub_pos.mpr hxy) (Integrable.sub (ine x hx) (ine y hy))
    · intro t ht
      apply sub_nonneg.mpr
      rcases le_total (q (y + t)) 0 with he|he
      · exact (hlt t ht he).le
      · rw [hz t ht he]
        exact le_max_right _ _
    · intro t ht ht'
      apply sub_pos.mpr
      rcases le_total (q (y + t)) 0 with he|he
      · exact hlt t ht he
      · rw [hz t ht he]
        have hn : A x t < 0 := mul_neg_of_pos_of_neg (hk t ht)
          (hg (x+t) (by linarith) (by linarith))
        exact (neg_pos.mpr hn).trans_le (le_max_left _ _)
  have split (z : ℝ) (hz : 1 < z) :
      (∫ t in Ioi (0:ℝ), k t * q (z + t)) =
      (∫ t in Ioi (0:ℝ), P z t) - ∫ t in Ioi (0:ℝ), N z t := by
    rw [← integral_sub (ip z hz) (ine z hz)]
    apply integral_congr_ae
    filter_upwards with t
    change A z t = max (A z t) 0 - max (-A z t) 0
    rcases le_total 0 (A z t) with ht | ht
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]
      ring
  rw [split x hx] at h
  rw [split y hy]
  linarith

theorem transfer' {b : ℝ} (hb : 0 < b) {q : ℝ → ℝ}
    (hi : ∀ z, 1 < z → IntegrableOn (fun t : ℝ => t^(-b) * q (z + t)) (Ioi 0))
    (hs : ∀ {x y}, 1 < x → x < y → q y ≤ 0 → q x < q y)
    {x y : ℝ} (hx : 1 < x) (hxy : x < y)
    (h : 0 ≤ ∫ t in Ioi (0:ℝ), t^(-b) * q (x + t)) :
    0 < ∫ t in Ioi (0:ℝ), t^(-b) * q (y + t) :=
  transfer_kernel (k := fun t : ℝ => t^(-b)) (fun _ ht => Real.rpow_pos_of_pos ht _)
    (fun _ hx _ _ h => Real.rpow_le_rpow_of_nonpos hx h (neg_nonpos.mpr hb.le)) hi hs hx hxy h

theorem transfer {b : ℝ} (hb : 0 < b) {q : ℝ → ℝ} (_hc : ContinuousOn q (Ioi 1))
    (hi : ∀ z, 1 < z → IntegrableOn (fun t : ℝ => t^(-b) * q (z + t)) (Ioi 0))
    (hs : ∀ {x y}, 1 < x → x < y → q y ≤ 0 → q x < q y)
    {x y : ℝ} (hx : 1 < x) (hxy : x < y)
    (h : 0 ≤ ∫ t in Ioi (0:ℝ), t^(-b) * q (x + t)) :
    0 < ∫ t in Ioi (0:ℝ), t^(-b) * q (y + t) :=
  transfer' hb hi hs hx hxy h

end Polygon.Riesz
