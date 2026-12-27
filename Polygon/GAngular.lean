import Polygon.General
import Polygon.PoissonSign
import Polygon.GMoments

noncomputable section
open Real Finset MeasureTheory Filter

namespace Polygon.Riesz

private def sample (n : ℕ) := (π / 2) / n

/-- The sample at the quarter period controls the coefficient on every ray. -/
private def AngularBound (n : ℕ) (f : ℝ → ℝ) : Prop :=
  0 < f (sample n) ∧ ∀ θ, (sin (n*θ) = 0 → f θ = 0) ∧
    (sin (n*θ)^2 / 4) * f (sample n) ≤ sin (n*θ) * f θ

private theorem angularBound_scale {n : ℕ} {f g : ℝ → ℝ} {k : ℝ}
    (hk : 0 < k) (he : ∀ θ, f θ = k * g θ) (hg : AngularBound n g) :
    AngularBound n f := by
  unfold AngularBound
  simp_rw [he]
  refine ⟨mul_pos hk hg.1, fun θ => ⟨fun h => by rw [(hg.2 θ).1 h, mul_zero], ?_⟩⟩
  rw [mul_left_comm _ k, mul_left_comm (sin _) k]
  exact mul_le_mul_of_nonneg_left (hg.2 θ).2 hk.le

private theorem resolvent_deriv {n : ℕ} (hn : 3 ≤ n) {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    (∑ j ∈ range n, sin (θ - angle n j) / (cosh u - c n θ j)^2) =
      n * sinh (n*u) * (sinh u * n) / (sinh u * (cosh (n*u) - cos (n*θ)))^2 *
        sin (n*θ) := by
  have hnu : 0 < (n:ℝ)*u := by positivity
  have hd : 0 < sinh u * (cosh (n*u) - cos (n*θ)) :=
    mul_pos (sinh_pos_iff.mpr hu)
      (sub_pos.mpr ((cos_le_one _).trans_lt (Real.one_lt_cosh.mpr hnu.ne')))
  have hleft : HasDerivAt (fun t => g n t (cosh u))
      (-(∑ j ∈ range n, sin (θ - angle n j) / (cosh u - c n θ j)^2)) θ := by
    rw [← Finset.sum_neg_distrib]
    apply HasDerivAt.sum (A := fun j t => 1 / (cosh u - c n t j))
    intro j _
    have hne : cosh u - cos (θ - angle n j) ≠ 0 :=
      sub_ne_zero.mpr ((cos_le_one _).trans_lt (Real.one_lt_cosh.mpr hu.ne')).ne'
    have hh := ((hasDerivAt_id' θ).sub_const (angle n j)).cos.const_sub (cosh u)
    convert (hasDerivAt_const θ (1:ℝ)).div hh hne using 1
    simp [c, neg_div]
  have hd' := ((((hasDerivAt_id' θ).const_mul (n:ℝ)).cos.const_sub (cosh (n*u))).const_mul (sinh u))
  have hright := (hasDerivAt_const θ ((n:ℝ) * sinh (n*u))).div hd' hd.ne'
  simp_rw [g_formula hn _ _ hu] at hleft
  have h := hleft.unique hright
  rw [← neg_inj, h]
  ring

private theorem angularBound_resolvent {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 1 < x) :
    AngularBound n (fun θ => ∑ j ∈ range n, sin (θ - angle n j) / (x - c n θ j)^2) := by
  have hn0 : (0:ℝ) < n := by positivity
  have hsq : 0 < x ^ 2 - 1 := by nlinarith
  let u := arsinh (√(x^2-1))
  have hu : 0 < u := arsinh_pos_iff.mpr (Real.sqrt_pos.mpr hsq)
  have heq : cosh u = x := by
    unfold u
    rw [cosh_arsinh, Real.sq_sqrt hsq.le, add_sub_cancel,
      Real.sqrt_sq (by linarith : 0 ≤ x)]
  have hnu : 0 < (n:ℝ)*u := mul_pos hn0 hu
  have hs := sinh_pos_iff.mpr hu
  have hsn := sinh_pos_iff.mpr hnu
  have hcn := Real.one_lt_cosh.mpr hnu.ne'
  have h₀ : n * sample n = π / 2 := by unfold sample; field_simp; ring
  unfold AngularBound
  dsimp only
  simp_rw [← heq, resolvent_deriv hn hu]
  rw [h₀, cos_pi_div_two, sin_pi_div_two, sub_zero, mul_one]
  let B := sinh u * cosh (n*u)
  let A := (n:ℝ) * sinh (n*u) * (sinh u * n)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := mul_pos hs (by linarith)
  refine ⟨by positivity, fun θ => ⟨fun h => by rw [h, mul_zero], ?_⟩⟩
  let d := sinh u * (cosh (n*u) - cos (n*θ))
  have hd : 0 < d := mul_pos hs (sub_pos.mpr ((cos_le_one _).trans_lt hcn))
  have hdB : d ≤ 2 * B := by
    unfold d B
    rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [neg_one_le_cos (n*θ)]) hs.le
  change sin (n*θ)^2 / 4 * (A / B^2) ≤ sin (n*θ) * (A / d^2 * sin (n*θ))
  calc
    _ = sin (n*θ)^2 * (A / (2*B)^2) := by rw [mul_pow]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ sin (n*θ)^2 * (A / d^2) := by gcongr
    _ = _ := by ring

private theorem angularBound_shift {n : ℕ} (hn : 3 ≤ n) {r t w : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (ht : 0 ≤ t) (hw : 0 < w) :
    AngularBound n (fun θ => ∑ j ∈ range n,
      sin (θ - angle n j) * (w / (D n θ r j + t)^2)) := by
  let x := (1 + r^2 + t) / (2*r)
  have hx : 1 < x := by
    unfold x
    rw [lt_div_iff₀ (by positivity : 0 < 2*r)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  refine angularBound_scale (k := w / (2*r)^2) (by positivity) ?_ (angularBound_resolvent hn hx)
  intro θ
  dsimp only
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  have heq : D n θ r j + t = 2*r * (x - c n θ j) := by
    unfold D x
    field_simp
    ring
  rw [heq, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem angularBound_integral {n : ℕ} {S : ℝ → ℝ → ℝ}
    (hi : ∀ θ, IntegrableOn (S θ) (Set.Ioi 0))
    (hs : ∀ t : ℝ, 0 < t → AngularBound n (fun θ => S θ t)) :
    AngularBound n (fun θ => ∫ t in Set.Ioi (0:ℝ), S θ t) := by
  refine ⟨?_, fun θ => ⟨?_, ?_⟩⟩
  · have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] S (sample n) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact (hs t ht).1.le
    apply (setIntegral_pos_iff_support_of_nonneg_ae hnn (hi _)).2
    apply lt_of_lt_of_le (b := volume (Set.Ioi (0:ℝ)))
    · simp
    · exact measure_mono (fun t ht => ⟨(hs t ht).1.ne', ht⟩)
  · intro h
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun t ht => ((hs t ht).2 θ).1 h
  · rw [← integral_const_mul, ← integral_const_mul]
    apply integral_mono_ae (Integrable.const_mul (hi _) _) (Integrable.const_mul (hi _) _)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact ((hs t ht).2 θ).2

private theorem angularBound_angular {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ}
    (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    AngularBound n (fun θ => angular b n θ r) := by
  have hd (θ : ℝ) (j : ℕ) : 0 < D n θ r j := by
    have hj : c n θ j ≤ 1 := cos_le_one _
    unfold D
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  rcases hb1.eq_or_lt with h | h
  · subst b
    have hs := angularBound_shift hn hr hr1 (le_refl 0) zero_lt_one
    unfold angular
    simpa only [show (-(1:ℝ)-1) = -((2:ℕ) : ℝ) by norm_num, Real.rpow_neg (hd _ _).le,
      Real.rpow_natCast, add_zero, one_div] using hs
  let f (θ : ℝ) (j : ℕ) (t : ℝ) := sin (θ - angle n j) * (t^(-b) / (D n θ r j + t)^2)
  let S (θ : ℝ) (t : ℝ) := ∑ j ∈ range n, f θ j t
  have hf (θ : ℝ) : ∀ j ∈ range n, Integrable (f θ j) (volume.restrict (Set.Ioi 0)) :=
    fun j _ => Integrable.const_mul (mom2_int hb h (hd θ j)) _
  have hS : AngularBound n (fun θ => ∫ t in Set.Ioi (0:ℝ), S θ t) := by
    refine angularBound_integral (fun θ => integrable_finset_sum _ (hf θ)) (fun t ht => ?_)
    exact angularBound_shift hn hr hr1 ht.le (Real.rpow_pos_of_pos ht (-b))
  have ih (θ : ℝ) : (∫ t in Set.Ioi (0:ℝ), S θ t) = C b * b * angular b n θ r := by
    unfold S angular
    rw [integral_finset_sum _ (hf θ), Finset.mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    unfold f
    rw [integral_const_mul, mom2 hb h (hd θ j)]
    ring
  have hp := mul_pos (C_pos hb h) hb
  refine angularBound_scale (inv_pos.mpr hp) ?_ hS
  intro θ
  dsimp only
  rw [ih, inv_mul_cancel_left₀ hp.ne']

/-- The constant is uniform in the angle. This allows differentiation
    at a symmetry ray without losing strictness. -/
theorem angular_factor {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ θ : ℝ, k * sin (n*θ)^2 ≤ sin (n*θ) * angular b n θ r := by
  have h := angularBound_angular hb hb1 hn hr hr1
  refine ⟨angular b n (sample n) r / 4, div_pos h.1 (by norm_num), fun θ => ?_⟩
  convert (h.2 θ).2 using 1
  ring

theorem angular_zero_iff {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    (θ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    angular b n θ r = 0 ↔ sin (n*θ) = 0 := by
  refine ⟨fun h => ?_, ((angularBound_angular hb hb1 hn hr hr1).2 θ).1⟩
  obtain ⟨k, hk, he⟩ := angular_factor hb hb1 hn hr hr1
  have ht := he θ
  rw [h, mul_zero] at ht
  exact Classical.byContradiction (fun hne =>
    (not_lt_of_ge ht) (mul_pos hk (sq_pos_of_ne_zero hne)))

end Polygon.Riesz
