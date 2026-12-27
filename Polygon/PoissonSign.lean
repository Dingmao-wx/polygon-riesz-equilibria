import Polygon.Poisson
import Mathlib.Analysis.SpecialFunctions.Arsinh

noncomputable section
open Real Finset
namespace Polygon

theorem g_mid {n : ℕ} (hn : 3 ≤ n) (u : ℝ) (hu : 0 < u) :
    g n (π/n) (cosh u) = n * tanh (n*u/2) / sinh u := by
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hu' : sinh u ≠ 0 := (sinh_pos_iff.mpr hu).ne'
  have hp : (n:ℝ) * (π / n) = π := by field_simp
  have hs : sinh (n*u) = 2 * sinh (n*u/2) * cosh (n*u/2) := by
    rw [← sinh_two_mul, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  have hc : cosh (n*u) - (-1) = 2 * cosh (n*u/2)^2 := by
    calc
      _ = cosh (2 * (n*u/2)) + 1 := by
        rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), sub_neg_eq_add]
      _ = _ := by rw [cosh_two_mul, Real.sinh_sq]; ring
  rw [g_formula hn _ u hu, hp, Real.cos_pi, hc, hs, Real.tanh_eq_sinh_div_cosh]
  have hr := (Real.cosh_pos (n*u/2)).ne'
  field_simp
  ring

private lemma g_arg_deriv (n : ℕ) (θ x : ℝ) (hx : 1 < x) :
    HasDerivAt (fun t => g n t x)
      (-(∑ j ∈ range n, sin (θ - angle n j) / (x - c n θ j)^2)) θ := by
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.sum (A := fun j t => 1 / (x - c n t j))
  intro j _
  have hne : x - cos (θ - angle n j) ≠ 0 :=
    sub_ne_zero.mpr ((cos_le_one _).trans_lt hx).ne'
  have hd := ((hasDerivAt_id' θ).sub_const (angle n j)).cos.const_sub x
  convert (hasDerivAt_const θ (1:ℝ)).div hd hne using 1
  simp [c, neg_div]

theorem g_sin_sign {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) {x : ℝ} (hx : 1 < x) :
    ∃ k : ℝ, 0 < k ∧ (∑ j ∈ range n, sin (θ - angle n j) / (x - c n θ j)^2) = k * sin (n*θ) := by
  have hn0 : (0:ℝ) < n := by positivity
  have hsq : 0 < x ^ 2 - 1 := by nlinarith
  let u := arsinh (√(x^2-1))
  have hu : 0 < u := arsinh_pos_iff.mpr (Real.sqrt_pos.mpr hsq)
  have heq : cosh u = x := by
    unfold u
    rw [cosh_arsinh, Real.sq_sqrt hsq.le, add_sub_cancel,
      Real.sqrt_sq (by linarith : 0 ≤ x)]
  have hnu : 0 < (n:ℝ)*u := mul_pos hn0 hu
  have hs : 0 < sinh u := sinh_pos_iff.mpr hu
  have hsn : 0 < sinh (n*u) := sinh_pos_iff.mpr hnu
  have hd : 0 < sinh u * (cosh (n*u) - cos (n*θ)) :=
    mul_pos hs (sub_pos.mpr ((cos_le_one _).trans_lt (Real.one_lt_cosh.mpr hnu.ne')))
  refine ⟨n * sinh (n*u) * (sinh u * n) / (sinh u * (cosh (n*u) - cos (n*θ)))^2, by positivity, ?_⟩
  have hd' := ((((hasDerivAt_id' θ).const_mul (n:ℝ)).cos.const_sub (cosh (n*u))).const_mul (sinh u))
  have hright := (hasDerivAt_const θ ((n:ℝ) * sinh (n*u))).div hd' hd.ne'
  have hleft := g_arg_deriv n θ x hx
  have hg : (fun t => g n t x) =
      (fun t => n * sinh (n*u) / (sinh u * (cosh (n*u) - cos (n*t)))) := by
    funext t
    rw [← heq, g_formula hn _ _ hu]
  rw [hg] at hleft
  have h := hleft.unique hright
  rw [← neg_inj, h]
  ring

end Polygon
