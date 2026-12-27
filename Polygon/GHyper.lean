import Polygon.General
import Polygon.Hyper

noncomputable section
open Real Finset Filter
namespace Polygon.Riesz

/-- The term multiplying the shift in the Riesz exponent. -/
private def slope (n : ℕ) (θ x : ℝ) : ℝ :=
  ∑ j ∈ range n, c n θ j / (x - c n θ j)^2

private lemma Q_shift (b : ℝ) (n : ℕ) (θ x : ℝ) :
    Q b n θ x = Polygon.Q n θ x + (2*b-1) * slope n θ x := by
  unfold Q Polygon.Q slope
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma slope_deriv (n : ℕ) (θ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v => cosh v * g n θ (cosh v)) (-sinh u * slope n θ (cosh u)) u := by
  have hd (j : ℕ) : 0 < cosh u - c n θ j :=
    sub_pos.mpr (lt_of_le_of_lt (Real.cos_le_one _) (Real.one_lt_cosh.mpr hu.ne'))
  unfold g slope
  simp only [Finset.mul_sum, ← mul_div_assoc, mul_one]
  apply HasDerivAt.sum (A := fun j v => cosh v / (cosh v - c n θ j))
  intro j _
  have h := (Real.hasDerivAt_cosh u).div
    ((Real.hasDerivAt_cosh u).sub_const (c n θ j)) (hd j).ne'
  convert h using 1
  dsimp
  ring

private lemma tanh_d (n u : ℝ) :
    HasDerivAt (fun v => tanh (n*v/2)) (n / (2*(cosh (n*u/2))^2)) u := by
  simp only [Real.tanh_eq_sinh_div_cosh]
  have hv := ((hasDerivAt_id' u).const_mul n).div_const 2
  have hc := Real.cosh_pos (n*u/2)
  have h := hv.sinh.div hv.cosh hc.ne'
  convert h using 1
  dsimp
  field_simp [hc.ne']
  linear_combination -n * Real.cosh_sq_sub_sinh_sq (n*u/2)

private lemma coth_d {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v => cosh v / sinh v) (-1 / (sinh u)^2) u := by
  have hs := Real.sinh_pos_iff.mpr hu
  convert (Real.hasDerivAt_cosh u).div (Real.hasDerivAt_sinh u) hs.ne' using 1
  congr 1
  linarith [Real.cosh_sq_sub_sinh_sq u]

private lemma slope_mid_deriv {n u : ℝ} (hn : 0 < n) (hu : 0 < u) :
    HasDerivAt (fun v => n * (tanh (n*v/2) * (cosh v / sinh v)))
      (-sinh u * (n * A n u * R n u)) u := by
  have h := ((tanh_d n u).mul (coth_d hu)).const_mul n
  convert h using 1
  dsimp
  unfold A R
  have hs := Real.sinh_pos_iff.mpr hu
  have hc := Real.cosh_pos (n*u/2)
  have hz : 0 < sinh (n*u/2) := Real.sinh_pos_iff.mpr (by positivity)
  have h₁ : 1 + cosh (n*u) = 2 * (cosh (n*u/2))^2 := by
    have ht := Real.cosh_two_mul (n*u/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at ht
    linarith [Real.cosh_sq_sub_sinh_sq (n*u/2)]
  have h₂ : sinh (n*u) = 2 * sinh (n*u/2) * cosh (n*u/2) := by
    have ht := Real.sinh_two_mul (n*u/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at ht
    exact ht
  rw [h₁, h₂, Real.sinh_two_mul u, Real.tanh_eq_sinh_div_cosh]
  field_simp [hs.ne', hc.ne', hz.ne', hn.ne', hu.ne']
  ring

theorem Q_formula (b : ℝ) {n : ℕ} (hn : 3 ≤ n)
    (hg : ∀ u : ℝ, 0 < u → g n (π/n) (cosh u) = n * tanh (n*u/2) / sinh u)
    {u : ℝ} (hu : 0 < u) :
    Q b n (π/n) (cosh u) = n * A n u * (2*b*R n u - 1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : (fun v => cosh v * g n (π/n) (cosh v)) =ᶠ[nhds u]
      (fun v => (n:ℝ) * (tanh (n*v/2) * (cosh v / sinh v))) := by
    filter_upwards [eventually_gt_nhds hu] with v hv
    rw [hg v hv]
    ring
  have h := (slope_deriv n (π/n) hu).unique
    ((slope_mid_deriv hn' hu).congr_of_eventuallyEq he)
  have hs := mul_left_cancel₀ (neg_ne_zero.mpr (Real.sinh_pos_iff.mpr hu).ne') h
  rw [Q_shift, Polygon.Q_formula hn hg hu, hs]
  ring

end Polygon.Riesz
