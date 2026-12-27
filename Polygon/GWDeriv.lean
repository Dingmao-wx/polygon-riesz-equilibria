import Polygon.General

/-!
# Weighted derivative in the logarithmic radius for Riesz powers

The formula for the derivative of W holds for every real exponent.
Positivity of the bases follows from the strict positivity of u.
-/

noncomputable section
open Real Finset Filter
namespace Polygon.Riesz

private def wKernel (b z t : ℝ) := (cosh t - z) ^ (-b)

private def wSlope (b z t : ℝ) := b * (1 - sinh t / (cosh t - z))

private def wTerm (b z t : ℝ) :=
  exp (-(b*t)) * wKernel b z t * wSlope b z t

private theorem wKernel_deriv (b : ℝ) {z u : ℝ} (h : 0 < cosh u - z) :
    HasDerivAt (wKernel b z) (wKernel b z u * (-b * sinh u / (cosh u - z))) u := by
  unfold wKernel
  convert ((hasDerivAt_cosh u).sub_const z).rpow_const (p := -b) (Or.inl h.ne') using 1
  dsimp
  rw [Real.rpow_sub_one h.ne']
  ring

private theorem uTerm_deriv (b : ℝ) {z u : ℝ} (h : 0 < cosh u - z) :
    HasDerivAt (fun t : ℝ => exp (b*t) * wKernel b z t)
      (exp (b*u) * wKernel b z u * wSlope b z u) u := by
  convert (((hasDerivAt_id' u).const_mul b).exp).mul (wKernel_deriv b h) using 1
  unfold wSlope
  ring

private theorem wTerm_deriv (b : ℝ) {z u : ℝ} (h : 0 < cosh u - z) :
    HasDerivAt (wTerm b z) (exp (-(b*u)) * L b (cosh u - z) z) u := by
  have hSlope := (((hasDerivAt_sinh u).div ((hasDerivAt_cosh u).sub_const z)
      h.ne').const_sub 1).const_mul b
  have hExp := ((hasDerivAt_id' u).const_mul b).neg.exp
  unfold wTerm wSlope
  convert (hExp.mul (wKernel_deriv b h)).mul hSlope using 1
  dsimp [wKernel, L]
  field_simp
  ring_nf
  rw [sinh_sq]
  ring

private theorem W_sum (b : ℝ) {n : ℕ} {u : ℝ} (hu : 0 < u) :
    W b n u = ∑ j ∈ range n, wTerm b (c n (π/n) j) u := by
  have hU : HasDerivAt (U b n)
      (∑ j ∈ range n, exp (b*u) * wKernel b (c n (π/n) j) u *
        wSlope b (c n (π/n) j) u) u := by
    unfold U F
    simp only [Finset.mul_sum]
    apply HasDerivAt.sum
    intro j _
    apply uTerm_deriv
    exact sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr hu.ne'))
  rw [W, hU.deriv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold wTerm
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, show -2*b*u + b*u = -(b*u) by ring]

/-- The derivative of W is a positive exponential times a sum of L kernels. -/
theorem W_deriv (b : ℝ) {n : ℕ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (W b n) (exp (-(b*u)) * (∑ j ∈ Finset.range n,
      L b (cosh u - c n (π/n) j) (c n (π/n) j))) u := by
  rw [Finset.mul_sum]
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun t => ∑ j ∈ range n, wTerm b (c n (π/n) j) t) ?_ ?_
  · apply HasDerivAt.sum
    intro j _
    apply wTerm_deriv
    exact sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr hu.ne'))
  · exact (eventually_gt_nhds hu).mono fun _ hv => W_sum b hv

end Polygon.Riesz
