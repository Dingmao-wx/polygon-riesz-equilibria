import Polygon.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The derivative in the logarithmic radius

The auxiliary function W is a finite sum of terms with a common exponential
factor. Differentiating this sum once leaves only first and second resolvent
moments multiplied by the reciprocal square root.
-/

noncomputable section
open Real Finset Filter
namespace Polygon

private def wKernel (b t : ℝ) := 1 / √(cosh t - b)

private def wSlope (b t : ℝ) := (1 - sinh t / (cosh t - b)) / 2

private def wTerm (b t : ℝ) :=
  exp (-(t/2)) * wKernel b t * wSlope b t

private theorem wKernel_deriv {b u : ℝ} (h : 0 < cosh u - b) :
    HasDerivAt (wKernel b) (wKernel b u * (-(sinh u)/(2*(cosh u - b)))) u := by
  have hs : 0 < √(cosh u - b) := Real.sqrt_pos.mpr h
  have hd := ((hasDerivAt_cosh u).sub_const b).sqrt h.ne'
  unfold wKernel
  convert (hasDerivAt_const u (1:ℝ)).div hd hs.ne' using 1
  dsimp
  rw [Real.sq_sqrt h.le]
  field_simp
  ring_nf
  simp

private theorem uTerm_deriv {b u : ℝ} (h : 0 < cosh u - b) :
    HasDerivAt (fun t : ℝ => exp (t/2) * wKernel b t)
      (exp (u/2) * wKernel b u * wSlope b u) u := by
  convert (((hasDerivAt_id' u).div_const 2).exp).mul (wKernel_deriv h) using 1
  unfold wSlope
  field_simp
  ring

private theorem wTerm_deriv {b u : ℝ} (h : 0 < cosh u - b) :
    HasDerivAt (wTerm b)
      (exp (-(u/2)) *
        (b/(cosh u - b) / √(cosh u - b) +
          3*(b^2-1)/(4*(cosh u - b)^2*√(cosh u - b)))) u := by
  have hs : 0 < √(cosh u - b) := Real.sqrt_pos.mpr h
  have hSlope := (((hasDerivAt_sinh u).div ((hasDerivAt_cosh u).sub_const b)
      h.ne').const_sub 1).div_const 2
  have hExp := ((hasDerivAt_id' u).div_const 2).neg.exp
  unfold wTerm wSlope
  convert (hExp.mul (wKernel_deriv h)).mul hSlope using 1
  dsimp [wKernel]
  field_simp
  ring_nf
  rw [sinh_sq]
  ring

private theorem W_sum {n : ℕ} {u : ℝ} (hu : 0 < u) :
    W n u = ∑ j ∈ range n, wTerm (c n (π/n) j) u := by
  have hU : HasDerivAt (U n)
      (∑ j ∈ range n, exp (u/2) * wKernel (c n (π/n) j) u *
        wSlope (c n (π/n) j) u) u := by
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
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, show -u + u / 2 = -(u/2) by ring]

/-- The weighted logarithmic derivative differentiates to the explicit
kernel that will be integrated via the Abel transform. -/
theorem W_deriv {n : ℕ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (W n) (exp (-(u/2)) * (∑ j ∈ range n,
      (c n (π/n) j / (cosh u - c n (π/n) j) / √(cosh u - c n (π/n) j) +
        3*((c n (π/n) j)^2 - 1)/(4*(cosh u - c n (π/n) j)^2*√(cosh u - c n (π/n) j))))) u := by
  rw [Finset.mul_sum]
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun t => ∑ j ∈ range n, wTerm (c n (π/n) j) t) ?_ ?_
  · apply HasDerivAt.sum
    intro j _
    apply wTerm_deriv
    exact sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr hu.ne'))
  · exact (eventually_gt_nhds hu).mono fun _ hv => W_sum hv

end Polygon
