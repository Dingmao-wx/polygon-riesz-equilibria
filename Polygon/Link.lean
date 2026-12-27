import Polygon.Moments
import Polygon.WDeriv

/-! The Abel transform of the rational kernel Q is the slope of W,
up to a positive scalar. Evaluate each summand using two rational moments. -/

noncomputable section
open Real MeasureTheory Finset

namespace Polygon

private def kernelTerm (x b t : ℝ) : ℝ :=
  2*b / (x + t^2 - b)^2 + 2*(b^2-1) / (x + t^2 - b)^3

private theorem kernelTerm_moments (x b : ℝ) :
    kernelTerm x b = fun t : ℝ =>
      2*b * (1 / (x - b + t^2)^2) + 2*(b^2-1) * (1 / (x - b + t^2)^3) := by
  funext t
  simp only [kernelTerm, show x + t^2 - b = x - b + t^2 by ring, mul_one_div]

private theorem kernelTerm_int {x b : ℝ} (hb : 0 < x - b) :
    Integrable (kernelTerm x b) := by
  rw [kernelTerm_moments]
  exact ((mom2_int hb).const_mul _).add ((mom3_int hb).const_mul _)

private theorem kernelTerm_value {x b : ℝ} (hb : 0 < x - b) :
    (∫ t : ℝ, kernelTerm x b t) =
      π * (b / (x - b) / √(x - b) + 3*(b^2-1)/(4*(x - b)^2*√(x - b))) := by
  rw [kernelTerm_moments, integral_add ((mom2_int hb).const_mul _) ((mom3_int hb).const_mul _),
      integral_const_mul, integral_const_mul, mom2 hb, mom3 hb]
  have hs := Real.sqrt_pos.mpr hb
  field_simp
  ring

theorem q_integrable (n : ℕ) {x : ℝ} (hx : 1 < x) :
    Integrable (fun t : ℝ => Q n (π/n) (x + t^2)) := by
  apply integrable_finset_sum (range n) (f := fun j => kernelTerm x (c n (π/n) j))
  intro j _
  exact kernelTerm_int (sub_pos.mpr ((cos_le_one _).trans_lt hx))

theorem W_link (n : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (W n) (exp (-(u/2)) / π * (∫ t : ℝ, Q n (π/n) (cosh u + t^2))) u := by
  have hb (j : ℕ) : 0 < cosh u - c n (π/n) j :=
    sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr hu.ne'))
  convert W_deriv (n := n) hu using 1
  change exp (-(u/2)) / π *
      (∫ t : ℝ, ∑ j ∈ range n, kernelTerm (cosh u) (c n (π/n) j) t) = _
  rw [integral_finset_sum (range n)
    (f := fun j => kernelTerm (cosh u) (c n (π/n) j))
    (fun j _ => kernelTerm_int (hb j)), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [kernelTerm_value (hb j), ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero]

end Polygon
