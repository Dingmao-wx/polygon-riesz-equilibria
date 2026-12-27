import Polygon.General
import Polygon.GMoments
import Polygon.GWDeriv

/-!
# The weighted Abel representation of the Riesz derivative

For exponents strictly between zero and one, the moments of the translated
rational kernel yield the radial differential expression. At exponent one
the same expression is the rational kernel itself.
-/

noncomputable section
open Real MeasureTheory Finset
namespace Polygon.Riesz

private def kernelTerm (b x z t : ℝ) : ℝ :=
  t^(-b) * ((1+2*b)*z / (x+t-z)^2 + 2*(z^2-1) / (x+t-z)^3)

private theorem kernelTerm_moments (b x z : ℝ) :
    kernelTerm b x z = fun t : ℝ =>
      (1+2*b)*z * (t^(-b) / (x-z+t)^2) + 2*(z^2-1) * (t^(-b) / (x-z+t)^3) := by
  funext t
  unfold kernelTerm
  rw [show x+t-z = x-z+t by ring]
  ring

private theorem kernelTerm_int {b x z : ℝ} (hb : 0 < b) (hb1 : b < 1) (hz : 0 < x-z) :
    IntegrableOn (kernelTerm b x z) (Set.Ioi 0) := by
  rw [kernelTerm_moments]
  exact ((mom2_int hb hb1 hz).const_mul _).add ((mom3_int hb hb1 hz).const_mul _)

private theorem kernelTerm_value {b x z : ℝ} (hb : 0 < b) (hb1 : b < 1) (hz : 0 < x-z) :
    (∫ t in Set.Ioi (0:ℝ), kernelTerm b x z t) = C b * L b (x-z) z := by
  rw [kernelTerm_moments, integral_add ((mom2_int hb hb1 hz).const_mul _)
    ((mom3_int hb hb1 hz).const_mul _), integral_const_mul, integral_const_mul,
    mom2 hb hb1 hz, mom3 hb hb1 hz, show -b-2 = -b-1-1 by ring,
    Real.rpow_sub_one hz.ne' (-b-1), Real.rpow_sub_one hz.ne' (-b), L]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem q_integrable {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (n : ℕ) {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t : ℝ => t^(-b) * Q b n (π/n) (x+t)) (Set.Ioi 0) := by
  simp only [Q, Finset.mul_sum]
  apply integrable_finset_sum (range n) (f := fun j => kernelTerm b x (c n (π/n) j))
  intro j _
  exact kernelTerm_int hb hb1 (sub_pos.mpr ((cos_le_one _).trans_lt hx))

theorem W_link {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (W b n) (exp (-(b*u)) / C b *
      (∫ t in Set.Ioi (0:ℝ), t^(-b) * Q b n (π/n) (cosh u + t))) u := by
  have hz (j : ℕ) : 0 < cosh u - c n (π/n) j :=
    sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr hu.ne'))
  convert W_deriv b (n := n) hu using 1
  simp only [Q, Finset.mul_sum]
  change exp (-(b*u)) / C b *
      (∫ t in Set.Ioi (0:ℝ), ∑ j ∈ range n, kernelTerm b (cosh u) (c n (π/n) j) t) = _
  rw [integral_finset_sum (range n)
    (f := fun j => kernelTerm b (cosh u) (c n (π/n) j))
    (fun j _ => kernelTerm_int hb hb1 (hz j)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [kernelTerm_value hb hb1 (hz j), ← mul_assoc, div_mul_cancel₀ _ (C_pos hb hb1).ne']

theorem W_one (n : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (W 1 n) (exp (-u) * Q 1 n (π/n) (cosh u)) u := by
  convert W_deriv 1 (n := n) hu using 1
  rw [one_mul]
  congr 1
  unfold Q
  apply Finset.sum_congr rfl
  intro j _
  have hz : 0 < cosh u - c n (π/n) j :=
    sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr hu.ne'))
  rw [L, Real.rpow_neg hz.le, Real.rpow_one]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

end Polygon.Riesz
