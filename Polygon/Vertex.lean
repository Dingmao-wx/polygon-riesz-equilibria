import Polygon.Poisson
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Real Finset
namespace Polygon

private lemma vertex_D_pos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (n j : ℕ) :
    0 < D n 0 r j := by
  have h : c n 0 j ≤ 1 := Real.cos_le_one _
  unfold D
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr1), mul_nonneg hr.le (sub_nonneg.mpr h)]

/-- The Poisson kernel gives the sign before introducing square-root weights. -/
private lemma weak_vertex_pos {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    0 < ∑ j ∈ range n, (c n 0 j - r) / D n 0 r j := by
  let u := -log r
  have hu : 0 < u := neg_pos.mpr (log_neg hr hr1)
  have hn0 : 0 < n := by omega
  have hnu : 0 < (n : ℝ) * u := by positivity
  have hs : 0 < sinh u := Real.sinh_pos_iff.mpr hu
  have hc : 0 < cosh (n * u) - 1 := sub_pos.mpr (one_lt_cosh.mpr hnu.ne')
  have hsc : cosh (n * u) - 1 < sinh (n * u) := by
    rw [cosh_eq, sinh_eq]
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hnu)]
  have hg : (n : ℝ) < sinh u * g n 0 (cosh u) := by
    rw [g_formula hn _ _ hu, mul_zero, cos_zero, mul_div_assoc', mul_div_mul_left _ _ hs.ne']
    exact (lt_div_iff₀ hc).mpr (mul_lt_mul_of_pos_left hsc (by positivity))
  have hj (j : ℕ) :
      2*r * ((c n 0 j - r) / D n 0 r j) = sinh u * (1 / (cosh u - c n 0 j)) - 1 := by
    have hp := vertex_D_pos hr hr1 n j
    have he : cosh u - c n 0 j = D n 0 r j / (2*r) := by
      simp only [u, cosh_eq, neg_neg, exp_neg, exp_log hr, D]
      field_simp
      ring
    have he' : sinh u = (1-r^2)/(2*r) := by
      simp only [u, sinh_eq, neg_neg, exp_neg, exp_log hr]
      field_simp
      ring
    rw [he, he']
    field_simp
    unfold D
    ring
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*r by positivity)
  rw [Finset.mul_sum]
  simp_rw [hj]
  rw [sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
  exact sub_pos.mpr hg

/-- Reweighting increases the contribution of the positive terms relative to the negative ones. -/
theorem vertex_pos {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    0 < radial n 0 r := by
  have ha : 0 < 1-r^2 := by nlinarith
  have hp := div_pos (weak_vertex_pos hn hr hr1) (Real.sqrt_pos.2 ha)
  rw [div_eq_mul_inv, Finset.sum_mul] at hp
  refine lt_of_lt_of_le hp (Finset.sum_le_sum ?_)
  intro j _
  have hd := vertex_D_pos hr hr1 n j
  have hd' : 0 < √(D n 0 r j) := Real.sqrt_pos.2 hd
  have ha' : 0 < √(1-r^2) := Real.sqrt_pos.2 ha
  rw [← div_eq_mul_inv, div_mul_eq_div_div, div_le_div_iff₀ ha' hd']
  rcases le_total r (c n 0 j) with h|h
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr h) hd.le)
    exact Real.sqrt_le_sqrt (by unfold D; nlinarith)
  · apply mul_le_mul_of_nonpos_left _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le)
    exact Real.sqrt_le_sqrt (by unfold D; nlinarith)

end Polygon
