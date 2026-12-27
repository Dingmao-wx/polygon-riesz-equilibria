import Polygon.Poisson
import Polygon.General
import Polygon.Trig
import Mathlib.Algebra.BigOperators.Pi

noncomputable section
open Real Finset
namespace Polygon.Riesz

private lemma vertex_D_pos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (n j : ℕ) :
    0 < D n 0 r j := by
  have h : c n 0 j ≤ 1 := Real.cos_le_one _
  unfold D
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr1), mul_nonneg hr.le (sub_nonneg.mpr h)]

/-- The Poisson kernel gives the sign before introducing Riesz weights. -/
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
theorem vertex_pos {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) : 0 < radial b n 0 r := by
  have ha : 0 < 1-r^2 := by nlinarith
  have hp := mul_pos (weak_vertex_pos hn hr hr1) (Real.rpow_pos_of_pos ha (-b))
  rw [Finset.sum_mul] at hp
  refine lt_of_lt_of_le hp (Finset.sum_le_sum ?_)
  intro j _
  have hd := vertex_D_pos hr hr1 n j
  rw [Real.rpow_sub_one hd.ne', mul_div_assoc', ← div_mul_eq_mul_div]
  rcases le_total r (c n 0 j) with h|h
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr h) hd.le)
    exact Real.rpow_le_rpow_of_nonpos hd (by unfold D; nlinarith) (neg_nonpos.mpr hb.le)
  · apply mul_le_mul_of_nonpos_left _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le)
    exact Real.rpow_le_rpow_of_nonpos ha (by unfold D; nlinarith) (neg_nonpos.mpr hb.le)

private theorem dsq_pos {p v : Point} (h : p ≠ v) : 0 < distSq p v := by
  unfold distSq
  by_contra! he
  apply h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (p.1 - v.1), sq_nonneg (p.2.1 - v.2.1),
      sq_nonneg (p.2.2 - v.2.2)]

/-- Every zero is in the plane of the vertices and strictly inside the unit circle. -/
theorem inside (b : ℝ) {n : ℕ} (hn : 3 ≤ n) {p : Point} (hp : ZeroAt b n p) :
    p.2.2 = 0 ∧ radius p < 1 := by
  let w (j : ℕ) := (distSq p (vertex n j)) ^ (-b-1)
  have hw (j : ℕ) (hj : j ∈ range n) : 0 < w j :=
    Real.rpow_pos_of_pos (dsq_pos (hp.1 j (mem_range.mp hj))) _
  have hm : (range n).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have hz := congrArg (fun x : Point => x.2.2) hp.2
  simp only [field, Prod.snd_sum] at hz
  change ∑ j ∈ range n, w j * (p.2.2 - 0) = 0 at hz
  rw [← sum_mul, sub_zero] at hz
  refine ⟨(mul_eq_zero.mp hz).resolve_left (sum_pos hw hm).ne', ?_⟩
  have hx := congrArg (fun x : Point => x.1) hp.2
  have hy := congrArg (fun x : Point => x.2.1) hp.2
  simp only [field, Prod.fst_sum] at hx
  simp only [field, Prod.fst_sum, Prod.snd_sum] at hy
  change ∑ j ∈ range n, w j * (p.1 - (vertex n j).1) = 0 at hx
  change ∑ j ∈ range n, w j * (p.2.1 - (vertex n j).2.1) = 0 at hy
  rw [radius, Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
  by_contra! he
  have hf : 0 < p.1 * (∑ j ∈ range n, w j * (p.1 - (vertex n j).1)) +
      p.2.1 * (∑ j ∈ range n, w j * (p.2.1 - (vertex n j).2.1)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_pos _ hm
    intro j hj
    rw [mul_left_comm p.1, mul_left_comm p.2.1, ← mul_add]
    apply mul_pos (hw j hj)
    have hneq := dsq_pos (hp.1 j (mem_range.mp hj))
    have hz0 := (mul_eq_zero.mp hz).resolve_left (sum_pos hw hm).ne'
    simp only [distSq, vertex, ray, one_mul, hz0, sub_zero] at hneq
    simp only [vertex, ray, one_mul]
    nlinarith [Real.cos_sq_add_sin_sq (angle n j)]
  simp [hx, hy] at hf

theorem origin (b : ℝ) {n : ℕ} (hn : 3 ≤ n) : ZeroAt b n 0 := by
  have hd (j : ℕ) : distSq 0 (vertex n j) = 1 := by
    simp [distSq, vertex, ray, Real.cos_sq_add_sin_sq]
  constructor
  · intro j _
    intro he
    have hj := hd j
    rw [← he] at hj
    simp [distSq] at hj
  · unfold field
    simp_rw [hd]
    have hc := sum_cos hn 0
    have hs := sum_sin hn 0
    simp only [c, zero_sub, cos_neg] at hc
    simp only [zero_sub, sin_neg, sum_neg_distrib, neg_eq_zero] at hs
    apply Prod.ext
    · simp [Prod.fst_sum, vertex, ray, hc]
    · apply Prod.ext
      · simp [Prod.fst_sum, Prod.snd_sum, vertex, ray, hs]
      · simp [Prod.snd_sum, vertex, ray]

end Polygon.Riesz
