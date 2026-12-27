import Polygon.Space
import Polygon.Trig
import Mathlib.Algebra.BigOperators.Pi

noncomputable section
open Real Finset
namespace Polygon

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
theorem inside {n : ℕ} (hn : 3 ≤ n) {p : Point} (hp : ZeroAt n p) :
    p.2.2 = 0 ∧ radius p < 1 := by
  let w (j : ℕ) := 1 / (√(distSq p (vertex n j)))^3
  have hw (j : ℕ) (hj : j ∈ range n) : 0 < w j :=
    one_div_pos.mpr (pow_pos (Real.sqrt_pos.2 (dsq_pos (hp.1 j (mem_range.mp hj)))) _)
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

theorem origin {n : ℕ} (hn : 3 ≤ n) : ZeroAt n 0 := by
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

end Polygon
