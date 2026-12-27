import Polygon.General

/-! Differentiability away from the charges and the vertical component of the derivative. -/

noncomputable section
open Finset
namespace Polygon.Riesz

lemma normal_distSq_pos {p q : Point} (hp : p ≠ q) :
    0 < distSq p q := by
  unfold distSq
  by_contra! h
  apply hp
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2.1 - q.2.1),
      sq_nonneg (p.2.2 - q.2.2)]

private lemma weight_diff (b : ℝ) {p q : Point} (hp : p ≠ q) :
    DifferentiableAt ℝ (fun x => distSq x q ^ (-b-1)) p := by
  have hd : DifferentiableAt ℝ (fun x => distSq x q) p := by
    unfold distSq
    fun_prop
  exact hd.rpow_const (Or.inl (normal_distSq_pos hp).ne')

theorem field_diff (b : ℝ) (n : ℕ) {p : Point} (hp : ∀ j < n, p ≠ vertex n j) :
    DifferentiableAt ℝ (field b n) p := by
  unfold field
  apply DifferentiableAt.sum
  intro j hj
  apply (weight_diff b (hp j (mem_range.mp hj))).smul
  fun_prop

/-- On the plane the normal component of the differential of the field is
the normal projection multiplied by a strictly positive sum of weights. -/
theorem normal_component {b : ℝ} {n : ℕ} (hn : 3 ≤ n) {p v : Point} (hp : ZeroAt b n p)
    (hz : p.2.2 = 0) :
    let w := ∑ j ∈ range n, distSq p (vertex n j) ^ (-b-1)
    0 < w ∧ (fderiv ℝ (field b n) p v).2.2 = w * v.2.2 := by
  let w (x : Point) := ∑ j ∈ range n, distSq x (vertex n j) ^ (-b-1)
  have hw : 0 < w p := by
    apply sum_pos _ ⟨0, mem_range.mpr (by omega)⟩
    intro j hj
    exact Real.rpow_pos_of_pos (normal_distSq_pos (hp.1 j (mem_range.mp hj))) _
  have hd : DifferentiableAt ℝ w p :=
    DifferentiableAt.sum fun j hj => weight_diff b (hp.1 j (mem_range.mp hj))
  let z : Point →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hf : (fun x => (field b n x).2.2) = fun x => w x * z x := by
    funext x
    simp only [field, Prod.snd_sum]
    change ∑ j ∈ range n, distSq x (vertex n j) ^ (-b-1) * (x.2.2 - 0) = w x * x.2.2
    rw [sub_zero, ← sum_mul]
  have h1 := (field_diff b n hp.1).hasFDerivAt.snd.snd
  rw [hf] at h1
  have h := DFunLike.congr_fun (h1.unique (hd.hasFDerivAt.mul z.hasFDerivAt)) v
  change (fderiv ℝ (field b n) p v).2.2 = w p * v.2.2 + p.2.2 * fderiv ℝ w p v at h
  rw [hz, zero_mul, add_zero] at h
  exact ⟨hw,h⟩

theorem kernel_planar {b : ℝ} {n : ℕ} (hn : 3 ≤ n) {p v : Point} (hp : ZeroAt b n p)
    (hz : p.2.2 = 0) (hv : fderiv ℝ (field b n) p v = 0) :
    v.2.2 = 0 := by
  obtain ⟨hw,h⟩ := normal_component (v := v) hn hp hz
  rw [hv] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hw.ne'

end Polygon.Riesz
