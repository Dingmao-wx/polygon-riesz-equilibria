import Polygon.General

/-!
# Riesz potential, electric field and Hessian

The model uses a product of three real lines. Its norm is the product norm,
so we explicitly curry the Euclidean dot product as a continuous linear map.
This lets us identify the two Fréchet derivatives without a change of norms.
-/

noncomputable section
open Finset Filter Topology
namespace Polygon.Riesz

private def coordX : Point →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def coordY : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def coordZ : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The linear identification induced by the Euclidean dot product. -/
def dual : Point →L[ℝ] (Point →L[ℝ] ℝ) :=
  coordX.smulRight coordX + coordY.smulRight coordY + coordZ.smulRight coordZ

theorem dual_apply (p h : Point) :
    dual p h = p.1 * h.1 + p.2.1 * h.2.1 + p.2.2 * h.2.2 := rfl

theorem dual_inj : Function.Injective dual := by
  intro x y he
  have h (v : Point) := congrArg (fun g : Point →L[ℝ] ℝ => g v) he
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [dual_apply] using h (1,0,0)
  · simpa [dual_apply] using h (0,1,0)
  · simpa [dual_apply] using h (0,0,1)

private theorem distSq_ne {p v : Point} (hp : p ≠ v) : distSq p v ≠ 0 := by
  intro he
  unfold distSq at he
  apply hp
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (p.1-v.1), sq_nonneg (p.2.1-v.2.1), sq_nonneg (p.2.2-v.2.2)]

theorem distSq_deriv (p v : Point) :
    HasFDerivAt (fun x => distSq x v) ((2 : ℝ) • dual (p-v)) p := by
  have hx := (coordX.hasFDerivAt (x := p)).sub_const v.1
  have hy := (coordY.hasFDerivAt (x := p)).sub_const v.2.1
  have hz := (coordZ.hasFDerivAt (x := p)).sub_const v.2.2
  simp only [distSq, pow_two]
  convert ((hx.mul hx).add (hy.mul hy)).add (hz.mul hz) using 1
  apply ContinuousLinearMap.ext
  intro h
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, dual_apply,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  change 2 * _ =
    ((p.1 - v.1) * h.1 + (p.1 - v.1) * h.1 +
    ((p.2.1 - v.2.1) * h.2.1 + (p.2.1 - v.2.1) * h.2.1)) +
    ((p.2.2 - v.2.2) * h.2.2 + (p.2.2 - v.2.2) * h.2.2)
  ring

/-- The Fréchet derivative of the Riesz potential off the charges is the
linear form obtained from the field by multiplication with -2b. -/
theorem potential_grad (b : ℝ) (n : ℕ) {p : Point} (hp : ∀ j < n, p ≠ vertex n j) :
    HasFDerivAt (potential b n) ((-2*b) • dual (field b n p)) p := by
  unfold potential field
  rw [map_sum, Finset.smul_sum]
  apply HasFDerivAt.sum
  intro j hj
  have h := distSq_ne (hp j (mem_range.mp hj))
  convert (distSq_deriv p (vertex n j)).rpow_const (p := -b) (Or.inl h) using 1
  rw [map_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- Away from the charges, stationarity and vanishing of the field agree. -/
theorem potential_critical_iff {b : ℝ} (hb : 0 < b) {n : ℕ} {p : Point}
    (hp : ∀ j < n, p ≠ vertex n j) :
    fderiv ℝ (potential b n) p = 0 ↔ ZeroAt b n p := by
  rw [(potential_grad b n hp).fderiv]
  constructor
  · intro h
    refine ⟨hp, dual_inj ?_⟩
    rw [map_zero]
    exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hb.ne')
  · intro h
    rw [h.2, map_zero, smul_zero]

/-- The Hessian as the derivative of the field followed by the dual map. -/
theorem potential_hessian (b : ℝ) {n : ℕ} {p : Point} (hp : ∀ j < n, p ≠ vertex n j)
    (hd : DifferentiableAt ℝ (field b n) p) :
    HasFDerivAt (fderiv ℝ (potential b n))
      ((-2*b) • dual.comp (fderiv ℝ (field b n) p)) p := by
  have ha : ∀ᶠ q in 𝓝 p, ∀ j ∈ Finset.range n, q ≠ vertex n j := by
    exact (eventually_all_finset _).mpr fun j hj =>
      eventually_ne_nhds (hp j (mem_range.mp hj))
  refine ((dual.hasFDerivAt.comp p hd.hasFDerivAt).const_smul (-2*b)).congr_of_eventuallyEq ?_
  exact ha.mono fun q hq => (potential_grad b n (p := q) fun j hj =>
    hq j (mem_range.mpr hj)).fderiv

/-- An injective derivative of the field yields a nondegenerate Hessian. -/
theorem hessian_injective {b : ℝ} (hb : 0 < b) {n : ℕ} {p : Point}
    (hp : ∀ j < n, p ≠ vertex n j) (hd : DifferentiableAt ℝ (field b n) p)
    (hi : Function.Injective (fderiv ℝ (field b n) p)) :
    Function.Injective (fderiv ℝ (fderiv ℝ (potential b n)) p) := by
  rw [(potential_hessian b hp hd).fderiv]
  intro x y he
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    smul_right_inj (show -2*b ≠ 0 by exact mul_ne_zero (by norm_num) hb.ne')] at he
  exact hi (dual_inj he)

end Polygon.Riesz
