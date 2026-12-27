import Polygon.Gradient
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The index is the maximum dimension of a negative definite subspace.
The ambient product norm does not enter its definition. -/
noncomputable section
open Module Real
namespace Polygon.Riesz

abbrev Form := Point →L[ℝ] Point →L[ℝ] ℝ

def negativeOn (H : Form) (S : Submodule ℝ Point) : Prop :=
  ∀ v ∈ S, v ≠ 0 → H v v < 0

def HasMorseIndex (H : Form) (i : ℕ) : Prop :=
  (∃ S : Submodule ℝ Point, negativeOn H S ∧ finrank ℝ S = i) ∧
  (∀ S : Submodule ℝ Point, negativeOn H S → finrank ℝ S ≤ i)

def vertical : Point := (0,0,1)

theorem vertical_ne : vertical ≠ 0 := by simp [vertical]

theorem index_one {H : Form} (hv : H vertical vertical < 0)
    (hp : ∀ v : Point, v.2.2 = 0 → v ≠ 0 → 0 < H v v) :
    HasMorseIndex H 1 := by
  let f : ℝ →ₗ[ℝ] Point := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight vertical
  have hf (a : ℝ) : f a = a • vertical := rfl
  have hi : Function.Injective f := by
    intro a b he
    exact (smul_left_injective ℝ vertical_ne) he
  constructor
  · refine ⟨LinearMap.range f, ?_, by rw [LinearMap.finrank_range_of_inj hi]; simp⟩
    rintro _ ⟨a,rfl⟩ h
    have ha : a ≠ 0 := by intro he; exact h (by rw [he,map_zero])
    rw [hf, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← sq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) hv
  · intro S hS
    let z : Point →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hi' : Function.Injective (z.comp S.subtype) := by
      intro a b he
      refine Subtype.ext (show a.val = b.val from ?_)
      refine Classical.byContradiction (fun hn => ?_)
      have hne : a.val - b.val ≠ 0 := sub_ne_zero.mpr hn
      exact not_lt_of_ge (hS _ (S.sub_mem a.property b.property) hne).le
        (hp _ (sub_eq_zero.mpr (show a.val.2.2 = b.val.2.2 from he)) hne)
    simpa using LinearMap.finrank_le_finrank_of_injective hi'

theorem index_two {H : Form} {e t : Point} (he : e ≠ 0) (hz : e.2.2 = 0)
    (hr : H e e < 0) (hv : H vertical vertical < 0)
    (het : H e vertical = 0) (hte : H vertical e = 0) (ht : 0 < H t t) :
    HasMorseIndex H 2 := by
  let f : (ℝ × ℝ) →ₗ[ℝ] Point :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight e + (LinearMap.snd ℝ ℝ ℝ).smulRight vertical
  have hf (a : ℝ × ℝ) : f a = a.1 • e + a.2 • vertical := rfl
  have hi : Function.Injective f := by
    intro a b heq
    rw [hf,hf] at heq
    have h := congrArg (fun v : Point => v.2.2) heq
    simp [vertical,hz] at h
    rw [h] at heq
    exact Prod.ext ((smul_left_injective ℝ he) (add_right_cancel heq)) h
  constructor
  · refine ⟨LinearMap.range f, ?_, by rw [LinearMap.finrank_range_of_inj hi, finrank_prod]; simp⟩
    rintro _ ⟨a,rfl⟩ h
    have hn : a ≠ 0 := by intro heq; exact h (by rw [heq,map_zero])
    rw [hf]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, het, hte, mul_zero, add_zero, zero_add]
    rw [← mul_assoc, ← sq, ← mul_assoc a.2, ← sq]
    by_cases ha : a.1 = 0
    · have hb : a.2 ≠ 0 := fun hb => hn (Prod.ext ha hb)
      rw [ha,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) hv
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) hr)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv.le)
  · intro S hS
    have hne : S ≠ ⊤ := by
      intro heq
      have ht' : t ≠ 0 := by intro h; simp [h] at ht
      exact not_lt_of_ge (hS t (by rw [heq]; exact Submodule.mem_top) ht').le ht
    have h := Submodule.finrank_lt hne
    have h3 : finrank ℝ Point = 3 := by simp [Point, finrank_prod]
    rw [h3] at h
    omega

end Polygon.Riesz
