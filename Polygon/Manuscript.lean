import Polygon.Bounds
import Polygon.Fourier
import Polygon.ProfileDecay
import Polygon.Similarity

/-! # Critical points of the Riesz potential of a regular polygon

Statements of the manuscript. The Hessian is the second Fréchet derivative.
Its Morse index is the greatest dimension of a negative definite subspace.
The exponent in the distance kernel is twice b. -/
noncomputable section
open Real Finset MeasureTheory
namespace Polygon.Riesz

/-- Equation (2.4), including b = 1. -/
theorem abel_moments {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {x z : ℝ} (hx : 1 < x) (hz : z ≤ 1) :
    abel b (fun y => 1 / (y-z)) x = (x-z)^(-b) ∧
    abel b (fun y => 1 / (y-z)^2) x = b * (x-z)^(-b-1) ∧
    abel b (fun y => 1 / (y-z)^3) x = b*(b+1)/2 * (x-z)^(-b-2) := by
  have h := sub_pos.mpr (hz.trans_lt hx)
  rcases hb1.eq_or_lt with rfl | hl
  · simp only [abel,if_true,show -(1:ℝ)-1 = -((2:ℕ):ℝ) by norm_num,
      show -(1:ℝ)-2 = -((3:ℕ):ℝ) by norm_num,Real.rpow_neg h.le,Real.rpow_one,
      Real.rpow_natCast,one_div]
    norm_num
  simp only [abel,if_neg hl.ne,mul_one_div,show ∀ t : ℝ, x+t-z = x-z+t by intro t; ring]
  rw [mom1 h,mom2 hb hl h,mom3 hb hl h]
  have hp := C_pos hb hl
  constructor
  · field_simp
  constructor <;> field_simp <;> ring

/-- All critical points satisfy the strict supporting half-plane inequalities
for the n edges, as well as the plane equation. -/
theorem polygon_interior {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    {p : Point} (hp : Critical b n p) :
    p.2.2 = 0 ∧ ∀ j < n, dual p (ray (mid n j) 1) < apothem n := by
  have hz := (critical_iff hb).mp hp
  refine ⟨(inside b hn hz).1,fun j _ => ?_⟩
  obtain ⟨r,hr,ha,he⟩ := zero_set hb hb1 hn
  have hm : p ∈ zeros b n := hz
  rw [he] at hm
  rcases hm with rfl | ⟨k,_,rfl⟩
  · simpa using hr.trans ha
  · have h : r*cos (mid n k-mid n j) ≤ r :=
      mul_le_of_le_one_right hr.le (cos_le_one _)
    rw [cos_sub] at h
    simp only [dual_apply,ray,one_mul,mul_zero,add_zero]
    linarith

/-- Lemma 2.1 on the full punctured unit disk. -/
theorem angular_lemma {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∀ θ, deriv (fun t => pot b n t r) θ = 0 ↔ sin (n*θ) = 0) ∧
    (∀ j, 0 < deriv (pot b n (angle n j)) r) ∧
    (∀ j, 0 < deriv (deriv (fun t => pot b n t r)) (mid n j)) :=
  ⟨fun θ => angular_stationary hb hb1 hn θ hr hr1,
    fun j => vertex_deriv_pos hb hn j hr hr1,
    fun j => apothem_angle_pos hb hb1 hn j hr hr1⟩

/-- Theorem 1.1 with all conclusions quantified together. -/
theorem manuscript_theorem (n : ℕ) (hn : 3 ≤ n) (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
    Critical b n 0 ∧ {p | Critical b n p}.Finite ∧ {p | Critical b n p}.ncard = n + 1 ∧
    (∀ j < n, ∃! p : Point, p ∈ openSegment ℝ (0 : Point)
      ((1/2 : ℝ) • (vertex n j + vertex n ((j+1)%n))) ∧ Critical b n p) ∧
    (∀ p : Point, Critical b n p → p = 0 ∨ ∃ j < n, p ∈ openSegment ℝ (0 : Point)
      ((1/2 : ℝ) • (vertex n j + vertex n ((j+1)%n)))) ∧
    (∀ p : Point, Critical b n p →
      DifferentiableAt ℝ (potential b n) p ∧
      DifferentiableAt ℝ (fderiv ℝ (potential b n)) p ∧
      Function.Injective (fderiv ℝ (fderiv ℝ (potential b n)) p) ∧
      HasMorseIndex (fderiv ℝ (fderiv ℝ (potential b n)) p) (if p = 0 then 1 else 2)) := by
  obtain ⟨ho,hf,hc,hu,ha,hd⟩ := riesz_polygon n hn b hb hb1
  refine ⟨ho,hf,hc,hu,ha,fun p hp => ?_⟩
  exact ⟨(hd p hp).1,(hd p hp).2.1,(hd p hp).2.2,morse_index hb hb1 hn hp⟩

end Polygon.Riesz
