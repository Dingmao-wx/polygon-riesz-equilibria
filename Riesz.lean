import Polygon.GCount
import Polygon.Gradient
import Polygon.JPolar
import Polygon.Normal
import Polygon.Simple
import Polygon.Tangent

/-! Riesz potentials on three-dimensional space: sharp critical point count
and injectivity of the actual second Fréchet derivative at every critical point. -/
noncomputable section
open Real Set
namespace Polygon.Riesz

/-- Critical points are only defined off the charges. -/
def Critical (b : ℝ) (n : ℕ) (p : Point) : Prop :=
  (∀ j < n, p ≠ vertex n j) ∧ fderiv ℝ (potential b n) p = 0

theorem critical_iff {b : ℝ} (hb : 0 < b) {n : ℕ} {p : Point} :
    Critical b n p ↔ ZeroAt b n p :=
  ⟨fun h => (potential_critical_iff hb h.1).mp h.2,
   fun h => ⟨h.1, (potential_critical_iff hb h.1).mpr h⟩⟩

private theorem kernel_origin {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n)
    {v : Point} (hv : v.2.2 = 0) (hk : fderiv ℝ (field b n) 0 v = 0) : v = 0 := by
  by_contra hv0
  obtain ⟨hr, θ, _, _, he⟩ := plane_ray hv hv0
  have h : v = radius v • ray θ 1 := by
    simpa [ray] using he
  rw [h, map_smul] at hk
  have h0 : ray θ 0 = 0 := by simp [ray]
  have hd := field_diff b n (origin b hn).1
  have hu := (smul_eq_zero.mp hk).resolve_left hr.ne'
  rw [← h0] at hd hu
  have heq := (radial_kernel hd (hu.trans h0)).unique (radial_deriv_zero b (sum_cos_sq hn θ))
  exact (show 0 < b * (n:ℝ) by positivity).ne heq

theorem jacobian_injective {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    {p : Point} (hp : ZeroAt b n p) : Function.Injective (fderiv ℝ (field b n) p) := by
  suffices h : ∀ v, fderiv ℝ (field b n) p v = 0 → v = 0 by
    intro x y he
    exact sub_eq_zero.mp (h (x-y) (by rw [map_sub, he, sub_self]))
  intro v hk
  have hv := kernel_planar hn hp (inside b hn hp).1 hk
  obtain ⟨r, hr, ha, he⟩ := zero_set hb hb1 hn
  have hm : p ∈ zeros b n := hp
  rw [he] at hm
  rcases hm with h | ⟨j, _, rfl⟩
  · subst p
    exact kernel_origin hb hn hv hk
  have hr1 : r < 1 := ha.trans_le (cos_le_one _)
  have hh := (ray_zero_iff b n _ hr hr1).mp hp
  have hw := W_root_neg hb hn (W_diff b n) (W_sign hb hb1 hn)
    (neg_pos.mpr (log_neg hr hr1)) (W_zero hn hr hr1 hh.1)
  exact polar_kernel (field_diff b n hp.1) hp.2
    (fun s h h1 => (angular_zero_iff hb hb1 hn _ h h1).mpr (mid_sin hn))
    (radial_simple hn hr hr1 hh.1 hw)
    (angular_simple hn (mid_sin hn) hh.2 (angular_factor hb hb1 hn hr hr1))
    hr hr1 hv hk

/-- All critical points have a genuine second derivative, with trivial kernel. -/
theorem nondegenerate {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    {p : Point} (hp : Critical b n p) :
    DifferentiableAt ℝ (potential b n) p ∧
    DifferentiableAt ℝ (fderiv ℝ (potential b n)) p ∧
    Function.Injective (fderiv ℝ (fderiv ℝ (potential b n)) p) := by
  have hd := field_diff b n hp.1
  exact ⟨(potential_grad b n hp.1).differentiableAt,
    (potential_hessian b hp.1 hd).differentiableAt,
    hessian_injective hb hp.1 hd (jacobian_injective hb hb1 hn ((critical_iff hb).mp hp))⟩

/-- Main result for every real exponent in the interval (0,1]. -/
theorem riesz_polygon (n : ℕ) (hn : 3 ≤ n) (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
    Critical b n 0 ∧ {p | Critical b n p}.Finite ∧ {p | Critical b n p}.ncard = n + 1 ∧
    (∀ j < n, ∃! p : Point, p ∈ openSegment ℝ (0 : Point)
      ((1/2 : ℝ) • (vertex n j + vertex n ((j+1)%n))) ∧ Critical b n p) ∧
    (∀ p : Point, Critical b n p → p = 0 ∨ ∃ j < n, p ∈ openSegment ℝ (0 : Point)
      ((1/2 : ℝ) • (vertex n j + vertex n ((j+1)%n)))) ∧
    (∀ p : Point, Critical b n p →
      DifferentiableAt ℝ (potential b n) p ∧
      DifferentiableAt ℝ (fderiv ℝ (potential b n)) p ∧
      Function.Injective (fderiv ℝ (fderiv ℝ (potential b n)) p)) := by
  obtain ⟨ho,hf,hc,hs,ha⟩ := field_theorem hb hb1 n hn
  have he : {p | Critical b n p} = zeros b n := Set.ext fun _ => critical_iff hb
  rw [he]
  refine ⟨(critical_iff hb).mpr ho, hf, hc, ?_, fun p h => ha p ((critical_iff hb).mp h),
    fun _ h => nondegenerate hb hb1 hn h⟩
  intro j hj
  simpa only [critical_iff hb] using hs j hj

end Polygon.Riesz
#print axioms Polygon.Riesz.riesz_polygon
