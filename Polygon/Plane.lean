import Polygon.Space
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Real
namespace Polygon

/-- Every noncentral planar point has a positive radius and a direction in [0, 2π). -/
theorem plane_ray {p : Point} (hz : p.2.2 = 0) (hp : p ≠ 0) :
    0 < radius p ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * π ∧ p = ray θ (radius p) := by
  let z : ℂ := ⟨p.1, p.2.1⟩
  have hr : radius p = ‖z‖ := by
    rw [radius, Complex.norm_def, Complex.normSq_apply, pow_two, pow_two]
  have he : p = ray z.arg ‖z‖ := by
    rw [ray, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    exact Prod.ext rfl (Prod.ext rfl hz)
  rw [hr]
  constructor
  · refine lt_of_le_of_ne (norm_nonneg z) ?_
    intro h
    apply hp
    rw [he, ← h]
    simp [ray]
  · rcases le_or_gt 0 z.arg with h | h
    · exact ⟨z.arg, h, by linarith [z.arg_le_pi, Real.pi_pos], he⟩
    · refine ⟨z.arg + 2 * π, by linarith [z.neg_pi_lt_arg, Real.pi_pos], by linarith, ?_⟩
      simpa only [ray, Real.cos_add_two_pi, Real.sin_add_two_pi] using he

end Polygon
