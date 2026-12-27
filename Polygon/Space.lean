import Polygon.Base

noncomputable section
open Real Finset
namespace Polygon

abbrev Point := ℝ × ℝ × ℝ
def ray (θ r : ℝ) : Point := (r * cos θ, r * sin θ, 0)
def vertex (n j : ℕ) : Point := ray (angle n j) 1
def distSq (p v : Point) : ℝ := (p.1-v.1)^2 + (p.2.1-v.2.1)^2 + (p.2.2-v.2.2)^2
/-- The Coulomb field, with common positive constants suppressed. -/
def field (n : ℕ) (p : Point) : Point :=
  ∑ j ∈ range n, (1 / (√(distSq p (vertex n j)))^3 : ℝ) • (p - vertex n j)
/-- Charges are excluded even though division is total in Lean. -/
def ZeroAt (n : ℕ) (p : Point) : Prop :=
  (∀ j < n, p ≠ vertex n j) ∧ field n p = 0
def zeros (n : ℕ) : Set Point := {p | ZeroAt n p}
def radius (p : Point) : ℝ := √(p.1^2 + p.2.1^2)
def apothem (n : ℕ) : ℝ := cos (π/n)
def onSpoke (n j : ℕ) : Set Point :=
  {p | ∃ r : ℝ, 0 < r ∧ r < apothem n ∧ p = ray (mid n j) r}

theorem radius_ray (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) : radius (ray θ r) = r := by
  simp only [radius, ray, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr]

end Polygon
