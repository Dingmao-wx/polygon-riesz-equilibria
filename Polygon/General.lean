import Polygon.Space
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Definitions for the Riesz extension. The Coulomb theorem in Polygon.lean
is independent and can be checked separately. -/
noncomputable section
open Real Finset MeasureTheory Set
namespace Polygon.Riesz

def field (b : ℝ) (n : ℕ) (p : Point) : Point :=
  ∑ j ∈ Finset.range n, ((distSq p (vertex n j)) ^ (-b-1)) • (p - vertex n j)
def ZeroAt (b : ℝ) (n : ℕ) (p : Point) : Prop :=
  (∀ j < n, p ≠ vertex n j) ∧ field b n p = 0
def zeros (b : ℝ) (n : ℕ) : Set Point := {p | ZeroAt b n p}
def potential (b : ℝ) (n : ℕ) (p : Point) : ℝ :=
  ∑ j ∈ Finset.range n, (distSq p (vertex n j)) ^ (-b)
def pot (b : ℝ) (n : ℕ) (θ r : ℝ) : ℝ := ∑ j ∈ Finset.range n, D n θ r j ^ (-b)
def radial (b : ℝ) (n : ℕ) (θ r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (c n θ j - r) * D n θ r j ^ (-b-1)
def angular (b : ℝ) (n : ℕ) (θ r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, sin (θ - angle n j) * D n θ r j ^ (-b-1)
def Q (b : ℝ) (n : ℕ) (θ x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, ((1+2*b)*c n θ j / (x - c n θ j)^2 +
      2*((c n θ j)^2 - 1) / (x - c n θ j)^3)
def F (b : ℝ) (n : ℕ) (θ x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (x - c n θ j)^(-b)
def U (b : ℝ) (n : ℕ) (u : ℝ) := exp (b*u) * F b n (π/n) (cosh u)
def W (b : ℝ) (n : ℕ) (u : ℝ) := exp (-2*b*u) * deriv (U b n) u

def C (b : ℝ) := ∫ t in Set.Ioi (0:ℝ), t^(-b) / (1+t)
def L (b a z : ℝ) := (b*(1+2*b)*z/a + b*(b+1)*(z^2-1)/a^2) * a^(-b)
end Polygon.Riesz
