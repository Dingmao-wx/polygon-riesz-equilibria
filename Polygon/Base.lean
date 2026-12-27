import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
noncomputable section
open Real Finset
namespace Polygon
def angle (n j : ℕ) : ℝ := 2 * π * j / n
def mid (n j : ℕ) : ℝ := π / n + angle n j
def c (n : ℕ) (θ : ℝ) (j : ℕ) : ℝ := cos (θ - angle n j)
def D (n : ℕ) (θ r : ℝ) (j : ℕ) : ℝ := 1 + r^2 - 2*r*c n θ j
def pot (n : ℕ) (θ r : ℝ) : ℝ := ∑ j ∈ range n, 1 / √(D n θ r j)
def radial (n : ℕ) (θ r : ℝ) : ℝ :=
  ∑ j ∈ range n, (c n θ j - r) / (D n θ r j * √(D n θ r j))
def angular (n : ℕ) (θ r : ℝ) : ℝ :=
  ∑ j ∈ range n, sin (θ - angle n j) / (D n θ r j * √(D n θ r j))
def g (n : ℕ) (θ x : ℝ) : ℝ := ∑ j ∈ range n, 1 / (x - c n θ j)
def Q (n : ℕ) (θ x : ℝ) : ℝ :=
  ∑ j ∈ range n, (2*c n θ j / (x - c n θ j)^2 +
      2*((c n θ j)^2 - 1) / (x - c n θ j)^3)
def F (n : ℕ) (θ x : ℝ) : ℝ := ∑ j ∈ range n, 1 / √(x - c n θ j)
def U (n : ℕ) (u : ℝ) := exp (u/2) * F n (π/n) (cosh u)
def W (n : ℕ) (u : ℝ) := exp (-u) * deriv (U n) u
end Polygon
