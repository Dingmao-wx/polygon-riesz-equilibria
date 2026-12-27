import Polygon.Base

noncomputable section
open Real Finset
namespace Polygon

theorem angle_cos {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : cos (n * angle n k) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [show (n : ℝ) * angle n k = k * (2 * π) by
        unfold angle
        field_simp
        ring]
  exact cos_nat_mul_two_pi k

/-- Cyclically permuting the vertices by one step preserves a radial sum. -/
private theorem radial_step {n : ℕ} (hn : 3 ≤ n) (θ r : ℝ) :
    radial n (θ + angle n 1) r = radial n θ r := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let f := fun (x : ℝ) (j : ℕ) =>
    (c n x j - r) / (D n x r j * √(D n x r j))
  have wrap : f (θ + angle n 1) n = f (θ + angle n 1) 0 := by
    have ha : angle n n = 2 * π := by
      unfold angle
      exact mul_div_cancel_right₀ _ hn'
    have h0 : angle n 0 = 0 := by simp [angle]
    dsimp only [f, D, c]
    rw [ha, h0, sub_zero, cos_sub_two_pi]
  have step (j : ℕ) : f (θ + angle n 1) (j + 1) = f θ j := by
    have h : θ + angle n 1 - angle n (j + 1) = θ - angle n j := by
      unfold angle
      push_cast
      ring
    dsimp only [f, D, c]
    rw [h]
  have hsum := (sum_range_succ (f (θ + angle n 1)) n).symm.trans
    (sum_range_succ' (f (θ + angle n 1)) n)
  rw [wrap] at hsum
  exact (add_right_cancel hsum).trans (sum_congr rfl (fun j _ => step j))

theorem radial_period {n : ℕ} (hn : 3 ≤ n) (θ r : ℝ) (k : ℕ) :
    radial n (θ + angle n k) r = radial n θ r := by
  induction k with
  | zero => simp [angle]
  | succ k ih =>
    have h : θ + angle n (k + 1) = θ + angle n k + angle n 1 := by
      unfold angle
      push_cast
      ring
    rw [h, radial_step hn, ih]

end Polygon
