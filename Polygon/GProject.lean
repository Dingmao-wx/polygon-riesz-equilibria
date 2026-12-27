import Polygon.General
import Polygon.Project

noncomputable section
open Real Finset
namespace Polygon.Riesz

/-- Decompose the field into its radial and tangential components. -/
theorem field_ray (b : ℝ) (n : ℕ) (θ r : ℝ) :
    field b n (ray θ r) =
      radial b n θ r • ((-cos θ, -sin θ, 0) : Point) +
      angular b n θ r • ((-sin θ, cos θ, 0) : Point) := by
  unfold field radial angular
  rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rw [ray_distSq]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, vertex, ray, smul_eq_mul, c, sin_sub, cos_sub, one_mul, sub_self, mul_zero,
    add_zero]
  · linear_combination D n θ r j ^ (-b-1) * cos (angle n j) * (cos_sq_add_sin_sq θ)
  · linear_combination D n θ r j ^ (-b-1) * sin (angle n j) * (cos_sq_add_sin_sq θ)

theorem ray_zero_iff (b : ℝ) (n : ℕ) (θ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ZeroAt b n (ray θ r) ↔ radial b n θ r = 0 ∧ angular b n θ r = 0 := by
  rw [ZeroAt, field_ray b n θ r]
  constructor
  · rintro ⟨_, h⟩
    have hx := congrArg Prod.fst h
    have hy := congrArg (fun p : Point => p.2.1) h
    change radial b n θ r * (-cos θ) + angular b n θ r * (-sin θ) = 0 at hx
    change radial b n θ r * (-sin θ) + angular b n θ r * cos θ = 0 at hy
    constructor
    · linear_combination -cos θ * hx - sin θ * hy - radial b n θ r * (cos_sq_add_sin_sq θ)
    · linear_combination -sin θ * hx + cos θ * hy - angular b n θ r * (cos_sq_add_sin_sq θ)
  · rintro ⟨hR, hA⟩
    refine ⟨fun j _ h => ?_, by simp [hR, hA]⟩
    have he := congrArg radius h
    rw [vertex, radius_ray θ hr.le, radius_ray _ (by norm_num)] at he
    exact hr1.ne he

/-- Cyclically permuting the vertices by one step preserves a radial sum. -/
private theorem radial_step (b : ℝ) {n : ℕ} (hn : 3 ≤ n) (θ r : ℝ) :
    radial b n (θ + angle n 1) r = radial b n θ r := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let f := fun (x : ℝ) (j : ℕ) =>
    (c n x j - r) * D n x r j ^ (-b-1)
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

theorem radial_period (b : ℝ) {n : ℕ} (hn : 3 ≤ n) (θ r : ℝ) (k : ℕ) :
    radial b n (θ + angle n k) r = radial b n θ r := by
  induction k with
  | zero => simp [angle]
  | succ k ih =>
    have h : θ + angle n (k + 1) = θ + angle n k + angle n 1 := by
      unfold angle
      push_cast
      ring
    rw [h, radial_step b hn, ih]

end Polygon.Riesz
