import Polygon.Space
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real Finset
namespace Polygon

theorem ray_distSq (n : ℕ) (θ r : ℝ) (j : ℕ) :
    distSq (ray θ r) (vertex n j) = D n θ r j := by
  simp only [distSq, vertex, ray, D, c, cos_sub]
  linear_combination r^2 * (cos_sq_add_sin_sq θ) + cos_sq_add_sin_sq (angle n j)

/-- The polar components of the Coulomb field are the negative radial
potential derivative and the tangential sum, respectively. -/
theorem field_ray (n : ℕ) (θ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    field n (ray θ r) =
      radial n θ r • ((-cos θ, -sin θ, 0) : Point) +
      angular n θ r • ((-sin θ, cos θ, 0) : Point) := by
  unfold field radial angular
  rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  have hD : 0 < D n θ r j := by
    unfold D c
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hr1)),
      mul_nonneg hr.le (sub_nonneg.mpr (cos_le_one (θ - angle n j)))]
  rw [ray_distSq, pow_succ, sq_sqrt hD.le]
  have hden : D n θ r j * √(D n θ r j) ≠ 0 := by positivity
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, vertex, ray, smul_eq_mul, c, sin_sub, cos_sub, one_mul, sub_self, mul_zero,
    add_zero]
  · field_simp
    linear_combination (D n θ r j * √(D n θ r j))^2 * cos (angle n j) * (cos_sq_add_sin_sq θ)
  · field_simp
    linear_combination (D n θ r j * √(D n θ r j))^2 * sin (angle n j) * (cos_sq_add_sin_sq θ)

theorem ray_zero_iff (n : ℕ) (θ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ZeroAt n (ray θ r) ↔ radial n θ r = 0 ∧ angular n θ r = 0 := by
  rw [ZeroAt, field_ray n θ hr hr1]
  constructor
  · rintro ⟨_, h⟩
    have hx := congrArg Prod.fst h
    have hy := congrArg (fun p : Point => p.2.1) h
    change radial n θ r * (-cos θ) + angular n θ r * (-sin θ) = 0 at hx
    change radial n θ r * (-sin θ) + angular n θ r * cos θ = 0 at hy
    constructor
    · linear_combination -cos θ * hx - sin θ * hy - radial n θ r * (cos_sq_add_sin_sq θ)
    · linear_combination -sin θ * hx + cos θ * hy - angular n θ r * (cos_sq_add_sin_sq θ)
  · rintro ⟨hR, hA⟩
    refine ⟨fun j _ h => ?_, by simp [hR, hA]⟩
    have he := congrArg radius h
    rw [vertex, radius_ray θ hr.le, radius_ray _ (by norm_num)] at he
    exact hr1.ne he

end Polygon
