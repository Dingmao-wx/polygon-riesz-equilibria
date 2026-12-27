import Polygon.Base

noncomputable section

open Real Finset

namespace Polygon

/-- The Fourier modes of orders one and two vanish by telescoping a sine
    difference over the polygon. -/
private theorem sum_cos_mode {n : ℕ} (hn : 3 ≤ n) (θ k : ℝ)
    (hk : k = 1 ∨ k = 2) :
    ∑ j ∈ range n, cos (k * (θ - angle n j)) = 0 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hk0 : 0 < k := by rcases hk with h | h <;> linarith
  have hkn : k < n := by rcases hk with h | h <;> linarith
  let b := k * π / n
  have hb : 0 < b := by unfold b; positivity
  have hbp : b < π := by
    unfold b
    rw [div_lt_iff₀ hn0, mul_comm π]
    exact mul_lt_mul_of_pos_right hkn pi_pos
  have hs : 0 < 2 * sin b := by
    exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi hb hbp)
  let f : ℕ → ℝ := fun j => sin (k * (θ - angle n j) + b)
  have hend : f n = f 0 := by
    have han : angle n n = 2 * π := mul_div_cancel_right₀ _ hn0.ne'
    have haz : angle n 0 = 0 := by simp [angle]
    dsimp only [f]
    rw [han, haz, sub_zero, show k * (θ - 2 * π) + b = (k * θ + b) - k * (2 * π) by ring]
    rcases hk with h | h
    · rw [h, one_mul (2 * π), sin_sub_two_pi]
    · rw [h, show 2 * θ + b - 2 * (2 * π) = (2 * θ + b - 2 * π) - 2 * π by ring,
        sin_sub_two_pi, sin_sub_two_pi]
  apply (mul_eq_zero.mp ?_).resolve_left hs.ne'
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ range n, (f j - f (j+1)) := by
      refine sum_congr rfl (fun j _ => ?_)
      have hj : k * (θ - angle n (j + 1)) + b = k * (θ - angle n j) - b := by
        unfold angle b
        push_cast
        ring
      dsimp only [f]
      rw [hj, sin_add, sin_sub]
      ring
    _ = 0 := by rw [sum_range_sub', hend, sub_self]

theorem sum_cos {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    ∑ j ∈ range n, c n θ j = 0 := by
  simpa only [c, one_mul] using sum_cos_mode hn θ 1 (Or.inl rfl)

theorem sum_sin {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    ∑ j ∈ range n, sin (θ - angle n j) = 0 := by
  rw [← sum_cos hn (θ - π / 2)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [c, show θ - π / 2 - angle n j = θ - angle n j - π / 2 by ring,
    cos_sub, cos_pi_div_two, sin_pi_div_two]
  ring

theorem sum_cos_sq {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    ∑ j ∈ range n, (c n θ j)^2 = (n : ℝ)/2 := by
  have h := sum_cos_mode hn θ 2 (Or.inr rfl)
  simp only [cos_two_mul, sum_sub_distrib, ← Finset.mul_sum, sum_const,
    card_range, nsmul_eq_mul, mul_one] at h
  unfold c
  linarith

theorem mid_cos_le {n : ℕ} (hn : 3 ≤ n) {j : ℕ} (hj : j < n) :
    c n (π/n) j ≤ cos (π/n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpos : 0 ≤ π / n := by positivity
  by_cases hj0 : j = 0
  · simp [c, angle, hj0]
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  have hl : π / n ≤ angle n j - π / n := by
    unfold angle
    rw [← sub_div, div_le_div_iff_of_pos_right hn0]
    nlinarith [mul_le_mul_of_nonneg_left hj1 pi_pos.le]
  have hr : π / n ≤ 2 * π - (angle n j - π / n) := by
    have hh : angle n j ≤ 2 * π := by
      rw [angle, div_le_iff₀ hn0]
      exact mul_le_mul_of_nonneg_left hjn (by positivity)
    linarith
  rw [c, ← cos_neg, neg_sub]
  by_cases hc : angle n j - π / n ≤ π
  · exact cos_le_cos_of_nonneg_of_le_pi hpos hc hl
  · rw [← cos_two_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hpos (by linarith) hr

end Polygon
