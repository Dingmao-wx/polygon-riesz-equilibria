import Polygon.Base

/-! The angular grid in the half-open fundamental interval. -/

noncomputable section
open Real Finset
namespace Polygon

theorem scale_angle {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (n : ℝ) * angle n j = (2 * (j : ℝ)) * π := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold angle
  field_simp
  ring

theorem scale_mid {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (n : ℝ) * mid n j = (2 * (j : ℝ) + 1) * π := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [mid, mul_add, scale_angle hn]
  field_simp
  ring

theorem classify {n : ℕ} (hn : 3 ≤ n) {θ : ℝ}
    (hl : 0 ≤ θ) (hr : θ < 2 * π) (hs : sin (n * θ) = 0) :
    (∃ j < n, θ = angle n j) ∨ (∃ j < n, θ = mid n j) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hk0 : (0 : ℝ) ≤ k := by
    apply (mul_le_mul_right Real.pi_pos).mp
    rw [zero_mul, hk]
    exact mul_nonneg hn'.le hl
  have hkn : (k : ℝ) < 2 * (n : ℝ) := by
    apply (mul_lt_mul_right Real.pi_pos).mp
    rw [hk]
    linarith [mul_lt_mul_of_pos_left hr hn']
  have h0 : (0 : ℤ) ≤ k := by exact_mod_cast hk0
  have h2 : k < 2 * (n : ℤ) := by exact_mod_cast hkn
  let j := k.toNat / 2
  have hj : j < n := by unfold j; omega
  have hpar : k = 2 * (j : ℤ) ∨ k = 2 * (j : ℤ) + 1 := by unfold j; omega
  rcases hpar with he | ho
  · refine Or.inl ⟨j, hj, mul_left_cancel₀ hn'.ne' ?_⟩
    rw [scale_angle hn, ← hk, he]
    push_cast
    ring
  · refine Or.inr ⟨j, hj, mul_left_cancel₀ hn'.ne' ?_⟩
    rw [scale_mid hn, ← hk, ho]
    push_cast
    ring

theorem mid_sin {n j : ℕ} (hn : 3 ≤ n) : sin (n * mid n j) = 0 := by
  rw [scale_mid hn]
  convert Real.sin_nat_mul_pi (2 * j + 1) using 1
  push_cast
  ring

theorem mid_bounds {n j : ℕ} (hn : 3 ≤ n) (hj : j < n) :
    0 ≤ mid n j ∧ mid n j < 2 * π := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · unfold mid angle
    positivity
  · apply (mul_lt_mul_left hn').mp
    rw [scale_mid hn]
    have h : 2 * (j : ℝ) + 1 < 2 * (n : ℝ) := by
      exact_mod_cast (show 2 * j + 1 < 2 * n by omega)
    linarith [mul_lt_mul_of_pos_right h Real.pi_pos]

theorem mid_inj {n i j : ℕ} (hn : 3 ≤ n) (hi : i < n) (hj : j < n)
    (hc : cos (mid n i) = cos (mid n j)) (hs : sin (mid n i) = sin (mid n j)) :
    i = j := by
  obtain ⟨hi₀, hi₂⟩ := mid_bounds hn hi
  obtain ⟨hj₀, hj₂⟩ := mid_bounds hn hj
  have hcos : cos (mid n i - mid n j) = 1 := by
    rw [Real.cos_sub, hc, hs]
    nlinarith [Real.sin_sq_add_cos_sq (mid n j)]
  have h : mid n i = mid n j := sub_eq_zero.mp
    ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp hcos)
  have he := congrArg (fun t : ℝ => (n : ℝ) * t) h
  dsimp only at he
  rw [scale_mid hn, scale_mid hn] at he
  have h' := mul_right_cancel₀ Real.pi_pos.ne' he
  have hij : (i : ℝ) = (j : ℝ) := by linarith
  exact_mod_cast hij

end Polygon
