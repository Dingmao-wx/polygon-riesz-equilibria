import Polygon.Profile

noncomputable section
open Real Finset
namespace Polygon.Riesz

private lemma power_cosh (n : ℕ) {u : ℝ} (hu : 0 < u) :
    cosh u ^ n ≤ cosh (n*u) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,cosh_add]
    exact (mul_le_mul_of_nonneg_right ih (cosh_pos u).le).trans
      (le_add_of_nonneg_right (mul_nonneg (sinh_nonneg_iff.mpr (by positivity))
        (sinh_pos_iff.mpr hu).le))

/-- An explicit uniform O(x^(-n-1)) bound, also valid at w = ±1. -/
theorem profile_decay {n : ℕ} (hn : 3 ≤ n) {x w : ℝ} (hx : 2 ≤ x) (hw : w ≤ 1) :
    0 < deriv (profile n x) w ∧ deriv (profile n x) w ≤ 8*n / x^(n+1) := by
  have hx' : 1 < x := by linarith
  have hl := level_ge hn hx'
  have hd : 0 < level n x - w := by linarith
  obtain ⟨hdiff,hp⟩ := profile_diff hn hx' (sub_pos.mp hd)
  rw [hdiff.deriv]
  refine ⟨hp,?_⟩
  have hg : g n 0 x ≤ (n:ℝ)*(2/x) := by
    rw [show (n:ℝ)*(2/x) = ∑ _j ∈ range n, (2/x) by simp]
    apply sum_le_sum
    intro j _
    have hc : c n 0 j ≤ 1 := cos_le_one _
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hl' : x^n ≤ level n x := by
    obtain ⟨u,hu,rfl⟩ := pos_cosh_rep hx'
    rw [level_cosh n hu]
    exact power_cosh n hu
  have h1 : 0 < x := by linarith
  have h2 : 0 < level n x := by linarith
  have hh : level n x ≤ 2*(level n x-w) := by linarith
  have hh2 : level n x ^ 2 ≤ 4*(level n x-w)^2 := by nlinarith
  have hq : (level n x-1)/(level n x-w)^2 ≤ 4/x^n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ level n x * level n x := mul_le_mul (by linarith) hl' (by positivity) h2.le
      _ ≤ _ := by nlinarith
  rw [mul_div_assoc]
  calc
    _ ≤ (n:ℝ)*(2/x)*(4/x^n) := mul_le_mul hg hq
      (div_nonneg (by linarith) (sq_nonneg _)) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp; ring

/-- Strictly increasing profile for the unscaled potential in (2.2). -/
theorem angular_representation {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ H : ℝ → ℝ, (∀ θ, pot b n θ r = H (cos (n*θ))) ∧
      (∀ w ∈ Set.Icc (-1:ℝ) 1, 0 < deriv H w) := by
  let u := -log r
  have hu : 0 < u := neg_pos.mpr (log_neg hr hr1)
  have hx := one_lt_cosh.mpr hu.ne'
  have he : exp (-u) = r := by simp [u,exp_log hr]
  refine ⟨fun w => (2*r)^(-b) * angularProfile b n (cosh u) w,fun θ => ?_,fun w hw => ?_⟩
  · have h := polar_change b n θ u
    rw [he,profile_F hb hb1 hn hx] at h
    exact h
  · obtain ⟨a,ha,hd⟩ := angularProfile_positive hb hb1 hn hx hw.2
    rw [(hd.const_mul ((2*r)^(-b))).deriv]
    positivity

end Polygon.Riesz
