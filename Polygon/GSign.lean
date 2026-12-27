import Polygon.PoissonSign
import Polygon.GHyper
import Polygon.HMono
import Polygon.Ratio
import Polygon.GAbel
import Polygon.GLink

/-! Sign propagation for the derivative of the rescaled potential.
It suffices to show that Q is strictly increasing wherever its right value
is nonpositive. No asymptotic estimate of the location of the crossing is needed. -/
noncomputable section
open Real Set MeasureTheory
namespace Polygon.Riesz

private lemma pos_cosh_rep {x : ℝ} (hx : 1 < x) :
    ∃ u : ℝ, 0 < u ∧ cosh u = x := by
  have hsq : 0 < x ^ 2 - 1 := by nlinarith
  refine ⟨arsinh (√(x^2-1)), arsinh_pos_iff.mpr (Real.sqrt_pos.mpr hsq), ?_⟩
  rw [cosh_arsinh, Real.sq_sqrt hsq.le, add_sub_cancel, Real.sqrt_sq (by linarith : 0 ≤ x)]

private lemma R_inc {n : ℝ} (hn : 2 < n) : StrictMonoOn (R n) (Ioi 0) := by
  intro u hu v hv huv
  have hn0 : 0 < n := by linarith
  have hv' : 0 < v := hv
  have hu' : 0 < u := hu
  have h : 0 < u * (cosh (n*u/2) / sinh (n*u/2)) / n^2 := by positivity
  exact lt_trans (mul_lt_mul_of_pos_left (ratio_strictMonoOn hn hu hv huv) h)
    (mul_lt_mul_of_pos_right (coth_incr hn hu hv huv) (ratio_pos hn hv))

private lemma Q_step {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n) {x y : ℝ} (hx : 1 < x) (hxy : x < y)
    (hy : Q b n (π/n) y ≤ 0) : Q b n (π/n) x < Q b n (π/n) y := by
  obtain ⟨u, hu, rfl⟩ := pos_cosh_rep hx
  obtain ⟨v, hv, rfl⟩ := pos_cosh_rep (hx.trans hxy)
  have huv : u < v := by
    by_contra! h
    exact not_le.mpr hxy (cosh_strictMonoOn.monotoneOn hv.le hu.le h)
  have h2 : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hn0 : (0:ℝ) < n := by positivity
  have hA (z : ℝ) (hz : 0 < z) : 0 < A n z := by
    unfold A
    rw [Real.tanh_eq_sinh_div_cosh]
    positivity
  rw [Q_formula b hn (g_mid hn) hv] at hy
  rw [Q_formula b hn (g_mid hn) hu, Q_formula b hn (g_mid hn) hv]
  have hm := mul_lt_mul_of_pos_left (R_inc h2 hu hv huv) (show 0 < 2*b by positivity)
  have hm' := a_decr h2 hu hv huv
  have hrv := nonpos_of_mul_nonpos_right hy (mul_pos hn0 (hA v hv))
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_sub_right hm 1)
    (mul_pos hn0 (hA u hu))) ?_
  exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hm'.le hn0.le) hrv

theorem W_diff (b : ℝ) (n : ℕ) : DifferentiableOn ℝ (W b n) (Ioi 0) :=
  fun _ hu => (W_deriv b hu).differentiableAt.differentiableWithinAt

theorem W_sign {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    (x y : ℝ) (hx : 0 < x) (hxy : x < y)
    (h : 0 ≤ deriv (W b n) x) : 0 < deriv (W b n) y := by
  have hy := hx.trans hxy
  have h1 := one_lt_cosh.mpr hx.ne'
  have h2 := cosh_strictMonoOn hx.le hy.le hxy
  rcases hb1.eq_or_lt with rfl | hb1
  · rw [(W_one n hx).deriv] at h
    rw [(W_one n hy).deriv]
    have hq := nonneg_of_mul_nonneg_right h (exp_pos _)
    apply mul_pos (exp_pos _)
    by_contra! he
    exact not_le.mpr (Q_step hb hn h1 h2 he) (he.trans hq)
  · rw [(W_link hb hb1 n hx).deriv] at h
    rw [(W_link hb hb1 n hy).deriv]
    have hc := C_pos hb hb1
    exact mul_pos (by positivity) (transfer' hb (fun _ hz => q_integrable hb hb1 n hz)
      (Q_step hb hn) h1 h2 (nonneg_of_mul_nonneg_right h (by positivity)))

end Polygon.Riesz
