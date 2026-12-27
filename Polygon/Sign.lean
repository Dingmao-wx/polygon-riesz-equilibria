import Polygon.PoissonSign
import Polygon.Hyper
import Polygon.HMono
import Polygon.Ratio
import Polygon.Abel
import Polygon.Link

/-! Sign propagation for the derivative of the rescaled potential.
It suffices to show that Q is strictly increasing wherever its right value
is nonpositive. No asymptotic estimate of the location of the crossing is needed. -/
noncomputable section
open Real Set MeasureTheory
namespace Polygon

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

private lemma Q_step {n : ℕ} (hn : 3 ≤ n) {x y : ℝ} (hx : 1 < x) (hxy : x < y)
    (hy : Q n (π/n) y ≤ 0) : Q n (π/n) x < Q n (π/n) y := by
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
  rw [Q_formula hn (g_mid hn) hv] at hy
  rw [Q_formula hn (g_mid hn) hu, Q_formula hn (g_mid hn) hv]
  have hm := R_inc h2 hu hv huv
  have hm' := a_decr h2 hu hv huv
  have hrv := nonpos_of_mul_nonpos_right hy (mul_pos hn0 (hA v hv))
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_sub_right hm 1)
    (mul_pos hn0 (hA u hu))) ?_
  exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hm'.le hn0.le) hrv

private lemma q_cont (n : ℕ) : ContinuousOn (Q n (π/n)) (Ioi 1) := by
  unfold Q
  apply continuousOn_finset_sum
  intro j _
  have h (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) : x - c n (π/n) j ≠ 0 :=
    (sub_pos.mpr ((cos_le_one _).trans_lt hx)).ne'
  exact (continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
    (fun x hx => pow_ne_zero _ (h x hx))).add
    (continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 3)
      (fun x hx => pow_ne_zero _ (h x hx)))

private lemma transfer {q : ℝ → ℝ} (hc : ContinuousOn q (Ioi 1))
    (hi : ∀ z, 1 < z → Integrable (fun t : ℝ => q (z + t^2)))
    (hs : ∀ {x y}, 1 < x → x < y → q y ≤ 0 → q x < q y)
    {x y : ℝ} (hx : 1 < x) (hxy : x < y) (h : 0 ≤ ∫ t : ℝ, q (x + t^2)) :
    0 < ∫ t : ℝ, q (y + t^2) := by
  have hp {z w : ℝ} (hz : 1 < z) (hzw : z < w) (hpos : 0 ≤ q z) : 0 < q w := by
    by_contra! hw
    exact not_le.mpr (hs hz hzw hw) (hw.trans hpos)
  have ct (z : ℝ) (hz : 1 < z) : Continuous (fun t : ℝ => q (z + t^2)) := by
    apply hc.comp_continuous (f := fun t : ℝ => z + t^2) (by fun_prop)
    intro t
    exact hz.trans_le (le_add_of_nonneg_right (sq_nonneg t))
  by_cases hqx : 0 ≤ q x
  · have hy := hx.trans hxy
    have p (t : ℝ) := hp hx (hxy.trans_le (le_add_of_nonneg_right (sq_nonneg t))) hqx
    exact integral_pos_of_integrable_nonneg_nonzero (ct y hy) (hi y hy)
      (fun t => (p t).le) (p 0).ne'
  have hex : ∃ t : ℝ, 0 ≤ q (x + t^2) := by
    by_contra no
    have hn (t : ℝ) : q (x + t^2) < 0 := not_le.mp (fun he => no ⟨t, he⟩)
    have pos := integral_pos_of_integrable_nonneg_nonzero (ct x hx).neg (hi x hx).neg
      (fun t => (neg_pos.mpr (hn t)).le) (neg_pos.mpr (hn 0)).ne'
    simp only [Pi.neg_apply, integral_neg, neg_pos] at pos
    exact (not_lt.mpr h) pos
  obtain ⟨t,ht⟩ := hex
  obtain ⟨a, ha, h0⟩ := intermediate_value_Icc (le_add_of_nonneg_right (sq_nonneg t))
    (hc.mono (fun _ hw => hx.trans_le hw.1)) (show (0:ℝ) ∈ Icc (q x) (q (x+t^2)) from
      ⟨(not_le.mp hqx).le, ht⟩)
  have ha1 := hx.trans_le ha.1
  have neg (z : ℝ) (hz : 1 < z) (hza : z < a) : q z < 0 :=
    (hs hz hza h0.le).trans_le h0.le
  exact abel_transfer ha1 hc (fun _ hu _ hv huv => hs hu.1 huv (neg _ hv.1 hv.2).le)
    neg h0 (fun _ hz => hp ha1 hz h0.ge) hi hx hxy h

theorem W_sign {n : ℕ} (hn : 3 ≤ n) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (h : 0 ≤ deriv (W n) a) : 0 < deriv (W n) b := by
  have hb := ha.trans hab
  rw [(W_link n ha).deriv] at h
  rw [(W_link n hb).deriv]
  exact mul_pos (by positivity) (transfer (q_cont n) (fun _ hx => q_integrable n hx)
    (Q_step hn) (one_lt_cosh.mpr ha.ne') (cosh_strictMonoOn ha.le hb.le hab)
    (nonneg_of_mul_nonneg_right h (by positivity)))

end Polygon
