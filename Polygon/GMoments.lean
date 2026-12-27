import Polygon.General
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Riesz moments

The change of variables $t=ax$ evaluates the first moment up to the positive
constant $C(b)$. Integration of the derivatives of $t^{1-b}/(a+t)^k$ gives
the second and third moments without evaluating that constant.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace Polygon.Riesz

theorem mom1_int {b a : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t^(-b) / (a+t)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun t : ℝ => t^(-b)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    apply (Integrable.div_const hi a).mono'
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < t^(-b) / (a+t))]
      exact div_le_div_of_nonneg_left (by positivity) ha (le_add_of_nonneg_right ht0.le)
  · have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -b - 1 < -1) zero_lt_one
    apply Integrable.mono' hi
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht0 := zero_lt_one.trans (mem_Ioi.mp ht)
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < t^(-b) / (a+t)), rpow_sub_one ht0.ne']
      exact div_le_div_of_nonneg_left (by positivity) ht0 (le_add_of_nonneg_left ha.le)

theorem C_pos {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : 0 < C b := by
  have hp {t : ℝ} (ht : 0 < t) : 0 < t^(-b) / (1+t) := by positivity
  have hn : 0 ≤ᶠ[ae (volume.restrict (Ioi (0:ℝ)))] (fun t : ℝ => t^(-b) / (1+t)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (hp ht).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn (mom1_int hb hb1 zero_lt_one)).mpr
  apply lt_of_lt_of_le (b := volume (Ioi (0:ℝ)))
  · simp
  · exact measure_mono (fun _ ht => ⟨(hp ht).ne', ht⟩)

private lemma next_moment_int {a b : ℝ} (ha : 0 < a) {k : ℕ}
    (hi : IntegrableOn (fun t : ℝ => t^(-b) / (a+t)^k) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => t^(-b) / (a+t)^(k+1)) (Ioi 0) := by
  apply (Integrable.div_const hi a).mono'
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < t^(-b) / (a+t)^(k+1)), div_div,
      pow_succ (a+t) k]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht0.le) (by positivity))

theorem mom2_int {b a : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t^(-b) / (a+t)^2) (Ioi 0) := by
  apply next_moment_int ha (k := 1)
  simpa only [pow_one] using mom1_int hb hb1 ha

theorem mom3_int {b a : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t^(-b) / (a+t)^3) (Ioi 0) :=
  next_moment_int ha (k := 2) (mom2_int hb hb1 ha)

theorem mom1 {b a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0:ℝ), t^(-b) / (a+t)) = C b * a^(-b) := by
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => t^(-b) / (a+t)) 0 ha
  rw [mul_zero, smul_eq_mul] at h
  have hc : (∫ t in Ioi (0:ℝ), (a*t)^(-b) / (a+a*t)) =
      ∫ t in Ioi (0:ℝ), (a^(-b) / a) * (t^(-b) / (1+t)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only
    rw [mul_rpow ha.le ht0.le]
    field_simp
    ring
  rw [integral_const_mul] at hc
  dsimp only at h
  rw [hc] at h
  unfold C
  rw [inv_mul_eq_div] at h
  have h' := (div_eq_iff ha.ne').mp h.symm
  rw [h']
  field_simp
  ring

private lemma tlimit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ => t^(1-b) / (a+t)^k) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_rpow_neg_atTop hb)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    positivity
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    have ht0 := zero_lt_one.trans ht
    rw [show 1 - b = -b + 1 by ring, rpow_add_one ht0.ne', div_le_iff₀ (by positivity)]
    have ht1 : t ≤ (a+t)^k :=
      calc t ≤ a+t := le_add_of_nonneg_left ha.le
           _ = (a+t)^1 := by rw [pow_one]
           _ ≤ (a+t)^k := pow_le_pow_right₀ (by linarith) hk
    exact mul_le_mul_of_nonneg_left ht1 (by positivity)

theorem mom2 {b a : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : 0 < a) :
    (∫ t in Ioi (0:ℝ), t^(-b) / (a+t)^2) = C b * b * a^(-b-1) := by
  have hcont : ContinuousWithinAt (fun x : ℝ => x^(1-b) / (a+x)) (Ici 0) 0 :=
    ((continuous_rpow_const (by linarith : 0 ≤ 1 - b)).continuousAt.div
      ((continuousAt_const (y := a)).add (continuousAt_id' (0:ℝ))) (by simp [ha.ne'])).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun x : ℝ => x^(1-b) / (a+x))
        (a * (t^(-b) / (a+t)^2) - b * (t^(-b) / (a+t))) t := by
    have ht0 : 0 < t := ht
    have h := (Real.hasDerivAt_rpow_const (x := t) (p := 1-b) (Or.inl ht0.ne')).div
      ((hasDerivAt_id' t).const_add a) (by positivity)
    convert h using 1
    dsimp only
    rw [show 1 - b - 1 = -b by ring, show 1 - b = -b + 1 by ring, rpow_add_one ht0.ne']
    field_simp
    ring
  have hi := Integrable.const_mul (mom2_int hb hb1 ha) a
  have hj := Integrable.const_mul (mom1_int hb hb1 ha) b
  have ht : Tendsto (fun t : ℝ => t^(1-b) / (a+t)) atTop (𝓝 0) := by
    simpa only [pow_one] using tlimit ha hb (k := 1) le_rfl
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd (hi.sub hj) ht
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul, mom1 ha,
      Real.zero_rpow (by linarith : 1-b ≠ 0), zero_div, sub_zero] at h
  rw [rpow_sub_one ha.ne', ← mul_div_assoc, eq_div_iff ha.ne']
  convert sub_eq_zero.mp h using 1 <;> ring

theorem mom3 {b a : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : 0 < a) :
    (∫ t in Ioi (0:ℝ), t^(-b) / (a+t)^3) = C b * b * (b+1) / 2 * a^(-b-2) := by
  have hcont : ContinuousWithinAt (fun x : ℝ => x^(1-b) / (a+x)^2) (Ici 0) 0 :=
    ((continuous_rpow_const (by linarith : 0 ≤ 1 - b)).continuousAt.div
      (((continuousAt_const (y := a)).add (continuousAt_id' (0:ℝ))).pow 2) (by simp [ha.ne'])).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun x : ℝ => x^(1-b) / (a+x)^2)
        (2*a * (t^(-b) / (a+t)^3) - (b+1) * (t^(-b) / (a+t)^2)) t := by
    have ht0 : 0 < t := ht
    have h := (Real.hasDerivAt_rpow_const (x := t) (p := 1-b) (Or.inl ht0.ne')).div
      (((hasDerivAt_id' t).const_add a).pow 2) (by positivity)
    convert h using 1
    norm_num
    rw [show 1 - b = -b + 1 by ring, rpow_add_one ht0.ne']
    field_simp
    ring
  have hi := Integrable.const_mul (mom3_int hb hb1 ha) (2*a)
  have hj := Integrable.const_mul (mom2_int hb hb1 ha) (b+1)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd (hi.sub hj) (tlimit ha hb (k := 2) (by decide))
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul, mom2 hb hb1 ha,
      Real.zero_rpow (by linarith : 1-b ≠ 0), zero_div, sub_zero] at h
  rw [show -b - 2 = -b - 1 - 1 by ring, rpow_sub_one ha.ne', ← mul_div_assoc, eq_div_iff ha.ne']
  linarith

end Polygon.Riesz
