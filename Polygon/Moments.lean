import Polygon.Base
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Rational moments needed for the Abel transform. -/

noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace Polygon

private lemma scaled_mom1 {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ => 1 / (a + t^2)) = (fun t : ℝ => (1 + (t / √a)^2)⁻¹ / a) := by
  funext t
  rw [div_pow, Real.sq_sqrt ha.le]
  have h : 0 < 1 + t ^ 2 / a := by positivity
  field_simp

theorem mom1_int {a : ℝ} (ha : 0 < a) : Integrable (fun t : ℝ => 1 / (a + t^2)) := by
  rw [scaled_mom1 ha]
  exact (integrable_inv_one_add_sq.comp_div (Real.sqrt_pos.2 ha).ne').div_const a

theorem mom1 {a : ℝ} (ha : 0 < a) : (∫ t : ℝ, 1 / (a + t^2)) = π / √a := by
  rw [scaled_mom1 ha, integral_div, Measure.integral_comp_div (fun x : ℝ => (1 + x^2)⁻¹),
      integral_univ_inv_one_add_sq, abs_of_nonneg (Real.sqrt_nonneg a), smul_eq_mul]
  have hs := Real.sqrt_pos.2 ha
  field_simp
  nlinarith [congrArg (fun y => π * y) (Real.sq_sqrt ha.le)]

private lemma next_moment_int {a : ℝ} (ha : 0 < a) {k : ℕ}
    (hi : Integrable (fun t : ℝ => 1 / (a + t^2)^k)) :
    Integrable (fun t : ℝ => 1 / (a + t^2)^(k+1)) := by
  apply (hi.div_const a).mono'
  · apply Continuous.aestronglyMeasurable
    exact continuous_const.div (by fun_prop) (fun x => by positivity)
  · refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (a + t^2)^(k+1)), div_div,
      pow_succ (a + t^2) k]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))

theorem mom2_int {a : ℝ} (ha : 0 < a) : Integrable (fun t : ℝ => 1 / (a + t^2)^2) := by
  apply next_moment_int ha (k := 1)
  simpa only [pow_one] using mom1_int ha

theorem mom3_int {a : ℝ} (ha : 0 < a) : Integrable (fun t : ℝ => 1 / (a + t^2)^3) :=
  next_moment_int ha (k := 2) (mom2_int ha)

private lemma tlimit {a : ℝ} (ha : 0 < a) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0)) :
    Tendsto (fun t : ℝ => t / (a + t^2)) l (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => 1 + a * (t⁻¹)^2) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((hl.pow 2).const_mul a)
  have hr := hl.div h one_ne_zero
  rw [zero_div] at hr
  refine hr.congr' (Eventually.of_forall fun t => ?_)
  change t⁻¹ / (1 + a * (t⁻¹)^2) = t / (a + t^2)
  by_cases ht : t = 0
  · simp [ht]
  field_simp
  ring

private lemma tlimit2 {a : ℝ} (ha : 0 < a) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0)) :
    Tendsto (fun t : ℝ => t / (a + t^2)^2) l (𝓝 0) := by
  have hr := ((tlimit ha hl).pow 2).mul hl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hr
  refine hr.congr' (Eventually.of_forall fun t => ?_)
  change (t / (a + t^2))^2 * t⁻¹ = t / (a + t^2)^2
  by_cases ht : t = 0
  · simp [ht]
  field_simp
  ring

theorem mom2 {a : ℝ} (ha : 0 < a) : (∫ t : ℝ, 1 / (a + t^2)^2) = π / (2 * a * √a) := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x / (a + x^2))
      (2 * a * (1 / (a + t^2)^2) - 1 / (a + t^2)) t := by
    have h := (hasDerivAt_id' t).div ((hasDerivAt_pow 2 t).const_add a) (by positivity)
    convert h using 1
    norm_num
    field_simp
    ring
  have hi := (mom2_int ha).const_mul (2 * a)
  have h := integral_of_hasDerivAt_of_tendsto hd (hi.sub (mom1_int ha))
      (tlimit ha tendsto_inv_atBot_zero) (tlimit ha tendsto_inv_atTop_zero)
  rw [integral_sub hi (mom1_int ha), integral_const_mul, mom1 ha, sub_zero] at h
  apply (eq_div_iff (by positivity : 2 * a * √a ≠ 0)).2
  have hh := (eq_div_iff (by positivity : √a ≠ 0)).mp (sub_eq_zero.mp h)
  convert hh using 1
  ring

theorem mom3 {a : ℝ} (ha : 0 < a) : (∫ t : ℝ, 1 / (a + t^2)^3) = 3 * π / (8 * a^2 * √a) := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x / (a + x^2)^2)
      (4 * a * (1 / (a + t^2)^3) - 3 * (1 / (a + t^2)^2)) t := by
    have h := (hasDerivAt_id' t).div (((hasDerivAt_pow 2 t).const_add a).pow 2) (by positivity)
    convert h using 1
    norm_num
    field_simp
    ring
  have hi := (mom3_int ha).const_mul (4 * a)
  have hj := (mom2_int ha).const_mul 3
  have h := integral_of_hasDerivAt_of_tendsto hd (hi.sub hj)
      (tlimit2 ha tendsto_inv_atBot_zero) (tlimit2 ha tendsto_inv_atTop_zero)
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul, mom2 ha, sub_zero, ← mul_div_assoc] at h
  apply (eq_div_iff (by positivity : 8 * a^2 * √a ≠ 0)).2
  have hh := (eq_div_iff (by positivity : 2 * a * √a ≠ 0)).mp (sub_eq_zero.mp h)
  convert hh using 1
  ring

end Polygon
