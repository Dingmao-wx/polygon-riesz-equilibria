import Polygon.Operator
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The angular profile as a function of w = cos(nθ), including both endpoints. -/
noncomputable section
open Real Finset MeasureTheory Filter Topology
namespace Polygon.Riesz

def level (n : ℕ) (x : ℝ) := cosh (n * arsinh (√(x^2-1)))
def profile (n : ℕ) (x w : ℝ) := g n 0 x * (level n x - 1) / (level n x - w)

lemma level_cosh (n : ℕ) {u : ℝ} (hu : 0 < u) :
    level n (cosh u) = cosh (n*u) := by
  rw [level, ← Real.sinh_sq,Real.sqrt_sq (sinh_pos_iff.mpr hu).le,arsinh_sinh]

lemma level_ge {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 1 < x) : x ≤ level n x := by
  obtain ⟨u,hu,rfl⟩ := pos_cosh_rep hx
  rw [level_cosh n hu]
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact cosh_strictMonoOn.monotoneOn hu.le (by exact mul_nonneg (by positivity) hu.le)
    (le_mul_of_one_le_left hu.le h)

lemma profile_eq {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 1 < x) (θ : ℝ) :
    profile n x (cos (n*θ)) = g n θ x := by
  obtain ⟨u,hu,rfl⟩ := pos_cosh_rep hx
  have hc : 1 < cosh (n*u) := Real.one_lt_cosh.mpr (by positivity : 0 < (n:ℝ)*u).ne'
  rw [profile,level_cosh n hu,g_formula hn _ _ hu,g_formula hn _ _ hu,mul_zero,cos_zero]
  have hh := sub_pos.mpr hc
  have ht := sub_pos.mpr ((cos_le_one (n*θ)).trans_lt hc)
  have hs := sinh_pos_iff.mpr hu
  field_simp
  ring

lemma g0_pos {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 1 < x) : 0 < g n 0 x := by
  apply sum_pos _ ⟨0,mem_range.mpr (by omega)⟩
  intro j _
  exact one_div_pos.mpr (sub_pos.mpr ((cos_le_one _).trans_lt hx))

lemma g0_integrable {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (n : ℕ) {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t : ℝ => t^(-b)*g n 0 (x+t)) (Set.Ioi 0) := by
  simp only [g,Finset.mul_sum,mul_one_div,show ∀ t z : ℝ, x+t-z = x-z+t by intros; ring]
  apply integrable_finset_sum (range n)
  intro j _
  exact mom1_int hb hb1 (sub_pos.mpr ((cos_le_one _).trans_lt hx))

theorem profile_diff {n : ℕ} (hn : 3 ≤ n) {x w : ℝ} (hx : 1 < x) (hw : w < level n x) :
    HasDerivAt (profile n x) (g n 0 x * (level n x - 1) / (level n x - w)^2) w ∧
    0 < g n 0 x * (level n x - 1) / (level n x - w)^2 := by
  have hd := sub_pos.mpr hw
  have h := sub_pos.mpr (hx.trans_le (level_ge hn hx))
  refine ⟨?_,div_pos (mul_pos (g0_pos hn hx) h) (by positivity)⟩
  convert (hasDerivAt_const w (g n 0 x * (level n x - 1))).div
    ((hasDerivAt_id' w).const_sub (level n x)) hd.ne' using 1
  ring

lemma profile_meas (n : ℕ) (x : ℝ) : Measurable (fun t => level n (x+t)) := by
  have h : Continuous (fun t : ℝ => arsinh (√((x+t)^2-1))) :=
    (show Continuous (fun t : ℝ => √((x+t)^2-1)) by fun_prop).arsinh
  exact (Real.continuous_cosh.comp (continuous_const.mul h)).measurable

private theorem integrated_aux {G A : ℝ → ℝ} {x w : ℝ} (hx : 1 < x) (hw : w ≤ 1)
    (hi : IntegrableOn G (Set.Ioi 0)) (hA : Measurable A)
    (hp : ∀ t, 0 < t → 0 < G t ∧ x ≤ A t) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt
      (fun v => ∫ t in Set.Ioi (0:ℝ), G t * (A t - 1) / (A t - v)) a w := by
  let δ := (x-1)/2
  have hδ : 0 < δ := by unfold δ; linarith
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  let f (v t : ℝ) := G t * (A t - 1) / (A t - v)
  let df (v t : ℝ) := G t * (A t - 1) / (A t - v)^2
  change Integrable G μ at hi
  have hG : AEMeasurable G μ := hi.aestronglyMeasurable.aemeasurable
  have hm (v : ℝ) : AEStronglyMeasurable (f v) μ := by
    unfold f
    apply AEMeasurable.aestronglyMeasurable
    fun_prop
  have hm' (v : ℝ) : AEStronglyMeasurable (df v) μ := by
    unfold df
    apply AEMeasurable.aestronglyMeasurable
    fun_prop
  have ha : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem (μ := volume) measurableSet_Ioi
  have hfi : Integrable (f w) μ := by
    apply hi.mono' (hm w)
    filter_upwards [ha] with t ht
    obtain ⟨hg,hl⟩ := hp t ht
    have he : 0 < A t-1 := by linarith
    have hd : 0 < A t-w := by linarith
    unfold f
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (by linarith) hg.le
  have hbd : ∀ᵐ t ∂μ, ∀ v ∈ Metric.ball w δ, ‖df v t‖ ≤ 2/δ * G t := by
    filter_upwards [ha] with t ht
    intro v hv
    obtain ⟨hg,hl⟩ := hp t ht
    have hv' := (abs_lt.mp (show |v-w| < δ by simpa [Real.dist_eq] using hv)).2
    have hd : δ ≤ A t-v := by unfold δ at *; linarith
    have he : A t-1 ≤ 2*(A t-v) := by unfold δ at *; linarith
    have hpos : 0 < A t-v := hδ.trans_le hd
    have h1 : 0 < A t-1 := by linarith
    unfold df
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_le_iff₀ (by positivity : 0 < (A t-v)^2)]
    calc
      _ ≤ G t * (2*(A t-v)) := mul_le_mul_of_nonneg_left he hg.le
      _ = 2/(A t-v)*G t*(A t-v)^2 := by field_simp; ring
      _ ≤ _ := by gcongr
  have hdif : ∀ᵐ t ∂μ, ∀ v ∈ Metric.ball w δ, HasDerivAt (fun y => f y t) (df v t) v := by
    filter_upwards [ha] with t ht
    intro v hv
    have hv' := (abs_lt.mp (show |v-w| < δ by simpa [Real.dist_eq] using hv)).2
    have hd : A t-v ≠ 0 := by have h := (hp t ht).2; unfold δ at *; linarith
    convert (hasDerivAt_const v (G t * (A t-1))).div
      ((hasDerivAt_id' v).const_sub (A t)) hd using 1
    unfold df
    ring
  obtain ⟨hdi,hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := df)
    (bound := fun t => 2/δ * G t) (μ := μ) (x₀ := w) hδ
    (Eventually.of_forall hm) hfi (hm' w) hbd (hi.const_mul (2/δ)) hdif
  have hpos (t : ℝ) (ht : 0 < t) : 0 < df w t := by
    obtain ⟨hg,hl⟩ := hp t ht
    have he : 0 < A t-1 := by linarith
    have hd : 0 < A t-w := by linarith
    unfold df
    positivity
  refine ⟨∫ t, df w t ∂μ,?_,?_⟩
  · exact (setIntegral_pos_iff_support_of_nonneg_ae
      (show 0 ≤ᵐ[μ] df w from ha.mono fun t ht => (hpos t ht).le) hdi).mpr
      (lt_of_lt_of_le (show 0 < volume (Set.Ioi (0:ℝ)) by simp)
        (measure_mono (fun t ht => ⟨(hpos t ht).ne',ht⟩)))
  · exact hder

theorem integrated_profile {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {n : ℕ} (hn : 3 ≤ n)
    {x w : ℝ} (hx : 1 < x) (hw : w ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt
      (fun v => ∫ t in Set.Ioi (0:ℝ), t^(-b)*profile n (x+t) v) a w := by
  let G (t : ℝ) := t^(-b)*g n 0 (x+t)
  let A (t : ℝ) := level n (x+t)
  have hp (t : ℝ) (ht : 0 < t) : 0 < G t ∧ x ≤ A t :=
    ⟨mul_pos (Real.rpow_pos_of_pos ht _) (g0_pos hn (by linarith : 1 < x+t)),
      (le_add_of_nonneg_right ht.le).trans (level_ge hn (by linarith : 1 < x+t))⟩
  have heq (v t : ℝ) : t^(-b)*profile n (x+t) v = G t * (A t-1)/(A t-v) := by
    unfold A G profile
    ring
  simp_rw [heq]
  exact integrated_aux hx hw (g0_integrable hb hb1 n hx) (profile_meas n x) hp

def angularProfile (b : ℝ) (n : ℕ) (x w : ℝ) :=
  abel b (fun y => profile n y w) x

theorem angularProfile_positive {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    {x w : ℝ} (hx : 1 < x) (hw : w ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt (angularProfile b n x) a w := by
  rcases hb1.eq_or_lt with rfl|h
  · obtain ⟨hd,hp⟩ := profile_diff hn hx (hw.trans_lt (hx.trans_le (level_ge hn hx)))
    exact ⟨_,hp,by unfold angularProfile abel; simp only [if_true]; exact hd⟩
  obtain ⟨a,ha,hd⟩ := integrated_profile hb h hn hx hw
  refine ⟨a / C b,div_pos ha (C_pos hb h),?_⟩
  unfold angularProfile abel
  simp only [if_neg h.ne]
  exact hd.div_const _

theorem profile_F {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    {x : ℝ} (hx : 1 < x) (θ : ℝ) :
    F b n θ x = angularProfile b n x (cos (n*θ)) := by
  rw [F_abel hb hb1 n θ hx,angularProfile,abel,abel]
  split
  · exact (profile_eq hn hx θ).symm
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [profile_eq hn (hx.trans (lt_add_of_pos_right x ht))]

end Polygon.Riesz
