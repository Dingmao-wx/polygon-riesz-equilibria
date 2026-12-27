import Polygon.Hessian
import Mathlib.Analysis.Calculus.Taylor

/-! Barycentric coordinates, the Taylor estimate and both endpoint signs. -/
noncomputable section
open Real Filter Topology Finset Set
namespace Polygon.Riesz

theorem barycenter {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n) {p : Point}
    (hp : Critical b n p) :
    let w := fun j => distSq p (vertex n j)^(-b-1)
    (∀ j < n, 0 < w j) ∧ 0 < (∑ j ∈ range n, w j) ∧
    p = (∑ j ∈ range n, w j)⁻¹ • ∑ j ∈ range n, w j • vertex n j := by
  let w := fun j => distSq p (vertex n j)^(-b-1)
  have hw (j : ℕ) (hj : j < n) : 0 < w j :=
    Real.rpow_pos_of_pos (normal_distSq_pos (hp.1 j hj)) _
  have hs : 0 < ∑ j ∈ range n, w j :=
    sum_pos (fun j hj => hw j (mem_range.mp hj)) ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨hw,hs,?_⟩
  have he := ((critical_iff hb).mp hp).2
  change ∑ j ∈ range n, w j • (p - vertex n j) = 0 at he
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, sub_eq_zero] at he
  change p = (∑ j ∈ range n, w j)⁻¹ • ∑ j ∈ range n, w j • vertex n j
  rw [← he, inv_smul_smul₀ hs.ne']

theorem normal_stationary (b : ℝ) (n : ℕ) {p : Point} (hz : p.2.2 = 0)
    (hp : ∀ j < n, p ≠ vertex n j) :
    fderiv ℝ (potential b n) p vertical = 0 := by
  rw [(potential_grad b n hp).fderiv, ContinuousLinearMap.smul_apply, dual_apply]
  simp [vertical,field,Prod.snd_sum,hz,vertex,ray]

theorem center_jet (b : ℝ) {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    pot b n θ 0 = n ∧ deriv (pot b n θ) 0 = 0 ∧
    deriv (deriv (pot b n θ)) 0 = 2*n*b^2 := by
  refine ⟨by simp [pot,D],?_,?_⟩
  · rw [(pot_radial b n θ (r := 0) ⟨by norm_num,by norm_num⟩).deriv]
    simp [radial,D,sum_cos hn]
  · rw [radial_second b n θ (by norm_num) (by norm_num),
      (radial_deriv_zero b (sum_cos_sq hn θ)).deriv]
    ring

/-- A uniform-in-radius cubic remainder on the half-radius interval, for each direction. -/
theorem center_expansion (b : ℝ) {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Set.Icc (0:ℝ) (1/2),
      |pot b n θ r - (n + n*b^2*r^2)| ≤ K*r^3 := by
  let I := Set.Icc (0:ℝ) (1/2)
  have hi : (0:ℝ) < 1/2 := by norm_num
  have hi0 : (0:ℝ) ∈ I := ⟨le_rfl,hi.le⟩
  have hD : ∀ r ∈ I, r ∈ Set.Ioo (-1:ℝ) 1 := by
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hc : ContDiffOn ℝ ((2:ℕ)+1) (pot b n θ) I := by
    intro r hr
    apply ContDiffAt.contDiffWithinAt
    unfold pot
    apply ContDiffAt.sum
    intro j _
    have hd : ContDiffAt ℝ ((2:ℕ)+1) (fun t => D n θ t j) r := by
      have h : ContDiffAt ℝ ((2:ℕ)+1) (fun x : ℝ => x) r := contDiffAt_id
      exact (contDiffAt_const.add (h.pow 2)).sub ((contDiffAt_const.mul h).mul contDiffAt_const)
    exact hd.rpow_const_of_ne (d_strict n θ (hD r hr) j).ne'
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hi
  have h1 (r : ℝ) (hr : r ∈ I) :
      iteratedDerivWithin 1 (pot b n θ) I r = 2*b * radial b n θ r := by
    rw [iteratedDerivWithin_one]
    exact (pot_radial b n θ (hD r hr)).hasDerivWithinAt.derivWithin (hu r hr)
  have h10 := h1 0 hi0
  have hzero : radial b n θ 0 = 0 := by simp [radial,D,sum_cos hn]
  rw [hzero,mul_zero] at h10
  have h2 : iteratedDerivWithin 2 (pot b n θ) I 0 = 2*b * (b*n) := by
    rw [iteratedDerivWithin_succ]
    have h := ((radial_deriv_zero b (sum_cos_sq hn θ)).const_mul (2*b)).hasDerivWithinAt (s := I)
    exact (h.congr h1 (h1 0 hi0)).derivWithin (hu 0 hi0)
  obtain ⟨K,hK⟩ := exists_taylor_mean_remainder_bound (n := 2) hi.le hc
  refine ⟨max K 0,le_max_right _ _,fun r hr => ?_⟩
  have h := hK r hr
  have ht : taylorWithinEval (pot b n θ) 2 I 0 r = n + n*b^2*r^2 := by
    rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,h10,h2,
      (center_jet b hn θ).1]
    norm_num
    ring
  rw [ht,sub_zero,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.1 3))

theorem near_center {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < deriv (pot b n θ) r := by
  have ht := (radial_deriv_zero b (sum_cos_sq hn θ)).tendsto_slope_zero_right
  have hp := ht.eventually (lt_mem_nhds (show (0:ℝ) < b*n by positivity))
  have hl : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hp, hl, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with r h hr hr1
  have hzero : radial b n θ 0 = 0 := by simp [radial,D,sum_cos hn]
  simp only [zero_add,hzero,sub_zero,smul_eq_mul] at h
  rw [(pot_radial b n θ ⟨by linarith,hr1⟩).deriv]
  exact mul_pos (by positivity) (pos_of_mul_pos_right h (inv_pos.mpr hr).le)

theorem midpoint_deriv {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n) :
    deriv (pot b n (π/n)) (apothem n) < 0 := by
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hθ : 0 < π / n := by positivity
  have hθ' : π / n < π / 2 := div_lt_div_of_pos_left pi_pos (by norm_num) hn'
  have ha : 0 < cos (π/n) := cos_pos_of_mem_Ioo ⟨by linarith,hθ'⟩
  have ha' : cos (π/n) < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) hθ'.le hθ
  unfold apothem
  rw [(pot_radial b n _ ⟨by linarith,ha'⟩).deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (radial_end b hn rfl ha ha')

end Polygon.Riesz
