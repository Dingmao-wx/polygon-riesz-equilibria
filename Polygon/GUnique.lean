import Polygon.General
import Polygon.GRadial
import Polygon.Trig
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Real Finset Set Filter
open scoped Topology
namespace Polygon.Riesz

private theorem radial_close {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ 0 < radial b n (π/n) r := by
  have hzero : radial b n (π/n) 0 = 0 := by
    simpa [radial, D] using sum_cos hn (π/n)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := (radial_deriv_zero b (sum_cos_sq hn (π/n))).tendsto_slope_zero_right
  have hp := ht.eventually (lt_mem_nhds (show (0:ℝ) < b*n by positivity))
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ε := eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)
  have hl : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hre,h⟩ := (hl.and (he.and hp)).exists
  refine ⟨r,hr,hre,?_⟩
  simp only [zero_add, hzero, sub_zero, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (inv_pos.2 hr).le

private theorem radial_end (b : ℝ) {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : a = cos (π/n))
    (ha0 : 0 < a) (ha1 : a < 1) : radial b n (π/n) a < 0 := by
  have hle (j : ℕ) (hj : j ∈ range n) : c n (π/n) j ≤ a :=
    (mid_cos_le hn (mem_range.mp hj)).trans_eq ha.symm
  have hp (j : ℕ) (hj : j ∈ range n) : 0 < D n (π/n) a j ^ (-b-1) := by
    have hd : 0 < D n (π/n) a j := by
      unfold D
      nlinarith [hle j hj]
    exact Real.rpow_pos_of_pos hd _
  have hex : ∃ j ∈ range n, c n (π/n) j < a := by
    by_contra! h
    have hle' := sum_le_sum h
    rw [sum_cos hn, sum_const, card_range, nsmul_eq_mul] at hle'
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact not_le_of_gt (mul_pos hn0 ha0) hle'
  unfold radial
  apply sum_neg'
  · intro j hj
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle j hj)) (hp j hj).le
  · obtain ⟨j,hj,h⟩ := hex
    exact ⟨j,hj,mul_neg_of_neg_of_pos (sub_neg.mpr h) (hp j hj)⟩

/-- At every positive zero the transformed derivative is strictly negative.
The secant from that zero to a later negative value has negative slope,
ruling out any nonnegative derivative at the zero by the sign-transfer lemma. -/
theorem W_root_neg {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n)
    (hd : DifferentiableOn ℝ (W b n) (Ioi 0))
    (hs : ∀ x y : ℝ, 0 < x → x < y → 0 ≤ deriv (W b n) x → 0 < deriv (W b n) y)
    {u : ℝ} (hu : 0 < u) (hz : W b n u = 0) : deriv (W b n) u < 0 := by
  obtain ⟨r,hr,hr',hrf⟩ := radial_close hb hn (exp (-u)) (exp_pos _)
  let z := -log r
  have huz : u < z := by
    have h := Real.log_lt_log hr hr'
    rw [log_exp] at h
    unfold z
    linarith
  have hneg : W b n z < 0 := by
    rw [W_radial b (hu.trans huz), show exp (-z) = r by rw [show -z = log r by simp [z], exp_log hr]]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hrf
  obtain ⟨p,⟨hup,_⟩,hp⟩ := exists_deriv_eq_slope (W b n) huz
    (hd.continuousOn.mono (fun _ h => hu.trans_le h.1))
    (hd.mono (fun _ h => hu.trans h.1))
  rw [hz, sub_zero] at hp
  by_contra! h
  have hp' := hs u p hu hup h
  rw [hp] at hp'
  exact not_le_of_gt (div_neg_of_neg_of_pos hneg (sub_pos.mpr huz)) hp'.le

private theorem no_two_roots {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n)
    (hd : DifferentiableOn ℝ (W b n) (Ioi 0))
    (hs : ∀ a d : ℝ, 0 < a → a < d → 0 ≤ deriv (W b n) a → 0 < deriv (W b n) d)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hxz : W b n x = 0) (hyz : W b n y = 0) :
    False := by
  obtain ⟨p,⟨hxp,hpy⟩,hp⟩ := exists_deriv_eq_slope (W b n) hxy
    (hd.continuousOn.mono (fun _ h => hx.trans_le h.1))
    (hd.mono (fun _ h => hx.trans h.1))
  rw [hxz,hyz,sub_zero,zero_div] at hp
  exact not_le_of_gt (W_root_neg hb hn hd hs (hx.trans hxy) hyz)
    (hs p y (hx.trans hxp) hpy hp.ge).le

theorem radial_unique {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n)
    (hd : DifferentiableOn ℝ (W b n) (Set.Ioi 0))
    (hs : ∀ x y : ℝ, 0 < x → x < y → 0 ≤ deriv (W b n) x → 0 < deriv (W b n) y) :
    ∃ r : ℝ, 0 < r ∧ r < cos (π/n) ∧ radial b n (π/n) r = 0 ∧
      ∀ s : ℝ, 0 < s → s < 1 → radial b n (π/n) s = 0 → s = r := by
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hθ : 0 < π / n := by positivity
  have hθ' : π / n < π / 2 := div_lt_div_of_pos_left pi_pos (by norm_num) hn'
  have ha : 0 < cos (π/n) := cos_pos_of_mem_Ioo ⟨by linarith, hθ'⟩
  have ha' : cos (π/n) < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) hθ'.le hθ
  obtain ⟨δ,hδ,hδ',hδf⟩ := radial_close hb hn _ ha
  have hc : ContinuousOn (radial b n (π/n)) (Icc δ (cos (π/n))) :=
    (radial_cont b n (π/n)).mono (fun _ h => ⟨lt_of_lt_of_le (by linarith) h.1, h.2.trans_lt ha'⟩)
  obtain ⟨r,⟨hr,hr'⟩,hz⟩ :=
    intermediate_value_Ioo' hδ'.le hc (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨radial_end b hn rfl ha ha',hδf⟩)
  have hr0 := hδ.trans hr
  refine ⟨r,hr0,hr',hz,?_⟩
  intro s hs0 hs1 hsZ
  have hW {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (hz' : radial b n (π/n) t = 0) :
      0 < -log t ∧ W b n (-log t) = 0 := by
    have ht' := neg_pos.mpr (log_neg ht ht1)
    exact ⟨ht', by rw [W_radial b ht', neg_neg, exp_log ht,hz', mul_zero]⟩
  obtain ⟨hrp,hrz⟩ := hW hr0 (hr'.trans ha') hz
  obtain ⟨hsp,hsz⟩ := hW hs0 hs1 hsZ
  rcases lt_trichotomy (-log s) (-log r) with h | h | h
  · exact False.elim (no_two_roots hb hn hd hs hsp h hsz hrz)
  · exact Real.log_injOn_pos (show s ∈ Set.Ioi (0:ℝ) from hs0)
      (show r ∈ Set.Ioi (0:ℝ) from hr0) (neg_injective h)
  · exact False.elim (no_two_roots hb hn hd hs hrp h hrz hsz)

end Polygon.Riesz
