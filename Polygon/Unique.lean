import Polygon.Radial
import Polygon.Trig
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Real Finset Set Filter
open scoped Topology
namespace Polygon

private theorem radial_close {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ 0 < radial n (π/n) r := by
  have hzero : radial n (π/n) 0 = 0 := by
    simpa [radial, D] using sum_cos hn (π/n)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := (radial_deriv_zero (sum_cos_sq hn (π/n))).tendsto_slope_zero_right
  have hp := ht.eventually (lt_mem_nhds (show (0:ℝ) < n / 2 by positivity))
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ε := eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)
  have hl : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hre,h⟩ := (hl.and (he.and hp)).exists
  refine ⟨r,hr,hre,?_⟩
  simp only [zero_add, hzero, sub_zero, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (inv_pos.2 hr).le

private theorem radial_end {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : a = cos (π/n))
    (ha0 : 0 < a) (ha1 : a < 1) : radial n (π/n) a < 0 := by
  have hle (j : ℕ) (hj : j ∈ range n) : c n (π/n) j ≤ a :=
    (mid_cos_le hn (mem_range.mp hj)).trans_eq ha.symm
  have hp (j : ℕ) (hj : j ∈ range n) : 0 < D n (π/n) a j * √(D n (π/n) a j) := by
    have hd : 0 < D n (π/n) a j := by
      unfold D
      nlinarith [hle j hj]
    exact mul_pos hd (Real.sqrt_pos.2 hd)
  have hex : ∃ j ∈ range n, c n (π/n) j < a := by
    by_contra! h
    have hle' := sum_le_sum h
    rw [sum_cos hn, sum_const, card_range, nsmul_eq_mul] at hle'
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact not_le_of_gt (mul_pos hn0 ha0) hle'
  unfold radial
  apply sum_neg'
  · intro j hj
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle j hj)) (hp j hj).le
  · obtain ⟨j,hj,h⟩ := hex
    exact ⟨j,hj,div_neg_of_neg_of_pos (sub_neg.mpr h) (hp j hj)⟩

private theorem no_two_roots {n : ℕ} (hn : 3 ≤ n)
    (hd : DifferentiableOn ℝ (W n) (Ioi 0))
    (hs : ∀ a b : ℝ, 0 < a → a < b → 0 ≤ deriv (W n) a → 0 < deriv (W n) b)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hxz : W n x = 0) (hyz : W n y = 0) :
    False := by
  have hy := hx.trans hxy
  obtain ⟨r,hr,hr',hrf⟩ := radial_close hn (exp (-y)) (exp_pos _)
  let z := -log r
  have hyz' : y < z := by
    have h := Real.log_lt_log hr hr'
    rw [log_exp] at h
    unfold z
    linarith
  have hz : W n z < 0 := by
    rw [W_radial (hy.trans hyz'), show exp (-z) = r by rw [show -z = log r by simp [z], exp_log hr]]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hrf
  have hmean {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      ∃ c ∈ Ioo a b, deriv (W n) c = (W n b - W n a) / (b - a) :=
    exists_deriv_eq_slope (W n) hab
      (hd.continuousOn.mono (fun _ h => ha.trans_le h.1))
      (hd.mono (fun _ h => ha.trans h.1))
  obtain ⟨p, ⟨hxp,hpy⟩, hp⟩ := hmean hx hxy
  obtain ⟨q, ⟨hyq,_⟩, hq⟩ := hmean hy hyz'
  rw [hxz,hyz,sub_zero,zero_div] at hp
  rw [hyz,sub_zero] at hq
  have hpq := hs p q (hx.trans hxp) (hpy.trans hyq) hp.ge
  exact not_le_of_gt (div_neg_of_neg_of_pos hz (sub_pos.mpr hyz')) (hq ▸ hpq.le)

theorem radial_unique {n : ℕ} (hn : 3 ≤ n)
    (hd : DifferentiableOn ℝ (W n) (Set.Ioi 0))
    (hs : ∀ a b : ℝ, 0 < a → a < b → 0 ≤ deriv (W n) a → 0 < deriv (W n) b) :
    ∃ r : ℝ, 0 < r ∧ r < cos (π/n) ∧ radial n (π/n) r = 0 ∧
      ∀ s : ℝ, 0 < s → s < 1 → radial n (π/n) s = 0 → s = r := by
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hθ : 0 < π / n := by positivity
  have hθ' : π / n < π / 2 := div_lt_div_of_pos_left pi_pos (by norm_num) hn'
  have ha : 0 < cos (π/n) := cos_pos_of_mem_Ioo ⟨by linarith, hθ'⟩
  have ha' : cos (π/n) < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) hθ'.le hθ
  obtain ⟨δ,hδ,hδ',hδf⟩ := radial_close hn _ ha
  have hc : ContinuousOn (radial n (π/n)) (Icc δ (cos (π/n))) :=
    (radial_cont n (π/n)).mono (fun _ h => ⟨lt_of_lt_of_le (by linarith) h.1, h.2.trans_lt ha'⟩)
  obtain ⟨r,⟨hr,hr'⟩,hz⟩ :=
    intermediate_value_Ioo' hδ'.le hc (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨radial_end hn rfl ha ha',hδf⟩)
  have hr0 := hδ.trans hr
  refine ⟨r,hr0,hr',hz,?_⟩
  intro s hs0 hs1 hsZ
  have hW {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (hz' : radial n (π/n) t = 0) :
      0 < -log t ∧ W n (-log t) = 0 := by
    have ht' := neg_pos.mpr (log_neg ht ht1)
    exact ⟨ht', by rw [W_radial ht', neg_neg, exp_log ht,hz', mul_zero]⟩
  obtain ⟨hrp,hrz⟩ := hW hr0 (hr'.trans ha') hz
  obtain ⟨hsp,hsz⟩ := hW hs0 hs1 hsZ
  rcases lt_trichotomy (-log s) (-log r) with h | h | h
  · exact False.elim (no_two_roots hn hd hs hsp h hsz hrz)
  · exact Real.log_injOn_pos (show s ∈ Set.Ioi (0:ℝ) from hs0)
      (show r ∈ Set.Ioi (0:ℝ) from hr0) (neg_injective h)
  · exact False.elim (no_two_roots hn hd hs hrp h hrz hsz)

end Polygon
