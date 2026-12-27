import Polygon.General

noncomputable section
open Real Filter Topology
namespace Polygon.Riesz

/-- A uniform lower bound against the angular sine rules out a flat zero.
The bound persists after passage to difference quotients on either side. -/
theorem angular_simple {b : ℝ} {n : ℕ} (hn : 3 ≤ n) {θ r : ℝ}
    (hs : sin (n*θ) = 0) (ha : angular b n θ r = 0)
    (hf : ∃ k : ℝ, 0 < k ∧ ∀ t : ℝ, k * sin (n*t)^2 ≤ sin (n*t) * angular b n t r) :
    ¬ HasDerivAt (fun t => angular b n t r) 0 θ := by
  intro hd
  obtain ⟨k, hk, h⟩ := hf
  have ds : HasDerivAt (fun t : ℝ => sin (n*t)) (cos (n*θ) * n) θ := by
    simpa only [mul_one] using ((hasDerivAt_id' θ).const_mul (n:ℝ)).sin
  have ls := hasDerivAt_iff_tendsto_slope.mp ds
  have la := hasDerivAt_iff_tendsto_slope.mp hd
  have hbound : k * (cos (n*θ) * n)^2 ≤ (cos (n*θ) * n) * 0 := by
    apply le_of_tendsto_of_tendsto ((ls.pow 2).const_mul k) (ls.mul la)
    apply Filter.Eventually.of_forall
    intro t
    simp only [slope_def_field, ha, hs, sub_zero]
    rw [div_pow, ← mul_div_assoc, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (h t) (sq_nonneg _)
  have hc : cos (n*θ)^2 = 1 := by simpa [hs] using Real.sin_sq_add_cos_sq (n*θ)
  rw [mul_pow, hc, one_mul, mul_zero] at hbound
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (not_le.mpr (by positivity : 0 < k * (n:ℝ)^2)) hbound

end Polygon.Riesz
