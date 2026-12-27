import Polygon.GRadial
import Polygon.GProject

noncomputable section
open Real Filter
open scoped Topology
namespace Polygon.Riesz

theorem W_zero {b : ℝ} {n j : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hz : radial b n (mid n j) r = 0) : W b n (-log r) = 0 := by
  have hu := neg_pos.mpr (log_neg hr hr1)
  rw [mid, radial_period b hn] at hz
  rw [W_radial b hu, neg_neg, exp_log hr, hz, mul_zero]

/-- A zero with negative derivative in the logarithmic variable cannot be a
    multiple zero of the radial component on any of the equivalent rays. -/
theorem radial_simple {b : ℝ} {n j : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hz : radial b n (mid n j) r = 0) (hw : deriv (W b n) (-log r) < 0) :
    ¬ HasDerivAt (radial b n (mid n j)) 0 r := by
  intro hd
  let u := -log r
  have hu : 0 < u := neg_pos.mpr (log_neg hr hr1)
  have hr' : exp (-u) = r := by simp [u,exp_log hr]
  let k := fun x : ℝ => -((2:ℝ)^b * exp (-2*b*x) * (2*b) * exp (-x))
  have hk : DifferentiableAt ℝ k u := by unfold k; fun_prop
  let f := radial b n (mid n j) ∘ (fun x : ℝ => exp (-x))
  have hf : HasDerivAt f 0 u := by
    have h : HasDerivAt (radial b n (mid n j)) 0 (exp (-u)) := hr' ▸ hd
    simpa only [f, zero_mul] using h.comp u (hasDerivAt_id' u).neg.exp
  have hz' : f u = 0 := by simp only [f, Function.comp_apply, hr', hz]
  have heq : W b n =ᶠ[𝓝 u] (fun x => k x * f x) := by
    filter_upwards [lt_mem_nhds hu] with x hx
    dsimp only [f, k, Function.comp_apply]
    rw [mid, radial_period b hn, W_radial b hx]
  have hw0 : HasDerivAt (W b n) 0 u := by
    have h := hk.hasDerivAt.mul hf
    rw [hz', mul_zero, mul_zero, add_zero] at h
    exact h.congr_of_eventuallyEq heq
  exact hw.ne hw0.deriv

end Polygon.Riesz
