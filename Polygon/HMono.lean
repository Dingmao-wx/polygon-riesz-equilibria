import Polygon.Base

noncomputable section
open Real Set
namespace Polygon

private theorem hm_sinh_lt {x : ℝ} (hx : 0 < x) : sinh x < x * cosh x := by
  have h : StrictMonoOn (fun y : ℝ => y * cosh y - sinh y) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop) ?_
    intro y hy
    rw [interior_Ici, mem_Ioi] at hy
    rw [(((hasDerivAt_id' y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)).deriv]
    simpa only [one_mul, add_sub_cancel_left] using
      mul_pos hy (sinh_pos_iff.mpr hy)
  simpa using h (left_mem_Ici) hx.le hx

private theorem hm_sinh_inc :
    StrictMonoOn (fun x : ℝ => sinh x / x) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (continuous_sinh.continuousOn.div continuous_id.continuousOn
      (fun x hx => (show 0 < x from hx).ne')) ?_
  intro x hx
  rw [isOpen_Ioi.interior_eq, mem_Ioi] at hx
  rw [((hasDerivAt_sinh x).div (hasDerivAt_id' x) hx.ne').deriv]
  exact div_pos (by nlinarith [hm_sinh_lt hx]) (sq_pos_of_pos hx)

private theorem hm_coth_inc :
    StrictMonoOn (fun x : ℝ => x * cosh x / sinh x) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    ((continuous_id.mul continuous_cosh).continuousOn.div continuous_sinh.continuousOn
      (fun x hx => (sinh_pos_iff.mpr hx).ne')) ?_
  intro x hx
  rw [isOpen_Ioi.interior_eq, mem_Ioi] at hx
  have hs := sinh_pos_iff.mpr hx
  rw [(((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).div (hasDerivAt_sinh x) hs.ne').deriv]
  apply div_pos _ (sq_pos_of_pos hs)
  have hk : x < sinh x * cosh x := (self_lt_sinh_iff.mpr hx).trans_le
    (le_mul_of_one_le_right hs.le (one_le_cosh _))
  nlinarith only [hk, congrArg (fun t : ℝ => x * t) (cosh_sq_sub_sinh_sq x)]

theorem coth_incr {n : ℝ} (hn : 2 < n) :
    StrictMonoOn (fun u : ℝ => u * (cosh (n*u/2) / sinh (n*u/2)) / n^2) (Ioi 0) := by
  intro u hu v hv huv
  have hn' : 0 < n := by linarith
  have hu' : 0 < n*u/2 := half_pos (mul_pos hn' hu)
  have hv' : 0 < n*v/2 := half_pos (mul_pos hn' hv)
  have hi := hm_coth_inc hu' hv' (by gcongr)
  change n*u/2 * cosh (n*u/2) / sinh (n*u/2) < n*v/2 * cosh (n*v/2) / sinh (n*v/2) at hi
  simp only [← mul_div_assoc]
  apply div_lt_div_of_pos_right _ (sq_pos_of_pos hn')
  apply lt_of_mul_lt_mul_left _ (half_pos hn').le
  convert hi using 1 <;> ring

private theorem hm_rewrite {n u : ℝ} (hn : 0 < n) (hu : 0 < u) :
    n^2 * tanh (n*u/2) / ((1 + cosh (n*u)) * sinh u) =
    (n^2*(n/2)) / ((n*u/2 * cosh (n*u/2) / sinh (n*u/2)) *
      ((1 + cosh (n*u)) * (sinh u / u))) := by
  have h₁ := (sinh_pos_iff.mpr (half_pos (mul_pos hn hu))).ne'
  have h₂ := (cosh_pos (n*u/2)).ne'
  have h₃ := (sinh_pos_iff.mpr hu).ne'
  have h₄ : 0 < 1 + cosh (n*u) := by linarith [cosh_pos (n*u)]
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  ring

theorem a_decr {n : ℝ} (hn : 2 < n) :
    StrictAntiOn (fun u : ℝ => n^2 * tanh (n*u/2) / ((1 + cosh (n*u)) * sinh u)) (Ioi 0) := by
  intro u hu v hv huv
  change 0 < u at hu
  change 0 < v at hv
  have hn' : 0 < n := by linarith
  have hu' := mul_pos hn' hu
  have hv' := mul_pos hn' hv
  have hnuv := mul_lt_mul_of_pos_left huv hn'
  have h₁ := hm_coth_inc (half_pos hu') (half_pos hv') (by gcongr)
  have h₂ := cosh_strictMonoOn hu'.le hv'.le hnuv
  have h₃ := hm_sinh_inc hu hv huv
  have h₄ := sinh_pos_iff.mpr (half_pos hu')
  have h₅ := sinh_pos_iff.mpr hu
  have h₆ := cosh_pos (n*u/2)
  have h₇ := cosh_pos (n*u)
  simp only [hm_rewrite hn' hu, hm_rewrite hn' hv]
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  have h₈ : 0 < (1 + cosh (n*v)) := by linarith [cosh_pos (n*v)]
  have h₉ : 0 < (n*v/2) * cosh (n*v/2) / sinh (n*v/2) :=
    div_pos (mul_pos (half_pos hv') (cosh_pos _)) (sinh_pos_iff.mpr (half_pos hv'))
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h₁.le
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (add_le_add_left h₂.le _)
      h₃ (by positivity) h₈) (by positivity) h₉

end Polygon
