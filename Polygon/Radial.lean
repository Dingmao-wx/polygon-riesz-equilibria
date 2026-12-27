import Polygon.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Real Finset
namespace Polygon

private theorem d_strict (n : ℕ) (θ : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (j : ℕ) : 0 < D n θ r j := by
  obtain ⟨ha, hb⟩ := hr
  unfold D c
  rcases le_total r 0 with h | h
  · nlinarith [sq_pos_of_pos (show 0 < r + 1 by linarith), neg_one_le_cos (θ - angle n j)]
  · nlinarith [sq_pos_of_pos (show 0 < 1 - r by linarith), cos_le_one (θ - angle n j)]

private theorem d_diff (n : ℕ) (θ r : ℝ) (j : ℕ) :
    HasDerivAt (fun t => D n θ t j) (2 * r - 2 * c n θ j) r := by
  unfold D
  have hi := hasDerivAt_id' r
  convert ((hi.pow 2).const_add 1).sub ((hi.const_mul 2).mul_const (c n θ j)) using 1
  norm_num

/-- The projection of the field has no singularity in the open unit disc. -/
theorem radial_cont (n : ℕ) (θ : ℝ) : ContinuousOn (radial n θ) (Set.Ioo (-1) 1) := by
  intro r hr
  apply ContinuousAt.continuousWithinAt
  unfold ContinuousAt radial
  apply tendsto_finset_sum
  intro j _
  have hd := (d_diff n θ r j).continuousAt
  have hp := d_strict n θ hr j
  have h : ContinuousAt (fun s => c n θ j - s) r := by fun_prop
  exact (h.div (hd.mul hd.sqrt) (mul_ne_zero hp.ne' (Real.sqrt_pos.2 hp).ne')).tendsto

/-- The second moment of the vertex directions determines the radial slope at the center. -/
theorem radial_deriv_zero {n : ℕ} {θ : ℝ} (hs : ∑ j ∈ range n, (c n θ j)^2 = (n:ℝ)/2) :
    HasDerivAt (radial n θ) ((n:ℝ)/2) 0 := by
  have hd (j : ℕ) : D n θ 0 j = 1 := by simp [D]
  have hsum : ∑ j ∈ range n, (3 * (c n θ j)^2 - 1) = (n:ℝ) / 2 := by
    rw [sum_sub_distrib, ← mul_sum, hs]
    simp
    ring
  rw [← hsum]
  unfold radial
  apply HasDerivAt.sum
  intro j _
  have H := d_diff n θ 0 j
  have Hs := H.sqrt (by simp [hd])
  have Hd := H.mul Hs
  have Hn := (hasDerivAt_id' (0 : ℝ)).const_sub (c n θ j)
  convert Hn.div Hd (by simp [hd]) using 1
  simp [hd]
  ring

theorem pot_radial (n : ℕ) (θ : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (pot n θ) (radial n θ r) r := by
  unfold pot radial
  apply HasDerivAt.sum
  intro j _
  have hd := d_strict n θ hr j
  have hs := Real.sqrt_pos.2 hd
  have H := (d_diff n θ r j).sqrt hd.ne'
  convert (hasDerivAt_const r (1:ℝ)).div H hs.ne' using 1
  dsimp
  rw [Real.sq_sqrt hd.le]
  field_simp
  ring

private theorem U_pot (n : ℕ) :
    U n = fun u => √2 * pot n (π/n) (exp (-u)) := by
  ext u
  unfold U F pot
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  have he := exp_pos u
  have hD : D n (π/n) (exp (-u)) j = 2 / exp u * (cosh u - c n (π/n) j) := by
    rw [D, Real.cosh_eq, exp_neg]
    field_simp
    ring
  rw [hD, Real.sqrt_mul (by positivity : 0 ≤ 2 / exp u), Real.sqrt_div (by norm_num), exp_half]
  have h2 := (Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)).ne'
  have h3 := (Real.sqrt_pos.2 he).ne'
  simp only [div_eq_mul_inv, mul_inv, inv_inv, one_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]

/-- The weighted logarithmic derivative has the opposite sign to the radial derivative. -/
theorem W_radial {n : ℕ} {u : ℝ} (hu : 0 < u) :
    W n u = -(√2 * exp (-u)^2) * radial n (π/n) (exp (-u)) := by
  have hr : exp (-u) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [exp_pos (-u)], exp_lt_one_iff.2 (by linarith)⟩
  have h := ((pot_radial n (π/n) hr).comp u ((hasDerivAt_id' u).neg.exp)).const_mul (√2)
  rw [W, U_pot]
  change exp (-u) * deriv (fun x => √2 * ((pot n (π/n)) ∘ (fun x => exp (-x))) x) u = _
  rw [h.deriv]
  ring

end Polygon
