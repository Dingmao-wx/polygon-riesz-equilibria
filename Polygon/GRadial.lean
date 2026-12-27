import Polygon.General

noncomputable section
open Real Finset
namespace Polygon.Riesz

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

/-- The radial component is continuous throughout the open disc. -/
theorem radial_cont (b : ℝ) (n : ℕ) (θ : ℝ) :
    ContinuousOn (radial b n θ) (Set.Ioo (-1) 1) := by
  intro r hr
  apply ContinuousAt.continuousWithinAt
  unfold ContinuousAt radial
  apply tendsto_finset_sum
  intro j _
  have hd := (d_diff n θ r j).continuousAt
  have hp := d_strict n θ hr j
  have h : ContinuousAt (fun s => c n θ j - s) r := by fun_prop
  exact (h.mul (hd.rpow_const (p := -b-1) (Or.inl hp.ne'))).tendsto

/-- The second moment of the vertex directions determines the radial slope at the center. -/
theorem radial_deriv_zero (b : ℝ) {n : ℕ} {θ : ℝ}
    (hs : ∑ j ∈ range n, (c n θ j)^2 = (n:ℝ)/2) :
    HasDerivAt (radial b n θ) (b*n) 0 := by
  have hd (j : ℕ) : D n θ 0 j = 1 := by simp [D]
  have hsum : ∑ j ∈ range n, (2*(b+1) * (c n θ j)^2 - 1) = b*n := by
    rw [sum_sub_distrib, ← mul_sum, hs]
    simp
    ring
  rw [← hsum]
  unfold radial
  apply HasDerivAt.sum
  intro j _
  have H := d_diff n θ 0 j
  have Hd := H.rpow_const (p := -b-1) (Or.inl (by simp [hd]))
  have Hn := (hasDerivAt_id' (0 : ℝ)).const_sub (c n θ j)
  convert Hn.mul Hd using 1
  simp [hd]
  ring

theorem pot_radial (b : ℝ) (n : ℕ) (θ : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (pot b n θ) (2*b * radial b n θ r) r := by
  unfold pot radial
  rw [mul_sum]
  apply HasDerivAt.sum
  intro j _
  have hd := d_strict n θ hr j
  convert (d_diff n θ r j).rpow_const (p := -b) (Or.inl hd.ne') using 1
  ring

private theorem U_pot (b : ℝ) (n : ℕ) :
    U b n = fun u => (2:ℝ)^b * pot b n (π/n) (exp (-u)) := by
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
  have hc : 0 ≤ cosh u - c n (π/n) j :=
    sub_nonneg.mpr ((cos_le_one _).trans (one_le_cosh u))
  have h2 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b
  rw [hD, Real.mul_rpow (by positivity : 0 ≤ 2 / exp u) hc,
    Real.div_rpow (by norm_num) he.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_neg he.le, mul_comm b u, Real.exp_mul]
  simp only [div_eq_mul_inv, inv_inv]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]

/-- The logarithmic coordinate sends the radial derivative to a weighted derivative. -/
theorem W_radial (b : ℝ) {n : ℕ} {u : ℝ} (hu : 0 < u) :
    W b n u = -((2:ℝ)^b * exp (-2*b*u) * (2*b) * exp (-u)) *
      radial b n (π/n) (exp (-u)) := by
  have hr : exp (-u) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [exp_pos (-u)], exp_lt_one_iff.2 (by linarith)⟩
  have h := ((pot_radial b n (π/n) hr).comp u ((hasDerivAt_id' u).neg.exp)).const_mul ((2:ℝ)^b)
  rw [W, U_pot]
  change exp (-2*b*u) *
    deriv (fun x => (2:ℝ)^b * ((pot b n (π/n)) ∘ (fun x => exp (-x))) x) u = _
  rw [h.deriv]
  ring

end Polygon.Riesz
