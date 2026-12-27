import Polygon.Base
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real Finset Filter
namespace Polygon

/-- Positive prefactor in the hyperbolic decomposition of the Abel integrand. -/
def A (n u : ℝ) := n^2 * tanh (n*u/2) / ((1 + cosh (n*u)) * sinh u)

/-- Ratio governing the sign of the Abel integrand. -/
def R (n u : ℝ) := (u * (cosh (n*u/2) / sinh (n*u/2)) / n^2) *
  ((sinh (n*u) - (n/2)*sinh (2*u))/(u*(sinh u)^2))

private def flux (n : ℕ) (θ u : ℝ) : ℝ :=
  ∑ j ∈ range n, -(sinh u)^2 / (cosh u - c n θ j)^2

private lemma den_pos (n : ℕ) (θ : ℝ) (j : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < cosh u - c n θ j :=
  sub_pos.mpr (lt_of_le_of_lt (Real.cos_le_one _) (Real.one_lt_cosh.mpr hu.ne'))

private lemma g_flux (n : ℕ) (θ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v => g n θ (cosh v)) (flux n θ u / sinh u) u := by
  unfold g flux
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply HasDerivAt.sum (A := fun j v => 1 / (cosh v - c n θ j))
  intro j _
  have h := (hasDerivAt_const u (1 : ℝ)).div
    ((Real.hasDerivAt_cosh u).sub_const (c n θ j)) (den_pos n θ j hu).ne'
  convert h using 1
  dsimp
  field_simp [(Real.sinh_pos_iff.mpr hu).ne', (den_pos n θ j hu).ne']
  ring

private lemma flux_Q (n : ℕ) (θ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (flux n θ) (sinh u * Q n θ (cosh u)) u := by
  unfold Q
  rw [Finset.mul_sum]
  apply HasDerivAt.sum (A := fun j v => -(sinh v)^2 / (cosh v - c n θ j)^2)
  intro j _
  have hd := den_pos n θ j hu
  have h := ((Real.hasDerivAt_sinh u).pow 2).neg.div
    (((Real.hasDerivAt_cosh u).sub_const (c n θ j)).pow 2) (pow_ne_zero _ hd.ne')
  convert h using 1
  dsimp
  norm_num
  rw [show sinh u ^ 2 = cosh u ^ 2 - 1 by linarith [Real.cosh_sq_sub_sinh_sq u]]
  field_simp [hd.ne']
  ring

private lemma one_add_cosh_half (x : ℝ) : 1 + cosh x = 2 * (cosh (x/2))^2 := by
  have h := Real.cosh_two_mul (x/2)
  rw [mul_div_cancel₀ x (by norm_num : (2 : ℝ) ≠ 0)] at h
  linarith [Real.cosh_sq_sub_sinh_sq (x/2)]

private lemma sinh_half (x : ℝ) : sinh x = 2 * sinh (x/2) * cosh (x/2) := by
  have h := Real.sinh_two_mul (x/2)
  rw [mul_div_cancel₀ x (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact h

private lemma h_d (n u : ℝ) :
    HasDerivAt (fun v => tanh (n*v/2)) (n / (1 + cosh (n*u))) u := by
  simp only [Real.tanh_eq_sinh_div_cosh]
  have hv := ((hasDerivAt_id' u).const_mul n).div_const 2
  have hc := Real.cosh_pos (n*u/2)
  have h := hv.sinh.div hv.cosh hc.ne'
  convert h using 1
  dsimp
  rw [one_add_cosh_half]
  field_simp [hc.ne']
  linear_combination -n * Real.cosh_sq_sub_sinh_sq (n*u/2)

private lemma h_dd (n u : ℝ) :
    HasDerivAt (fun v => n / (1 + cosh (n*v)))
      (-(n^2*tanh (n*u/2)) / (1 + cosh (n*u))) u := by
  have hv := (hasDerivAt_id' u).const_mul n
  have hc := Real.cosh_pos (n*u/2)
  have h := (hasDerivAt_const u n).div (hv.cosh.const_add 1)
    (by dsimp; positivity)
  convert h using 1
  dsimp
  rw [one_add_cosh_half, sinh_half (n*u), Real.tanh_eq_sinh_div_cosh]
  field_simp [hc.ne']
  ring

private def fluxMid (n u : ℝ) : ℝ :=
  n * (n/(1 + cosh (n*u)) - tanh (n*u/2) * (cosh u / sinh u))

private lemma flux_mid_eq {n : ℕ}
    (hg : ∀ u : ℝ, 0 < u → g n (π/n) (cosh u) = n * tanh (n*u/2) / sinh u)
    {u : ℝ} (hu : 0 < u) : flux n (π/n) u = fluxMid n u := by
  have hs := Real.sinh_pos_iff.mpr hu
  have h := ((h_d n u).const_mul (n:ℝ)).div (Real.hasDerivAt_sinh u) hs.ne'
  have he : (fun v => g n (π/n) (cosh v)) =ᶠ[nhds u]
      (fun v => (n:ℝ) * tanh (n*v/2) / sinh v) :=
    (eventually_gt_nhds hu).mono (fun v hv => hg v hv)
  have heq := (g_flux n (π/n) hu).unique (h.congr_of_eventuallyEq he)
  rw [(div_eq_iff hs.ne').mp heq]
  unfold fluxMid
  field_simp [hs.ne']
  ring

private lemma coth_d {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v => cosh v / sinh v) (-1 / (sinh u)^2) u := by
  have hs := Real.sinh_pos_iff.mpr hu
  convert (Real.hasDerivAt_cosh u).div (Real.hasDerivAt_sinh u) hs.ne' using 1
  congr 1
  linarith [Real.cosh_sq_sub_sinh_sq u]

private lemma fluxMid_deriv {n u : ℝ} (hn : 0 < n) (hu : 0 < u) :
    HasDerivAt (fluxMid n) (sinh u * (n * A n u * (R n u - 1))) u := by
  have h := ((h_dd n u).sub ((h_d n u).mul (coth_d hu))).const_mul n
  convert h using 1
  dsimp
  unfold A R
  have hs := Real.sinh_pos_iff.mpr hu
  have hc := Real.cosh_pos (n*u/2)
  have hz : 0 < sinh (n*u/2) := Real.sinh_pos_iff.mpr (by positivity)
  rw [one_add_cosh_half, sinh_half (n*u), Real.sinh_two_mul u, Real.tanh_eq_sinh_div_cosh]
  field_simp [hs.ne', hc.ne', hz.ne', hn.ne', hu.ne']
  ring

theorem Q_formula {n : ℕ} (hn : 3 ≤ n)
    (hg : ∀ u : ℝ, 0 < u → g n (π/n) (cosh u) = n * tanh (n*u/2) / sinh u)
    {u : ℝ} (hu : 0 < u) :
    Q n (π/n) (cosh u) = n * A n u * (R n u - 1) := by
  have he : flux n (π/n) =ᶠ[nhds u] fluxMid n :=
    (eventually_gt_nhds hu).mono (fun _ hv => flux_mid_eq hg hv)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := (flux_Q n (π/n) hu).unique ((fluxMid_deriv hn' hu).congr_of_eventuallyEq he)
  exact mul_left_cancel₀ (Real.sinh_pos_iff.mpr hu).ne' h



/-- Derivative formulas in the notation h(u) = tanh(nu/2) from Section 4. -/
theorem hyperbolic_quotient {n u : ℝ} (hn : 0 < n) (hu : 0 < u) :
    let h := fun v : ℝ => tanh (n*v/2)
    deriv h u / h u = n / sinh (n*u) ∧
    -deriv (deriv h) u = n^2*h u / (1+cosh (n*u)) ∧
    A n u = -deriv (deriv h) u / sinh u ∧
    R n u = (h u - sinh u*cosh u*deriv h u) /
      (-deriv (deriv h) u * (sinh u)^2) := by
  let h := fun v : ℝ => tanh (n*v/2)
  have hd : deriv h = fun v => n / (1+cosh (n*v)) :=
    funext fun v => (h_d n v).deriv
  have hs := Real.sinh_pos_iff.mpr hu
  have hc := Real.cosh_pos (n*u/2)
  have hz := Real.sinh_pos_iff.mpr (by positivity : 0 < n*u/2)
  dsimp only
  unfold h at hd
  rw [hd,(h_dd n u).deriv]
  dsimp only
  refine ⟨?_,by ring,?_,?_⟩
  · rw [one_add_cosh_half,sinh_half (n*u),tanh_eq_sinh_div_cosh]
    field_simp; ring
  · unfold A
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · unfold R
    rw [one_add_cosh_half,sinh_half (n*u),sinh_two_mul u,tanh_eq_sinh_div_cosh]
    field_simp
    ring

end Polygon
