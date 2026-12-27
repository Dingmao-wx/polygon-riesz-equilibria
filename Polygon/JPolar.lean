import Polygon.GProject

noncomputable section
open Real Filter
namespace Polygon.Riesz

private def tangential (θ : ℝ) (p : Point) : ℝ := cos θ * p.2.1 - sin θ * p.1

private theorem tangential_ray (b : ℝ) (n : ℕ) (θ r : ℝ) :
    tangential θ (field b n (ray θ r)) = angular b n θ r := by
  rw [field_ray]
  change cos θ * (radial b n θ r * (-sin θ) + angular b n θ r * cos θ) -
      sin θ * (radial b n θ r * (-cos θ) + angular b n θ r * (-sin θ)) = _
  linear_combination angular b n θ r * cos_sq_add_sin_sq θ

private theorem radial_ray (b : ℝ) (n : ℕ) (θ r : ℝ) :
    (-cos θ) * (field b n (ray θ r)).1 - sin θ * (field b n (ray θ r)).2.1 =
      radial b n θ r := by
  rw [field_ray]
  change (-cos θ) * (radial b n θ r * (-cos θ) + angular b n θ r * (-sin θ)) -
      sin θ * (radial b n θ r * (-sin θ) + angular b n θ r * cos θ) = _
  linear_combination radial b n θ r * cos_sq_add_sin_sq θ

private theorem ray_dr (θ r : ℝ) : HasDerivAt (ray θ) (ray θ 1) r :=
  ((hasDerivAt_id' r).mul_const (cos θ)).prodMk
    (((hasDerivAt_id' r).mul_const (sin θ)).prodMk (hasDerivAt_const r (0 : ℝ)))

private def tangent (θ r : ℝ) : Point := (r * (-sin θ), r * cos θ, 0)

private theorem ray_dt (θ r : ℝ) : HasDerivAt (fun t => ray t r) (tangent θ r) θ :=
  ((hasDerivAt_cos θ).const_mul r).prodMk
    (((hasDerivAt_sin θ).const_mul r).prodMk (hasDerivAt_const θ (0 : ℝ)))

theorem radial_kernel {b : ℝ} {n : ℕ} {θ r : ℝ}
    (hd : DifferentiableAt ℝ (field b n) (ray θ r))
    (hk : fderiv ℝ (field b n) (ray θ r) (ray θ 1) = 0) :
    HasDerivAt (radial b n θ) 0 r := by
  have hx := hd.hasFDerivAt.fst.comp_hasDerivAt r (ray_dr θ r)
  have hy := hd.hasFDerivAt.snd.fst.comp_hasDerivAt r (ray_dr θ r)
  have hp := (hx.const_mul (-cos θ)).sub (hy.const_mul (sin θ))
  change HasDerivAt (fun s => (-cos θ) * (field b n (ray θ s)).1 -
      sin θ * (field b n (ray θ s)).2.1)
    ((-cos θ) * (fderiv ℝ (field b n) (ray θ r) (ray θ 1)).1 -
      sin θ * (fderiv ℝ (field b n) (ray θ r) (ray θ 1)).2.1) r at hp
  simpa only [hk, radial_ray, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero] using hp

private theorem radial_cross {b : ℝ} {n : ℕ} {θ r : ℝ}
    (hd : DifferentiableAt ℝ (field b n) (ray θ r))
    (hθ : ∀ s : ℝ, 0 < s → s < 1 → angular b n θ s = 0)
    (hr : 0 < r) (hr1 : r < 1) :
    tangential θ (fderiv ℝ (field b n) (ray θ r) (ray θ 1)) = 0 := by
  have hx := hd.hasFDerivAt.fst.comp_hasDerivAt r (ray_dr θ r)
  have hy := hd.hasFDerivAt.snd.fst.comp_hasDerivAt r (ray_dr θ r)
  have hp : HasDerivAt (fun s => tangential θ (field b n (ray θ s)))
      (tangential θ (fderiv ℝ (field b n) (ray θ r) (ray θ 1))) r :=
    (hy.const_mul (cos θ)).sub (hx.const_mul (sin θ))
  apply hp.unique
  apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr hr1] with s hs
  exact (tangential_ray b n θ s).trans (hθ s hs.1 hs.2)

private theorem angle_cross {b : ℝ} {n : ℕ} {θ r : ℝ}
    (hd : DifferentiableAt ℝ (field b n) (ray θ r))
    (hz : field b n (ray θ r) = 0) :
    HasDerivAt (fun t => angular b n t r)
      (tangential θ (fderiv ℝ (field b n) (ray θ r) (tangent θ r))) θ := by
  have hx := hd.hasFDerivAt.fst.comp_hasDerivAt θ (ray_dt θ r)
  have hy := hd.hasFDerivAt.snd.fst.comp_hasDerivAt θ (ray_dt θ r)
  have hp := ((hasDerivAt_cos θ).mul hy).sub ((hasDerivAt_sin θ).mul hx)
  let w := fderiv ℝ (field b n) (ray θ r) (tangent θ r)
  change HasDerivAt (fun t => tangential t (field b n (ray t r)))
    ((-sin θ * (field b n (ray θ r)).2.1 + cos θ * w.2.1) -
     (cos θ * (field b n (ray θ r)).1 + sin θ * w.1)) θ at hp
  simp only [hz, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add, tangential_ray] at hp
  exact hp

private theorem tangent_decomp (θ : ℝ) {r : ℝ} (hr : 0 < r)
    {v : Point} (hv : v.2.2 = 0) :
    ∃ a d : ℝ, v = a • ray θ 1 + d • tangent θ r := by
  refine ⟨cos θ * v.1 + sin θ * v.2.1, (cos θ * v.2.1 - sin θ * v.1) / r, ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, ray, tangent, hv, one_mul, mul_zero, add_zero]
  · field_simp
    linear_combination -v.1 * r * (cos_sq_add_sin_sq θ)
  · field_simp
    linear_combination -v.2.1 * r * (cos_sq_add_sin_sq θ)

theorem polar_kernel {b : ℝ} {n : ℕ} {θ r : ℝ}
    (hd : DifferentiableAt ℝ (field b n) (ray θ r))
    (hz : field b n (ray θ r) = 0)
    (hθ : ∀ s : ℝ, 0 < s → s < 1 → angular b n θ s = 0)
    (hs : ¬ HasDerivAt (radial b n θ) 0 r)
    (ht : ¬ HasDerivAt (fun t => angular b n t r) 0 θ)
    (hr : 0 < r) (hr1 : r < 1) {v : Point} (hv : v.2.2 = 0)
    (hk : fderiv ℝ (field b n) (ray θ r) v = 0) : v = 0 := by
  obtain ⟨a, d, rfl⟩ := tangent_decomp θ hr hv
  rw [map_add, map_smul, map_smul] at hk
  have hp : ∀ (p q : Point), tangential θ (a • p + d • q) =
      a * tangential θ p + d * tangential θ q := by
    intro p q
    simp only [tangential, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  have hp0 : tangential θ (0 : Point) = 0 := by simp [tangential]
  have hk' := congrArg (tangential θ) hk
  rw [hp, hp0, radial_cross hd hθ hr hr1, mul_zero, zero_add] at hk'
  have hd0 : d = 0 := by
    rcases mul_eq_zero.mp hk' with h | h
    · exact h
    · have hA := angle_cross hd hz
      rw [h] at hA
      exact (ht hA).elim
  rw [hd0, zero_smul, add_zero] at hk ⊢
  rcases smul_eq_zero.mp hk with ha | h
  · rw [ha, zero_smul]
  · exact (hs (radial_kernel hd h)).elim

end Polygon.Riesz
