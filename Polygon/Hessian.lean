import Polygon.PolarSigns
import Polygon.Inertia
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Real Filter Topology Finset
namespace Polygon.Riesz

abbrev Hess (b : ℝ) (n : ℕ) (p : Point) : Form :=
  fderiv ℝ (fderiv ℝ (potential b n)) p

theorem hess_symm {b : ℝ} {n : ℕ} {p : Point} (hp : ZeroAt b n p) (v w : Point) :
    Hess b n p v w = Hess b n p w v := by
  have ha : ∀ᶠ q in 𝓝 p, ∀ j ∈ range n, q ≠ vertex n j :=
    (eventually_all_finset _).mpr fun j hj => eventually_ne_nhds (hp.1 j (mem_range.mp hj))
  have hf : ∀ᶠ q in 𝓝 p, HasFDerivAt (potential b n) (fderiv ℝ (potential b n) q) q :=
    ha.mono fun q hq => (potential_grad b n (p := q) fun j hj =>
      hq j (mem_range.mpr hj)).differentiableAt.hasFDerivAt
  exact second_derivative_symmetric_of_eventually hf
    (potential_hessian b hp.1 (field_diff b n hp.1)).differentiableAt.hasFDerivAt v w

theorem hess_eval {b : ℝ} {n : ℕ} {p : Point} (hp : ZeroAt b n p) (v w : Point) :
    Hess b n p v w = -2*b * dual (fderiv ℝ (field b n) p v) w := by
  unfold Hess
  rw [(potential_hessian b hp.1 (field_diff b n hp.1)).fderiv]
  rfl

theorem hess_vertical {b : ℝ} {n : ℕ} (hn : 3 ≤ n) {p : Point} (hp : ZeroAt b n p)
    (v : Point) :
    Hess b n p v vertical =
      -2*b * (∑ j ∈ range n, distSq p (vertex n j) ^ (-b-1)) * v.2.2 := by
  rw [hess_eval hp, dual_apply, (normal_component (v := v) hn hp (inside b hn hp).1).2]
  simp [vertical, mul_assoc]

theorem hess_vertical_neg {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n)
    {p : Point} (hp : ZeroAt b n p) : Hess b n p vertical vertical < 0 := by
  rw [hess_vertical hn hp, show vertical.2.2 = 1 from rfl, mul_one]
  exact mul_neg_of_neg_of_pos (by linarith)
    (normal_component (v := vertical) hn hp (inside b hn hp).1).1

theorem hess_radial {b : ℝ} {n : ℕ} {θ r : ℝ} (hr : -1 < r) (hr1 : r < 1)
    (hp : ZeroAt b n (ray θ r)) :
    Hess b n (ray θ r) (ray θ 1) (ray θ 1) = deriv (deriv (pot b n θ)) r := by
  have hd := field_diff b n hp.1
  have hx := hd.hasFDerivAt.fst.comp_hasDerivAt r (ray_dr θ r)
  have hy := hd.hasFDerivAt.snd.fst.comp_hasDerivAt r (ray_dr θ r)
  have h := (hx.const_mul (-cos θ)).sub (hy.const_mul (sin θ))
  let v := fderiv ℝ (field b n) (ray θ r) (ray θ 1)
  change HasDerivAt (fun s => -cos θ * (field b n (ray θ s)).1 -
    sin θ * (field b n (ray θ s)).2.1) (-cos θ * v.1 - sin θ * v.2.1) r at h
  simp only [radial_ray] at h
  rw [hess_eval hp, dual_apply, radial_second b n θ hr hr1, h.deriv]
  change -2*b * (v.1 * (1 * cos θ) + v.2.1 * (1 * sin θ) + v.2.2 * 0) = _
  ring

theorem hess_angle {b : ℝ} {n : ℕ} {θ r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hp : ZeroAt b n (ray θ r)) :
    Hess b n (ray θ r) (tangent θ r) (tangent θ r) =
      deriv (deriv (fun t => pot b n t r)) θ := by
  have h := angle_cross (field_diff b n hp.1) hp.2
  rw [hess_eval hp, dual_apply, angle_second b n θ hr hr1, h.deriv]
  simp only [tangential,tangent]
  ring

theorem hess_cross {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n j : ℕ} (hn : 3 ≤ n)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hp : ZeroAt b n (ray (mid n j) r)) :
    Hess b n (ray (mid n j) r) (ray (mid n j) 1) (tangent (mid n j) 1) = 0 := by
  have h := radial_cross (field_diff b n hp.1)
    (fun s hs hs1 => (angular_zero_iff hb hb1 hn _ hs hs1).mpr (mid_sin hn)) hr hr1
  rw [hess_eval hp, dual_apply]
  simp only [tangent, one_mul, mul_zero, add_zero]
  unfold tangential at h
  linear_combination -2*b * h

theorem hess_unit_angle {b : ℝ} {n : ℕ} {θ r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hp : ZeroAt b n (ray θ r)) :
    Hess b n (ray θ r) (tangent θ 1) (tangent θ 1) =
      deriv (deriv (fun t => pot b n t r)) θ / r^2 := by
  have he : tangent θ r = r • tangent θ 1 := by ext <;> simp [tangent]
  rw [← hess_angle hr hr1 hp, he, map_smul, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem center_radial (b : ℝ) {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    Hess b n 0 (ray θ 1) (ray θ 1) = 2*n*b^2 := by
  have he : ray θ 0 = 0 := by simp [ray]
  have hz : ZeroAt b n (ray θ 0) := he.symm ▸ origin b hn
  have h := hess_radial (by norm_num) (by norm_num) hz
  rw [he, radial_second b n θ (by norm_num) (by norm_num),
    (radial_deriv_zero b (sum_cos_sq hn θ)).deriv] at h
  rw [h]
  ring

theorem center_vertical (b : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    Hess b n 0 vertical vertical = -2*n*b := by
  have hd (j : ℕ) : distSq 0 (vertex n j) = 1 := by
    simp [distSq, vertex, ray, Real.cos_sq_add_sin_sq]
  rw [hess_vertical hn (origin b hn)]
  simp [hd,vertical]
  ring

theorem center_index {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n) :
    HasMorseIndex (Hess b n 0) 1 := by
  apply index_one (hess_vertical_neg hb hn (origin b hn))
  intro v hv hne
  obtain ⟨hr,θ,_,_,he⟩ := plane_ray hv hne
  have he' : v = radius v • ray θ 1 := by simpa [ray] using he
  conv_rhs => rw [he']
  rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    center_radial b hn]
  positivity

theorem apothem_index {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n j : ℕ} (hn : 3 ≤ n)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hp : ZeroAt b n (ray (mid n j) r)) :
    HasMorseIndex (Hess b n (ray (mid n j) r)) 2 := by
  have he : ray (mid n j) 1 ≠ 0 := by
    intro h
    have hh := radius_ray (mid n j) zero_le_one
    rw [h] at hh
    simp [radius] at hh
  have hz := ((ray_zero_iff b n _ hr hr1).mp hp).1
  have hv : Hess b n (ray (mid n j) r) (ray (mid n j) 1) vertical = 0 := by
    rw [hess_vertical hn hp, show (ray (mid n j) 1).2.2 = 0 from rfl, mul_zero]
  refine index_two (t := tangent (mid n j) 1) he rfl ?_ (hess_vertical_neg hb hn hp) hv
    ((hess_symm hp _ _).trans hv) ?_
  · rw [hess_radial (by linarith) hr1 hp]
    exact apothem_radial_neg hb hb1 hn hr hr1 hz
  · rw [hess_unit_angle hr hr1 hp]
    exact div_pos (apothem_angle_pos hb hb1 hn j hr hr1) (by positivity)

theorem morse_index {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    {p : Point} (hp : Critical b n p) :
    HasMorseIndex (Hess b n p) (if p = 0 then 1 else 2) := by
  by_cases h : p = 0
  · rw [if_pos h,h]
    exact center_index hb hn
  rw [if_neg h]
  have hz := (critical_iff hb).mp hp
  obtain ⟨r,hr,ha,he⟩ := zero_set hb hb1 hn
  have hm : p ∈ zeros b n := hz
  rw [he] at hm
  rcases hm with he' | ⟨j,_,rfl⟩
  · exact (h he').elim
  exact apothem_index hb hb1 hn hr (ha.trans_le (cos_le_one _)) hz

end Polygon.Riesz
