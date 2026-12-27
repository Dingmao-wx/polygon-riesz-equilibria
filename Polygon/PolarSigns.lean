import Riesz

/-! First and second derivatives in the two polar directions. -/
noncomputable section
open Real Filter Topology Finset
namespace Polygon.Riesz

theorem mid_cos {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    cos (n * mid n j) = -1 := by
  rw [scale_mid hn, show (2 * (j : ℝ) + 1) * π = π + j * (2 * π) by ring,
    cos_add_nat_mul_two_pi, cos_pi]

theorem potential_ray (b : ℝ) (n : ℕ) (θ r : ℝ) :
    potential b n (ray θ r) = pot b n θ r := by
  simp only [potential, pot, ray_distSq]

theorem pot_angle (b : ℝ) (n : ℕ) (θ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun t => pot b n t r) (-2*b*r * angular b n θ r) θ := by
  unfold pot angular
  rw [mul_sum]
  apply HasDerivAt.sum
  intro j _
  have hd := d_strict n θ (r := r) ⟨by linarith,hr1⟩ j
  have h : HasDerivAt (fun t => D n t r j) (2*r*sin (θ-angle n j)) θ := by
    convert ((((hasDerivAt_id' θ).sub_const (angle n j)).cos).const_mul (2*r)).const_sub
      (1+r^2) using 1
    ring
  convert h.rpow_const (p := -b) (Or.inl hd.ne') using 1
  ring

theorem angular_stationary {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    (θ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    deriv (fun t => pot b n t r) θ = 0 ↔ sin (n*θ) = 0 := by
  rw [(pot_angle b n θ hr hr1).deriv, mul_eq_zero, or_iff_right (by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hb.ne') hr.ne'), angular_zero_iff hb hb1 hn θ hr hr1]

theorem vertex_deriv_pos {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n)
    (j : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    0 < deriv (pot b n (angle n j)) r := by
  have h := radial_period b hn 0 r j
  rw [zero_add] at h
  rw [(pot_radial b n _ ⟨by linarith,hr1⟩).deriv, h]
  exact mul_pos (by positivity) (vertex_pos hb hn hr hr1)

theorem angular_slope_neg {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    (j : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {a : ℝ}
    (hd : HasDerivAt (fun t => angular b n t r) a (mid n j)) : a < 0 := by
  let θ := mid n j
  obtain ⟨k,hk,h⟩ := angular_factor hb hb1 hn hr hr1
  have hs : sin (n*θ) = 0 := mid_sin hn
  have ha := (angular_zero_iff hb hb1 hn θ hr hr1).mpr hs
  have ds : HasDerivAt (fun t : ℝ => sin (n*t)) (-(n:ℝ)) θ := by
    simpa only [θ, mul_one, mid_cos hn j, neg_one_mul] using
      ((hasDerivAt_id' θ).const_mul (n:ℝ)).sin
  have ls := hasDerivAt_iff_tendsto_slope.mp ds
  have la := hasDerivAt_iff_tendsto_slope.mp hd
  have he : k * (-(n:ℝ))^2 ≤ -(n:ℝ) * a := by
    apply le_of_tendsto_of_tendsto ((ls.pow 2).const_mul k) (ls.mul la)
    apply Filter.Eventually.of_forall
    intro t
    simp only [slope_def_field, θ, show angular b n (mid n j) r = 0 from ha, mid_sin hn, sub_zero]
    rw [div_pow, ← mul_div_assoc, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (h t) (sq_nonneg _)
  rw [neg_sq, neg_mul] at he
  have hn0 : 0 < (n:ℝ) := by positivity
  exact neg_of_mul_neg_right (neg_pos.mp ((show 0 < k * (n:ℝ)^2 by positivity).trans_le he)) hn0.le

theorem angular_diff (b : ℝ) (n : ℕ) (θ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    DifferentiableAt ℝ (fun t => angular b n t r) θ := by
  unfold angular
  apply DifferentiableAt.sum
  intro j _
  apply DifferentiableAt.mul
  · fun_prop
  · have h : DifferentiableAt ℝ (fun t => D n t r j) θ := by unfold D c; fun_prop
    exact h.rpow_const (Or.inl (d_strict n θ (r := r) ⟨by linarith,hr1⟩ j).ne')

theorem angle_second (b : ℝ) (n : ℕ) (θ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    deriv (deriv (fun t => pot b n t r)) θ =
      -2*b*r * deriv (fun t => angular b n t r) θ := by
  have he : deriv (fun t => pot b n t r) = fun t => -2*b*r * angular b n t r :=
    funext fun t => (pot_angle b n t hr hr1).deriv
  rw [he]
  exact ((angular_diff b n θ hr hr1).hasDerivAt.const_mul _).deriv

theorem apothem_angle_pos {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    (j : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    0 < deriv (deriv (fun t => pot b n t r)) (mid n j) := by
  rw [angle_second b n _ hr hr1]
  exact mul_pos_of_neg_of_neg (by linarith [show 0 < 2*b*r by positivity])
    (angular_slope_neg hb hb1 hn j hr hr1 (angular_diff b n _ hr hr1).hasDerivAt)

theorem radial_slope (b : ℝ) (n : ℕ) (θ : ℝ) {r : ℝ} (hr : -1 < r) (hr1 : r < 1) :
    DifferentiableAt ℝ (radial b n θ) r := by
  unfold radial
  apply DifferentiableAt.sum
  intro j _
  apply DifferentiableAt.mul
  · fun_prop
  · have h : DifferentiableAt ℝ (fun t => D n θ t j) r := by unfold D; fun_prop
    exact h.rpow_const (Or.inl (d_strict n θ ⟨hr,hr1⟩ j).ne')

theorem radial_second (b : ℝ) (n : ℕ) (θ : ℝ) {r : ℝ} (hr : -1 < r) (hr1 : r < 1) :
    deriv (deriv (pot b n θ)) r = 2*b * deriv (radial b n θ) r := by
  apply HasDerivAt.deriv
  refine ((radial_slope b n θ hr hr1).hasDerivAt.const_mul (2*b)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr hr1] with s hs using (pot_radial b n θ hs).deriv

theorem stationary_W_deriv {b : ℝ} {n j : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hz : radial b n (mid n j) r = 0) :
    deriv (W b n) (-log r) =
      (2:ℝ)^b * exp (-2*b*(-log r)) * r^2 * deriv (deriv (pot b n (mid n j))) r := by
  let u := -log r
  have hu : 0 < u := neg_pos.mpr (log_neg hr hr1)
  have hr' : exp (-u) = r := by simp [u,exp_log hr]
  let k := fun x : ℝ => -((2:ℝ)^b * exp (-2*b*x) * (2*b) * exp (-x))
  have hk : DifferentiableAt ℝ k u := by unfold k; fun_prop
  let f := radial b n (mid n j) ∘ (fun x : ℝ => exp (-x))
  have hd := (radial_slope b n (mid n j) (by linarith) hr1).hasDerivAt
  have h : HasDerivAt (radial b n (mid n j)) (deriv (radial b n (mid n j)) r) (exp (-u)) :=
    hr' ▸ hd
  have hf : HasDerivAt f (deriv (radial b n (mid n j)) r * (exp (-u) * -1)) u :=
    h.comp u (hasDerivAt_id' u).neg.exp
  have hz' : f u = 0 := by simp only [f, Function.comp_apply, hr', hz]
  have heq : W b n =ᶠ[𝓝 u] (fun x => k x * f x) := by
    filter_upwards [lt_mem_nhds hu] with x hx
    dsimp only [f, k, Function.comp_apply]
    rw [mid, radial_period b hn, W_radial b hx]
  rw [((hk.hasDerivAt.mul hf).congr_of_eventuallyEq heq).deriv, hz',
    radial_second b n _ (by linarith) hr1]
  unfold k
  rw [hr']
  unfold u
  ring

theorem apothem_radial_neg {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n j : ℕ} (hn : 3 ≤ n)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hz : radial b n (mid n j) r = 0) :
    deriv (deriv (pot b n (mid n j))) r < 0 := by
  have hw := W_root_neg hb hn (W_diff b n) (W_sign hb hb1 hn)
    (neg_pos.mpr (log_neg hr hr1)) (W_zero hn hr hr1 hz)
  rw [stationary_W_deriv hn hr hr1 hz] at hw
  exact neg_of_mul_neg_right hw (by positivity)

end Polygon.Riesz
