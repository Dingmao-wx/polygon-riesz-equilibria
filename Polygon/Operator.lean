import Polygon.GSign
import Polygon.GRadial

/-! The normalized Abel transform and the differential operator of Section 3. -/
noncomputable section
open Real Finset MeasureTheory Filter Topology
namespace Polygon.Riesz

def abel (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if b = 1 then f x else (∫ t in Set.Ioi (0:ℝ), t^(-b) * f (x+t)) / C b

def op (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (x^2-1) * deriv (deriv f) x + x * deriv f x - b^2 * f x

theorem polar_change (b : ℝ) (n : ℕ) (θ u : ℝ) :
    pot b n θ (exp (-u)) = (2*exp (-u))^(-b) * F b n θ (cosh u) := by
  unfold pot F
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have hD : D n θ (exp (-u)) j = 2*exp (-u)*(cosh u-c n θ j) := by
    rw [D, Real.cosh_eq, exp_neg]
    field_simp
    ring
  rw [hD, Real.mul_rpow (by positivity)
    (show 0 ≤ cosh u - c n θ j from sub_nonneg.mpr ((cos_le_one _).trans (one_le_cosh u)))]

theorem F_one (n : ℕ) (θ : ℝ) {x : ℝ} (hx : 1 < x) : F 1 n θ x = g n θ x := by
  unfold F g
  apply sum_congr rfl
  intro j _
  rw [Real.rpow_neg (show 0 ≤ x - c n θ j from sub_nonneg.mpr ((cos_le_one _).trans hx.le)),Real.rpow_one,one_div]

theorem F_abel {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (n : ℕ) (θ : ℝ) {x : ℝ} (hx : 1 < x) :
    F b n θ x = abel b (g n θ) x := by
  unfold abel
  split
  · subst b; exact F_one n θ hx
  rename_i hne
  have hlt := hb1.lt_of_ne hne
  have ha (j : ℕ) : 0 < x - c n θ j := sub_pos.mpr ((cos_le_one _).trans_lt hx)
  rw [eq_div_iff (C_pos hb hlt).ne',mul_comm]
  simp only [g,F,Finset.mul_sum,mul_one_div,show ∀ t z : ℝ, x+t-z = x-z+t by intros; ring]
  rw [integral_finset_sum (range n) (f := fun j (t : ℝ) => t^(-b) / (x-c n θ j+t))
    (fun j _ => mom1_int hb hlt (ha j))]
  exact sum_congr rfl fun j _ => (mom1 (b := b) (ha j)).symm

theorem F_first (b : ℝ) (n : ℕ) (θ : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (F b n θ) (∑ j ∈ range n, -b * (x-c n θ j)^(-b-1)) x := by
  unfold F
  apply HasDerivAt.sum
  intro j _
  have h := sub_pos.mpr ((cos_le_one (θ-angle n j)).trans_lt hx)
  convert ((hasDerivAt_id' x).sub_const (c n θ j)).rpow_const (p := -b) (Or.inl h.ne') using 1
  ring

theorem F_second (b : ℝ) (n : ℕ) (θ : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (deriv (F b n θ))
      (∑ j ∈ range n, b*(b+1) * (x-c n θ j)^(-b-1-1)) x := by
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun t => ∑ j ∈ range n, -b * (t-c n θ j)^(-b-1)) ?_ ?_
  · apply HasDerivAt.sum
    intro j _
    have h := sub_pos.mpr ((cos_le_one (θ-angle n j)).trans_lt hx)
    convert (((hasDerivAt_id' x).sub_const (c n θ j)).rpow_const
      (p := -b-1) (Or.inl h.ne')).const_mul (-b) using 1
    ring
  · exact (eventually_gt_nhds hx).mono fun _ ht => (F_first b n θ ht).deriv

theorem op_sum (b : ℝ) (n : ℕ) (θ : ℝ) {x : ℝ} (hx : 1 < x) :
    op b (F b n θ) x = ∑ j ∈ range n, L b (x-c n θ j) (c n θ j) := by
  rw [op, (F_second b n θ hx).deriv, (F_first b n θ hx).deriv, F]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have h : 0 < x-c n θ j := sub_pos.mpr ((cos_le_one _).trans_lt hx)
  rw [Real.rpow_sub_one h.ne' (-b-1),Real.rpow_sub_one h.ne' (-b), L]
  field_simp
  ring

theorem W_operator (b : ℝ) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    deriv (W b n) u = exp (-(b*u)) * op b (F b n (π/n)) (cosh u) := by
  rw [(W_deriv b hu).deriv,op_sum b n _ (one_lt_cosh.mpr hu.ne')]

/-- Proposition 3.2 including the identity transform at the endpoint. -/
theorem operator_abel {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (n : ℕ) {x : ℝ} (hx : 1 < x) :
    op b (F b n (π/n)) x = abel b (Q b n (π/n)) x := by
  have hsq : 0 < x^2-1 := by nlinarith
  let u := arsinh (√(x^2-1))
  have hu : 0 < u := arsinh_pos_iff.mpr (Real.sqrt_pos.mpr hsq)
  have he : cosh u = x := by
    unfold u
    rw [cosh_arsinh,Real.sq_sqrt hsq.le,add_sub_cancel,Real.sqrt_sq (by linarith : 0 ≤ x)]
  rw [← he]
  apply mul_left_cancel₀ (exp_pos (-(b*u))).ne'
  rw [← W_operator b n hu, abel]
  split
  · subst b; rw [(W_one n hu).deriv,one_mul]
  · rename_i hne
    rw [(W_link hb (hb1.lt_of_ne hne) n hu).deriv]
    ring

theorem Q_operator (b : ℝ) (n : ℕ) (θ : ℝ) {x : ℝ} (hx : 1 < x) :
    Q b n θ x = (x^2-1)*deriv (deriv (g n θ)) x +
      (3-2*b)*x*deriv (g n θ) x + (1-2*b)*g n θ x := by
  have he : g n θ =ᶠ[𝓝 x] F 1 n θ := (eventually_gt_nhds hx).mono fun _ ht => (F_one n θ ht).symm
  rw [he.deriv.deriv_eq,he.deriv_eq,(F_second 1 n θ hx).deriv,(F_first 1 n θ hx).deriv,Q,g]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h : 0 < x-c n θ j := sub_pos.mpr ((cos_le_one _).trans_lt hx)
  rw [Real.rpow_sub_one h.ne' (-1-1),Real.rpow_sub_one h.ne' (-1),
    Real.rpow_neg h.le,Real.rpow_one]
  field_simp
  ring

end Polygon.Riesz
