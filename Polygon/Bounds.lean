import Polygon.LocalAnalysis
import Polygon.Operator

noncomputable section
open Real Finset Filter Topology
namespace Polygon.Riesz

/-- Pointwise bound giving the O(x⁻²) estimate after Proposition 3.2. -/
theorem Q_decay {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (n : ℕ) (θ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    |Q b n θ x| ≤ 20*n / x^2 := by
  let M := 20/x^2
  have he : 20*n/x^2 = ∑ _j ∈ range n, M := by simp [M]; ring
  rw [he,Q]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  let z := c n θ j
  have hz : |z| ≤ 1 := abs_cos_le_one _
  have hz2 : z^2 ≤ 1 := by nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have ha : 1 ≤ x-z := by linarith [(abs_le.mp hz).2]
  have hd : 0 < x-z := by linarith
  have he' : 0 < x := by linarith
  have hm : x^2 ≤ 4*(x-z)^2 := by
    nlinarith [show x ≤ 2*(x-z) by linarith [(abs_le.mp hz).2]]
  have h3 : (x-z)^2 ≤ (x-z)^3 := by
    rw [pow_succ _ 2]
    exact le_mul_of_one_le_right (sq_nonneg _) ha
  have h1 : |(1+2*b)*z| ≤ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1+2*b)]
    nlinarith
  have h2 : |2*(z^2-1)| ≤ 2 := by
    rw [abs_of_nonpos (by linarith : 2*(z^2-1) ≤ 0)]
    nlinarith [sq_nonneg z]
  refine (abs_add_le _ _).trans ?_
  change |(1+2*b)*z/(x-z)^2| + |2*(z^2-1)/(x-z)^3| ≤ 20/x^2
  rw [abs_div,abs_div,abs_of_pos (by positivity : 0 < (x-z)^2),
    abs_of_pos (by positivity : 0 < (x-z)^3),show 20/x^2 = 12/x^2 + 8/x^2 by ring]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]

theorem W_negative_tail {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 3 ≤ n) :
    ∀ᶠ u : ℝ in atTop, W b n u < 0 := by
  have he : Tendsto (fun u : ℝ => exp (-u)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,
      Eventually.of_forall fun u => exp_pos (-u)⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (near_center hb hn (π/n))] with u hu hp
  have hr : exp (-u) ∈ Set.Ioo (-1:ℝ) 1 :=
    ⟨by linarith [exp_pos (-u)],exp_lt_one_iff.mpr (by linarith)⟩
  rw [(pot_radial b n _ hr).deriv] at hp
  rw [W_radial b hu]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
    (pos_of_mul_pos_right hp (by positivity))

/-- The normalized Coulomb field is the negative gradient in the Euclidean pairing. -/
theorem coulomb_gradient {n : ℕ} {p : Point} (hp : ∀ j < n, p ≠ vertex n j) :
    fderiv ℝ (potential (1/2) n) p = -dual (Polygon.field n p) := by
  have h : field (1/2) n p = Polygon.field n p := by
    unfold field Polygon.field
    apply sum_congr rfl
    intro j hj
    have hd := normal_distSq_pos (hp j (mem_range.mp hj))
    rw [show -(1/2:ℝ)-1 = -(1/2*(↑(3:ℕ):ℝ)) by norm_num,
      Real.rpow_neg hd.le,Real.rpow_mul_natCast hd.le,Real.sqrt_eq_rpow]
    simp only [one_div]
  rw [(potential_grad (1/2) n hp).fderiv,h]
  apply ContinuousLinearMap.ext
  intro v
  change -2*(1/2:ℝ) * dual (Polygon.field n p) v = -(dual (Polygon.field n p) v)
  ring

/-- The center quadratic form in the ambient Cartesian coordinates. -/
theorem center_quadratic (b : ℝ) {n : ℕ} (hn : 3 ≤ n) (v : Point) :
    Hess b n 0 v v =
      2*n*b^2 * (v.1^2 + v.2.1^2) - 2*n*b * v.2.2^2 := by
  let w : Point := (v.1,v.2.1,0)
  have he : v = w + v.2.2 • vertical := by ext <;> simp [w,vertical]
  have hq : Hess b n 0 w w = 2*n*b^2 * (v.1^2 + v.2.1^2) := by
    by_cases hw : w = 0
    · have hx : v.1 = 0 := congrArg Prod.fst hw
      have hy : v.2.1 = 0 := congrArg (fun u : Point => u.2.1) hw
      simp [hw,hx,hy]
    obtain ⟨_,θ,_,_,hθ⟩ := plane_ray (show w.2.2 = 0 from rfl) hw
    have hθ' : w = radius w • ray θ 1 := by simpa [ray] using hθ
    have hrad : radius w ^ 2 = v.1^2+v.2.1^2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hθ',map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      center_radial b hn,← mul_assoc,← sq,hrad,mul_comm]
  have hc : Hess b n 0 w vertical = 0 := by
    rw [hess_vertical hn (origin b hn),show w.2.2 = 0 from rfl,mul_zero]
  have hc' := (hess_symm (origin b hn) vertical w).trans hc
  conv_lhs => rw [he]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,hc,hc',hq,center_vertical b hn]
  ring

end Polygon.Riesz
