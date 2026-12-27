import Polygon.Poisson
import Polygon.GRadial
import Mathlib.FieldTheory.KummerExtension

noncomputable section
open Real Finset Filter Topology
namespace Polygon

/-- The convergent series in (2.5), indexed from k = 1. -/
theorem poisson_series {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) {u : ℝ} (hu : 0 < u) :
    let a := fun k : ℕ => exp (-((k+1:ℕ):ℝ)*(n*u)) * cos (((k+1:ℕ):ℝ)*(n*θ))
    Summable (fun k => |a k|) ∧
    g n θ (cosh u) = (n:ℝ) / sinh u * (1 + 2 * ∑' k, a k) := by
  let z := Z (n*u) (n*θ)
  have hnu : 0 < (n:ℝ)*u := by positivity
  have hz : 1 < ‖z‖ := by unfold z; rw [Z_norm]; exact one_lt_exp_iff.mpr hnu
  have hne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h,norm_one] at hz; exact lt_irrefl _ hz)
  have hgeom := hasSum_geometric_of_norm_lt_one
    (show ‖z⁻¹‖ < 1 by rw [norm_inv];exact inv_lt_one_of_one_lt₀ hz)
  have hs : HasSum (fun k : ℕ => (z⁻¹)^(k+1)) (1/(z-1)) := by
    have h := (hasSum_nat_add_iff' 1).mpr hgeom
    simp only [sum_range_one,pow_zero] at h
    have he : (1-z⁻¹)⁻¹ - 1 = 1/(z-1) := by
      rw [show 1-z⁻¹ = (z-1)/z by field_simp,inv_div]
      field_simp
    rwa [he] at h
  have hterm (m : ℕ) : ((z⁻¹)^m).re = exp (-(m:ℝ)*(n*u)) * cos ((m:ℝ)*(n*θ)) := by
    have hzinv : z⁻¹ = Z (-(n*u)) (-(n*θ)) := by
      unfold z Z
      rw [← Complex.exp_neg]
      push_cast
      congr 1
      ring
    rw [hzinv,Z_pow,Z_real,mul_neg,mul_neg,cos_neg,neg_mul]
  have h := Complex.hasSum_re hs
  simp_rw [hterm] at h
  refine ⟨h.summable.abs,?_⟩
  dsimp only
  rw [h.tsum_eq,g_formula hn _ _ hu]
  have he := P_real (n*u) (n*θ) hnu
  simp only [P,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero] at he
  change _ = (n:ℝ) / sinh u * (1+2*(1/(Z (n*u) (n*θ)-1)).re)
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Factorization of the squared distances on a vertex ray. -/
theorem vertex_product {n : ℕ} (hn : 3 ≤ n) (r : ℝ) :
    ∏ j ∈ range n, D n 0 r j = (1-r^n)^2 := by
  have hn0 : 0 < n := by omega
  let w := Complex.exp (2 * π * Complex.I / n)
  have hw : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have he := congrArg (Polynomial.eval (r:ℂ)) (X_pow_sub_C_eq_prod hw hn0 (one_pow n))
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_prod,mul_one] at he
  have h := congrArg Complex.normSq he
  rw [map_prod, ← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.normSq_ofReal] at h
  have hj (j : ℕ) : Complex.normSq ((r:ℂ) - w^j) = D n 0 r j := by
    have hwj : w^j = Complex.exp (↑(angle n j) * Complex.I) := by
      unfold w angle
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [hwj,Complex.normSq_sub,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq]
    simp [Complex.norm_exp,Complex.exp_re,Complex.mul_re,D,c]
    ring
  simp_rw [hj] at h
  rw [← h]
  ring

theorem vertex_log_derivative {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∑ j ∈ range n, (c n 0 j-r) / D n 0 r j) = n*r^(n-1)/(1-r^n) := by
  have hd : HasDerivAt (fun s => ∑ j ∈ range n, log (D n 0 s j))
      (∑ j ∈ range n, -2*((c n 0 j-r)/D n 0 r j)) r := by
    apply HasDerivAt.sum
    intro j _
    have h := Riesz.d_strict n 0 (r := r) ⟨by linarith,hr1⟩ j
    have hd' := (((hasDerivAt_id' r).pow 2).const_add 1).sub
      (((hasDerivAt_id' r).const_mul 2).mul_const (c n 0 j))
    convert hd'.log h.ne' using 1
    unfold D
    norm_num
    ring
  have hne : 1-r^n ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr.le hr1 (by omega : n ≠ 0))).ne'
  have h : HasDerivAt (fun s : ℝ => ∑ j ∈ range n, log (D n 0 s j))
      (-2*(n*r^(n-1)/(1-r^n))) r := by
    have hr' : HasDerivAt (fun s : ℝ => 2 * log (1-s^n))
        (-2*(n*r^(n-1)/(1-r^n))) r := by
      convert ((((hasDerivAt_id' r).pow n).const_sub 1).log hne).const_mul 2 using 1
      ring
    refine hr'.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr hr1] with s hs
    have hd' (j : ℕ) (_ : j ∈ range n) : D n 0 s j ≠ 0 :=
      (Riesz.d_strict n 0 (r := s) ⟨by linarith [hs.1],hs.2⟩ j).ne'
    rw [← Real.log_prod (range n) (fun j => D n 0 s j) hd',vertex_product hn,Real.log_pow]
    norm_num
  rw [← mul_sum] at hd
  exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) (hd.unique h)

end Polygon
