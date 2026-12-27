import Polygon.Base
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Complex.BigOperators

noncomputable section
open Real Finset

namespace Polygon

/-- Discrete Fourier cancellation for nonconstant frequencies. -/
private lemma filter_modes {n : ℕ} (hn : 0 < n) (w : ℂ) (hw : IsPrimitiveRoot w n)
    (k : ℕ) (hk : k < n) (hk0 : k ≠ 0) :
    ∑ j ∈ range n, (w ^ j) ^ k = 0 := by
  have hne := ((IsPrimitiveRoot.iff hn).mp hw).2 k (Nat.pos_of_ne_zero hk0) hk
  have hpow : (w ^ k) ^ n = 1 := by
    rw [← pow_mul, mul_comm k, pow_mul, hw.pow_eq_one, one_pow]
  simp_rw [← pow_mul, mul_comm _ k, pow_mul]
  rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- Resolvent sum, via finite geometric series. -/
private lemma resolvent {n : ℕ} (hn : 0 < n) (w : ℂ) (hw : IsPrimitiveRoot w n)
    (z : ℂ) (hz : z ^ n ≠ 1) :
    ∑ j ∈ range n, (1 : ℂ) / (z * w ^ j - 1) = n / (z ^ n - 1) := by
  apply (eq_div_iff (sub_ne_zero.mpr hz)).2
  rw [Finset.sum_mul]
  have hgeom (j : ℕ) : 1 / (z * w ^ j - 1) * (z ^ n - 1) =
      ∑ k ∈ range n, (z * w ^ j) ^ k := by
    have hp : (z * w ^ j) ^ n = z ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, hw.pow_eq_one, one_pow, mul_one]
    have hne : z * w ^ j ≠ 1 := by
      intro h
      rw [h, one_pow] at hp
      exact hz hp.symm
    rw [geom_sum_eq hne, hp]
    ring
  simp_rw [hgeom, mul_pow]
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    rw [← Finset.mul_sum, filter_modes hn w hw k (Finset.mem_range.mp hk) hk0, mul_zero]
  · exact fun h => False.elim (h (Finset.mem_range.mpr hn))

private def P (z : ℂ) := 1 + 2 * (1 / (z - 1))

private lemma filtered_P {n : ℕ} (hn : 0 < n) (w : ℂ) (hw : IsPrimitiveRoot w n)
    (z : ℂ) (hz : z ^ n ≠ 1) :
    ∑ j ∈ range n, P (z * w ^ j) = n * P (z ^ n) := by
  unfold P
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, resolvent hn w hw z hz]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private def Z (u θ : ℝ) := Complex.exp (↑u - ↑θ * Complex.I)

private lemma Z_real (u θ : ℝ) : (Z u θ).re = exp u * cos θ := by
  simp [Z, Complex.exp_re]

private lemma Z_norm (u θ : ℝ) : ‖Z u θ‖ = exp u := by
  simp [Z, Complex.norm_exp]

private lemma norm_Z_sub (u θ : ℝ) :
    Complex.normSq (Z u θ - 1) = 2 * exp u * (cosh u - cos θ) := by
  rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Z_norm]
  simp only [Complex.normSq_one, map_one, mul_one, Z_real, cosh_eq, exp_neg]
  field_simp
  ring

private lemma P_real (u θ : ℝ) (hu : 0 < u) :
    (P (Z u θ)).re = sinh u / (cosh u - cos θ) := by
  have hd : 0 < cosh u - cos θ :=
    sub_pos.mpr ((Real.cos_le_one θ).trans_lt (Real.one_lt_cosh.mpr hu.ne'))
  unfold P
  simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.one_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.div_re, Complex.sub_re, Z_real, norm_Z_sub, zero_mul, zero_div,
    add_zero, sub_zero]
  have he : 0 < exp u := Real.exp_pos _
  field_simp
  rw [cosh_eq, sinh_eq, exp_neg]
  field_simp
  ring

private lemma Z_pow (u θ : ℝ) (n : ℕ) :
    Z u θ ^ n = Z (n*u) (n*θ) := by
  unfold Z
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private lemma Z_shift (u θ : ℝ) (n j : ℕ) :
    Z u θ * Complex.exp (2 * π * Complex.I / n) ^ j = Z u (θ - angle n j) := by
  unfold Z angle
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem g_formula {n : ℕ} (hn : 3 ≤ n) (θ u : ℝ) (hu : 0 < u) :
    g n θ (Real.cosh u) = n * Real.sinh (n*u) / (Real.sinh u * (Real.cosh (n*u) - Real.cos (n*θ))) := by
  have hn0 : 0 < n := by omega
  have hnu : 0 < (n:ℝ)*u := by positivity
  have hne : Z u θ ^ n ≠ 1 := by
    rw [Z_pow]
    intro he
    have h := congrArg (fun z : ℂ => ‖z‖) he
    change ‖Z _ _‖ = ‖(1:ℂ)‖ at h
    rw [Z_norm, norm_one] at h
    exact (Real.one_lt_exp_iff.mpr hnu).ne' h
  have heq := congrArg Complex.re
    (filtered_P hn0 _ (Complex.isPrimitiveRoot_exp n hn0.ne') (Z u θ) hne)
  rw [Complex.re_sum, Z_pow, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero, P_real _ _ hnu] at heq
  simp_rw [Z_shift, P_real _ _ hu] at heq
  have hs : 0 < sinh u := Real.sinh_pos_iff.mpr hu
  apply mul_left_cancel₀ hs.ne'
  calc
    sinh u * g n θ (cosh u) = ∑ j ∈ range n, sinh u / (cosh u - cos (θ - angle n j)) := by
      simp only [g, c, Finset.mul_sum, mul_div_assoc', mul_one]
    _ = _ := by
      rw [heq]
      rw [mul_div_assoc', mul_div_assoc', mul_div_mul_left _ _ hs.ne']

end Polygon
