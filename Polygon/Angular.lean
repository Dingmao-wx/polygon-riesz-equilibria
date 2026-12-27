import Polygon.PoissonSign
import Polygon.Moments

noncomputable section
open Real Finset MeasureTheory

namespace Polygon

/-- Integrating the angular part of the rational resolvent preserves its
    strict sign away from the symmetry rays. -/
theorem angular_zero_iff {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    angular n θ r = 0 ↔ sin (n*θ) = 0 := by
  have hd (j : ℕ) : 0 < D n θ r j := by
    have hj : c n θ j ≤ 1 := cos_le_one _
    unfold D
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  let f (j : ℕ) (t : ℝ) := sin (θ - angle n j) * (1 / (D n θ r j + t^2)^2)
  let S (t : ℝ) := ∑ j ∈ range n, f j t
  have hf : ∀ j ∈ range n, Integrable (f j) :=
    fun j _ => (mom2_int (hd j)).const_mul _
  have hi : (∫ t : ℝ, S t) = π / 2 * angular n θ r := by
    unfold S angular
    rw [integral_finset_sum _ hf, Finset.mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    unfold f
    rw [integral_const_mul, mom2 (hd j)]
    have h := hd j
    field_simp
    ring
  have hs (t : ℝ) : ∃ k : ℝ, 0 < k ∧ S t = k * sin (n*θ) := by
    let x := (1 + r^2 + t^2) / (2*r)
    have hx : 1 < x := by
      unfold x
      rw [lt_div_iff₀ (by positivity : 0 < 2*r)]
      nlinarith [sq_pos_of_pos (sub_pos.mpr hr1), sq_nonneg t]
    obtain ⟨k, hk, he⟩ := g_sin_sign hn θ hx
    refine ⟨(2*r)⁻¹^2 * k, by positivity, ?_⟩
    rw [mul_assoc, ← he, Finset.mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    have heq : D n θ r j + t^2 = 2*r * (x - c n θ j) := by
      unfold D x
      field_simp
      ring
    unfold f
    rw [heq, mul_pow, div_eq_mul_inv, mul_inv_rev, inv_pow, div_eq_mul_inv]
    ring
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    have hp (t : ℝ) : 0 < sin (n*θ) * S t := by
      obtain ⟨k, hk, he⟩ := hs t
      rw [he, mul_left_comm, ← sq]
      exact mul_pos hk (sq_pos_of_ne_zero hne)
    have hsupp : Function.support (fun t => sin (n*θ) * S t) = Set.univ := by
      ext t
      exact iff_of_true (hp t).ne' (Set.mem_univ _)
    have hint : Integrable S := integrable_finset_sum _ hf
    have hpos : 0 < ∫ t : ℝ, sin (n*θ) * S t := by
      rw [integral_pos_iff_support_of_nonneg (fun t => (hp t).le) (hint.const_mul _),
          hsupp]
      simp
    rw [integral_const_mul, hi, h, mul_zero, mul_zero] at hpos
    exact lt_irrefl _ hpos
  · intro h
    have he : S = fun _ => 0 := by
      funext t
      obtain ⟨k, _, hk⟩ := hs t
      rw [hk, h, mul_zero]
    rw [he, integral_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (by positivity)

end Polygon
