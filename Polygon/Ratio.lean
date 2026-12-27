import Polygon.Base
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination

/-! Monotonicity of a quotient of hyperbolic functions, without using series.
Differentiate the quotient in u, then prove positivity of the numerator by
taking two derivatives in n, starting at n = 2. -/
noncomputable section
open Real Set
namespace Polygon

private lemma rise {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (h : ∀ x, HasDerivAt f (g x) x)
    (hp : ∀ x, a < x → 0 < g x) : f a < f b := by
  have hh : StrictMonoOn f (Ici a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x _ => (h x).continuousAt.continuousWithinAt
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(h x).deriv]
    exact hp x hx
  exact hh (left_mem_Ici) (mem_Ici.mpr hab.le) hab

private lemma sc_gt {x : ℝ} (hx : 0 < x) : x < sinh x * cosh x := by
  have h := self_lt_sinh_iff.mpr (show 0 < 2*x by positivity)
  rw [sinh_two_mul] at h
  linarith

private lemma xc_gt {x : ℝ} (hx : 0 < x) : sinh x < x * cosh x := by
  have h := rise (f := fun y => y * cosh y - sinh y) (g := fun y => y * sinh y) hx
    (by
      intro y
      convert (((hasDerivAt_id' y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)) using 1
      ring)
    (by intro y hy; positivity)
  simpa using h

lemma ratio_coth_mono :
    StrictMonoOn (fun x : ℝ => x * cosh x / sinh x) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :=
    ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).div (hasDerivAt_sinh x)
      (sinh_pos_iff.mpr hx).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Ioi, mem_Ioi] at hx
  rw [(hd x hx).deriv]
  apply div_pos _ (by positivity)
  have h : (1 * cosh x + x * sinh x) * sinh x - x * cosh x * cosh x =
      sinh x * cosh x - x := by
    linear_combination -x * cosh_sq_sub_sinh_sq x
  rw [h]
  exact sub_pos.mpr (sc_gt hx)

private def J (x : ℝ) := sinh x * (x + sinh x * cosh x) - 2*x^2*cosh x
private def J1 (x : ℝ) := 3*sinh x - 3*x*cosh x + 3*sinh x^3 - 2*x^2*sinh x
private def J2 (x : ℝ) := 9*sinh x^2*cosh x - 7*x*sinh x - 2*x^2*cosh x

private lemma J1_deriv (x : ℝ) : HasDerivAt J1 (J2 x) x := by
  have a := hasDerivAt_sinh x
  have b := hasDerivAt_cosh x
  have c := hasDerivAt_id' x
  unfold J1 J2
  convert ((((a.const_mul 3).sub ((c.const_mul 3).mul b)).add
    ((a.pow 3).const_mul 3)).sub (((c.pow 2).const_mul 2).mul a)) using 1
  ring

private lemma J_deriv (x : ℝ) : HasDerivAt J (J1 x) x := by
  have a := hasDerivAt_sinh x
  have b := hasDerivAt_cosh x
  have c := hasDerivAt_id' x
  unfold J J1
  convert ((a.mul (c.add (a.mul b))).sub (((c.pow 2).const_mul 2).mul b)) using 1
  linear_combination -2 * sinh x * cosh_sq_sub_sinh_sq x

private lemma J_pos {x : ℝ} (hx : 0 < x) : 0 < J x := by
  have h : ∀ y : ℝ, 0 < y → 0 < J2 y := by
    intro y hy
    have hs : 0 < sinh y := by positivity
    have h₁ := mul_pos hs (sub_pos.mpr (sc_gt hy))
    have h₂ := mul_pos (mul_pos (sub_pos.mpr (self_lt_sinh_iff.mpr hy))
      (show 0 < sinh y + y by positivity)) (cosh_pos y)
    unfold J2
    linarith only [h₁, h₂]
  have h1 : ∀ y : ℝ, 0 < y → 0 < J1 y := by
    intro y hy
    have hh := rise hy J1_deriv h
    rwa [show J1 0 = 0 by simp [J1]] at hh
  have hh := rise hx J_deriv h1
  rwa [show J 0 = 0 by simp [J]] at hh

private def B (u n : ℝ) :=
  n*u*sinh u*cosh (n*u) + n*sinh u*(u + sinh u*cosh u) -
    (sinh u + 2*u*cosh u)*sinh (n*u)
private def B1 (u n : ℝ) :=
  n*u^2*sinh u*sinh (n*u) + sinh u*(u + sinh u*cosh u) -
    2*u^2*cosh u*cosh (n*u)
private def B2 (u n : ℝ) :=
  u^2 * (sinh u*sinh (n*u) + n*u*sinh u*cosh (n*u) - 2*u*cosh u*sinh (n*u))

private lemma B_deriv (u n : ℝ) : HasDerivAt (B u) (B1 u n) n := by
  have a := hasDerivAt_id' n
  have b := a.mul_const u
  unfold B B1
  convert ((((b.mul_const (sinh u)).mul b.cosh).add
    ((a.mul_const (sinh u)).mul_const (u + sinh u*cosh u))).sub
      (b.sinh.const_mul (sinh u + 2*u*cosh u))) using 1
  ring

private lemma B1_deriv (u n : ℝ) : HasDerivAt (B1 u) (B2 u n) n := by
  have a := hasDerivAt_id' n
  have b := a.mul_const u
  unfold B1 B2
  convert (((((a.mul_const (u^2)).mul_const (sinh u)).mul b.sinh).add_const
    (sinh u*(u+sinh u*cosh u))).sub (b.cosh.const_mul (2*u^2*cosh u))) using 1
  ring

private lemma B_two (u : ℝ) : B u 2 = 0 := by
  unfold B
  rw [cosh_two_mul, sinh_two_mul]
  linear_combination -2*u*sinh u*cosh_sq_sub_sinh_sq u

private lemma B1_two (u : ℝ) : B1 u 2 = J u := by
  unfold B1 J
  rw [cosh_two_mul, sinh_two_mul]
  linear_combination -2*u^2*cosh u*cosh_sq_sub_sinh_sq u

private lemma B2_pos {u n : ℝ} (hu : 0 < u) (hn : 2 < n) : 0 < B2 u n := by
  have hn0 : 0 < n := by linarith
  have hs : 0 < sinh u := by positivity
  have ht : 0 < sinh (2*u) := by positivity
  have hn' : 0 < sinh (n*u) := by positivity
  have hc := ratio_coth_mono (mem_Ioi.mpr (show 0 < 2*u by positivity))
    (mem_Ioi.mpr (show 0 < n*u by positivity)) (mul_lt_mul_of_pos_right hn hu)
  have h := mul_lt_mul_of_pos_left ((div_lt_div_iff₀ ht hn').mp hc) hs
  have h' : 0 < sinh u*sinh (2*u) + 2*u*sinh u*cosh (2*u) - 2*u*cosh u*sinh (2*u) := by
    rw [sinh_two_mul, cosh_two_mul]
    have heq : sinh u * (2 * sinh u * cosh u) +
        2*u*sinh u*(cosh u^2+sinh u^2) - 2*u*cosh u*(2*sinh u*cosh u) =
        2*sinh u*(sinh u*cosh u-u) := by
      linear_combination -2*u*sinh u*cosh_sq_sub_sinh_sq u
    rw [heq]
    exact mul_pos (by positivity) (sub_pos.mpr (sc_gt hu))
  unfold B2
  apply mul_pos (by positivity)
  apply pos_of_mul_pos_left _ ht.le
  linarith only [h, mul_pos h' hn']

private lemma B_pos {u n : ℝ} (hu : 0 < u) (hn : 2 < n) : 0 < B u n := by
  have hh : ∀ m : ℝ, 2 < m → 0 < B1 u m := by
    intro m hm
    have hl := rise hm (B1_deriv u) (fun _ h => B2_pos hu h)
    rw [B1_two] at hl
    exact (J_pos hu).trans hl
  have hl := rise hn (B_deriv u) hh
  rwa [B_two] at hl

theorem ratio_pos {n u : ℝ} (hn : 2 < n) (hu : 0 < u) :
    0 < (sinh (n*u) - (n/2)*sinh (2*u))/(u*sinh u^2) := by
  apply div_pos _ (by positivity)
  have h := rise (f := fun m => sinh (m*u) - (m/2)*sinh (2*u))
      (g := fun m => u*cosh (m*u) - sinh (2*u)/2) hn
    (by
      intro m
      have a := hasDerivAt_id' m
      convert (a.mul_const u).sinh.sub ((a.div_const 2).mul_const (sinh (2*u))) using 1
      ring)
    (by
      intro m hm
      have h₁ := xc_gt (show 0 < 2*u by positivity)
      have h₂ := cosh_strictMonoOn (mem_Ici.mpr (show 0 ≤ 2*u by positivity))
        (mem_Ici.mpr (show 0 ≤ m*u by have : 0 < m := by linarith
                                      positivity)) (mul_lt_mul_of_pos_right hm hu)
      linarith only [h₁, mul_lt_mul_of_pos_left h₂ hu])
  simp only [div_self (two_ne_zero' ℝ), one_mul, sub_self] at h
  exact h

theorem ratio_strictMonoOn {n : ℝ} (hn : 2 < n) :
    StrictMonoOn (fun u : ℝ => (sinh (n*u) - (n/2)*sinh (2*u))/(u*sinh u^2)) (Set.Ioi 0) := by
  have hd (u : ℝ) (hu : 0 < u) :=
    let a := hasDerivAt_id' u
    (((a.const_mul n).sinh.sub ((a.const_mul 2).sinh.const_mul (n/2))).div
      (a.mul ((hasDerivAt_sinh u).pow 2)) (by positivity : u*sinh u^2 ≠ 0))
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  intro u hu
  rw [interior_Ioi, mem_Ioi] at hu
  rw [(hd u hu).deriv]
  apply div_pos _ (by positivity)
  convert mul_pos (sinh_pos_iff.mpr hu) (B_pos hu hn) using 1
  unfold B
  rw [sinh_two_mul, cosh_two_mul]
  linear_combination n*u*sinh u^2*cosh_sq_sub_sinh_sq u

end Polygon
