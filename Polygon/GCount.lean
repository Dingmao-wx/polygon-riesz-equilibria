import Polygon.GSign
import Polygon.GUnique
import Polygon.GInside
import Polygon.Plane
import Polygon.GProject
import Polygon.GAngular
import Polygon.Segment
import Mathlib.Data.Set.Card

/-! The sharp count for all exponents in (0,1], stated for the
Riesz force field. Riesz.lean identifies its zeros with critical points. -/
noncomputable section
open Real Set
namespace Polygon.Riesz

/-- Unconditional radial existence and uniqueness on the first spoke. -/
theorem one_radius {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ r < apothem n ∧ radial b n (π/n) r = 0 ∧
      ∀ s : ℝ, 0 < s → s < 1 → radial b n (π/n) s = 0 → s = r :=
  radial_unique hb hn (W_diff b n) (W_sign hb hb1 hn)

theorem on_mid_ray {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n) (j : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ZeroAt b n (ray (mid n j) s) ↔ radial b n (π/n) s = 0 := by
  rw [ray_zero_iff b n _ hs hs1, angular_zero_iff hb hb1 hn _ hs hs1, and_iff_left (mid_sin hn)]
  rw [mid, radial_period b hn]

/-- Exact description of the zero set. -/
theorem zero_set {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ r < apothem n ∧
      zeros b n = insert 0 ((fun j => ray (mid n j) r) '' (↑(Finset.range n) : Set ℕ)) := by
  obtain ⟨r, hr, ha, hz, huniq⟩ := one_radius hb hb1 hn
  have hr1 : r < 1 := ha.trans_le (cos_le_one _)
  refine ⟨r, hr, ha, ?_⟩
  ext p
  change ZeroAt b n p ↔ _
  constructor
  · intro hp
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    obtain ⟨hzp, hrp⟩ := inside b hn hp
    obtain ⟨hpos, θ, hl, hu, he⟩ := plane_ray hzp hp0
    have hfield := (ray_zero_iff b n θ hpos hrp).mp (he ▸ hp : ZeroAt b n (ray θ (radius p)))
    have hs := (angular_zero_iff hb hb1 hn θ hpos hrp).mp hfield.2
    rcases classify hn hl hu hs with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
    · have h := radial_period b hn 0 (radius p) j
      rw [zero_add] at h
      exact False.elim ((vertex_pos hb hn hpos hrp).ne' (h.symm.trans hfield.1))
    · have h := hfield.1
      rw [mid, radial_period b hn] at h
      have hh := huniq _ hpos hrp h
      rw [hh] at he
      exact Or.inr ⟨j, Finset.mem_range.mpr hj, he.symm⟩
  · rintro (rfl | ⟨j, _, rfl⟩)
    · exact origin b hn
    · exact (on_mid_ray hb hb1 hn j hr hr1).mpr hz

/-- Different edges contribute distinct points. -/
theorem count {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n) :
    (zeros b n).Finite ∧ (zeros b n).ncard = n + 1 := by
  obtain ⟨r, hr, _, h⟩ := zero_set hb hb1 hn
  let f (j : ℕ) := ray (mid n j) r
  have hinj : InjOn f (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj he
    apply mid_inj hn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    · exact mul_left_cancel₀ hr.ne' (congrArg Prod.fst he)
    · exact mul_left_cancel₀ hr.ne' (congrArg (fun p : Point => p.2.1) he)
  have hne : (0 : Point) ∉ f '' (↑(Finset.range n) : Set ℕ) := by
    rintro ⟨i, _, hi⟩
    have ht := congrArg radius hi
    rw [show f i = ray (mid n i) r by rfl, radius_ray _ hr.le] at ht
    exact hr.ne' (ht.trans (by simp [radius]))
  have hf := (Finset.finite_toSet (Finset.range n)).image f
  rw [h]
  refine ⟨hf.insert _, ?_⟩
  rw [ncard_insert_of_not_mem hne hf, ncard_image_of_injOn hinj, ncard_coe_Finset,
    Finset.card_range]

theorem one_per_edge {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    ∃! p : Point, p ∈ openSegment ℝ (0 : Point)
      ((1/2 : ℝ) • (vertex n j + vertex n ((j+1)%n))) ∧ ZeroAt b n p := by
  rw [← spoke_segment hn]
  obtain ⟨r, hr, ha, hz, huniq⟩ := one_radius hb hb1 hn
  have hr1 : r < 1 := ha.trans_le (cos_le_one _)
  refine ⟨ray (mid n j) r, ⟨⟨r, hr, ha, rfl⟩, (on_mid_ray hb hb1 hn j hr hr1).mpr hz⟩, ?_⟩
  rintro p ⟨⟨s, hs, hsa, rfl⟩, hp⟩
  have hs1 : s < 1 := hsa.trans_le (cos_le_one _)
  exact congrArg (ray (mid n j)) (huniq s hs hs1 ((on_mid_ray hb hb1 hn j hs hs1).mp hp))

/-- The Riesz force field theorem. -/
theorem field_theorem {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (n : ℕ) (hn : 3 ≤ n) :
    ZeroAt b n 0 ∧ (zeros b n).Finite ∧ (zeros b n).ncard = n + 1 ∧
      (∀ j < n, ∃! p : Point, p ∈ openSegment ℝ (0 : Point)
        ((1/2 : ℝ) • (vertex n j + vertex n ((j+1)%n))) ∧ ZeroAt b n p) ∧
      (∀ p : Point, ZeroAt b n p → p = 0 ∨ ∃ j < n, p ∈ openSegment ℝ (0 : Point)
        ((1/2 : ℝ) • (vertex n j + vertex n ((j+1)%n)))) := by
  obtain ⟨hf, hc⟩ := count hb hb1 hn
  refine ⟨origin b hn, hf, hc, fun j _ => one_per_edge hb hb1 hn j, ?_⟩
  obtain ⟨r, hr, ha, hz⟩ := zero_set hb hb1 hn
  intro p hp
  have hm : p ∈ zeros b n := hp
  rw [hz] at hm
  rcases hm with h | ⟨j, hj, rfl⟩
  · exact Or.inl h
  · refine Or.inr ⟨j, Finset.mem_range.mp hj, ?_⟩
    rw [← spoke_segment hn]
    exact ⟨r, hr, ha, rfl⟩

end Polygon.Riesz
