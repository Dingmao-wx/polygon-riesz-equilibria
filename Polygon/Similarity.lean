import Polygon

/-! The result for arbitrary placements, scales and common positive charge factors. -/
noncomputable section
open Real Set
namespace Polygon

/-- Coulomb field for the first n source positions in V, with common multiplier k. -/
def placedField (n : ℕ) (V : ℕ → Point) (k : ℝ) (p : Point) : Point :=
  ∑ j ∈ Finset.range n, (k / (√(distSq p (V j)))^3 : ℝ) • (p - V j)

def PlacedZeroAt (n : ℕ) (V : ℕ → Point) (k : ℝ) (p : Point) : Prop :=
  (∀ j < n, p ≠ V j) ∧ placedField n V k p = 0

def placedZeros (n : ℕ) (V : ℕ → Point) (k : ℝ) : Set Point :=
  {p | PlacedZeroAt n V k p}

private theorem translated_distSq (z p q : Point) : distSq (z + p) (z + q) = distSq p q := by
  simp [distSq]

/-- Under the similarity, the vector field transforms with one linear
    factor and three inverse factors of the length scale. -/
theorem placed_field_eq (n : ℕ) (V : ℕ → Point) (k : ℝ) (z : Point)
    (A : Point ≃ₗ[ℝ] Point) (a : ℝ) (ha : 0 < a)
    (hA : ∀ p q, distSq (A p) (A q) = a^2 * distSq p q)
    (hV : ∀ j < n, V j = z + A (vertex n j)) (p : Point) :
    placedField n V k (z + A p) = (k / a^3) • A (field n p) := by
  unfold placedField field
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [hV j (Finset.mem_range.mp hj), translated_distSq, hA, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ha.le, mul_pow, add_sub_add_left_eq_sub, map_smul, map_sub, smul_smul]
  rw [div_mul_div_comm, mul_one]

private theorem placed_midpoint (z : Point) (A : Point ≃ₗ[ℝ] Point) (p q : Point) :
    (1/2 : ℝ) • (z + A p + (z + A q)) = z + A ((1/2 : ℝ) • (p + q)) := by
  rw [add_add_add_comm, smul_add, map_smul, map_add, ← two_smul ℝ z, smul_smul]
  norm_num

private theorem placed_segment (z : Point) (A : Point ≃ₗ[ℝ] Point) (x p : Point) :
    z + A p ∈ openSegment ℝ z (z + A x) ↔
      p ∈ openSegment ℝ (0 : Point) x := by
  have h (s t : ℝ) (hst : s + t = 1) :
      s • z + t • (z + A x) = z + A (s • (0:Point) + t • x) := by
    rw [smul_add, ← add_assoc, ← add_smul, hst, one_smul, smul_zero, zero_add, map_smul]
  constructor
  · rintro ⟨s, t, hs, ht, hst, he⟩
    rw [h s t hst] at he
    exact ⟨s, t, hs, ht, hst, A.injective (add_left_cancel he)⟩
  · rintro ⟨s, t, hs, ht, hst, he⟩
    exact ⟨s, t, hs, ht, hst, by rw [h s t hst, he]⟩

/-- For any translated linear similarity of the standard polygon and
    any common positive multiplier, the zero set is its exact image.
    It consists of the center and one point on each open apothem. -/
theorem placed_polygon (n : ℕ) (hn : 3 ≤ n) (V : ℕ → Point) (k : ℝ) (hk : 0 < k)
    (z : Point) (A : Point ≃ₗ[ℝ] Point) (a : ℝ) (ha : 0 < a)
    (hA : ∀ p q, distSq (A p) (A q) = a^2 * distSq p q)
    (hV : ∀ j < n, V j = z + A (vertex n j)) :
    placedZeros n V k = (fun p => z + A p) '' zeros n ∧
    PlacedZeroAt n V k z ∧ (placedZeros n V k).Finite ∧
    (placedZeros n V k).ncard = n + 1 ∧
    (∀ j < n, ∃! p : Point, p ∈ openSegment ℝ z
      ((1/2 : ℝ) • (V j + V ((j+1)%n))) ∧ PlacedZeroAt n V k p) ∧
    (∀ p : Point, PlacedZeroAt n V k p → p = z ∨ ∃ j < n, p ∈ openSegment ℝ z
      ((1/2 : ℝ) • (V j + V ((j+1)%n)))) := by
  let f (p : Point) := z + A p
  have hi : Function.Injective f := fun _ _ h => A.injective (add_left_cancel h)
  have hs : Function.Surjective f := by
    intro p
    refine ⟨A.symm (p - z), ?_⟩
    simp [f]
  have hzero (p : Point) : PlacedZeroAt n V k (f p) ↔ ZeroAt n p := by
    have hne : k / a^3 ≠ 0 := (div_pos hk (pow_pos ha _)).ne'
    unfold PlacedZeroAt ZeroAt f
    rw [placed_field_eq n V k z A a ha hA hV, smul_eq_zero, or_iff_right hne, map_eq_zero_iff A A.injective]
    apply and_congr_left'
    refine forall_congr' (fun j => forall_congr' (fun hj => ?_))
    rw [hV j hj, ne_eq, add_right_inj, A.injective.eq_iff]
  have hset : placedZeros n V k = f '' zeros n := by
    ext q
    obtain ⟨p, rfl⟩ := hs q
    constructor
    · exact fun hp => ⟨p, (hzero p).mp hp, rfl⟩
    · rintro ⟨s, hs', he⟩
      obtain rfl := hi he
      exact (hzero _).mpr hs'
  have hseg (j : ℕ) (hj : j < n) (p : Point) :
      f p ∈ openSegment ℝ z ((1/2 : ℝ) • (V j + V ((j+1)%n))) ↔
      p ∈ openSegment ℝ (0 : Point) ((1/2 : ℝ) • (vertex n j + vertex n ((j+1)%n))) := by
    rw [hV j hj, hV _ (Nat.mod_lt _ (by omega)), placed_midpoint]
    exact placed_segment z A _ p
  obtain ⟨ho, hf, hc, he, hclass⟩ := coulomb_polygon n hn
  refine ⟨hset, ?_, hset.symm ▸ hf.image f, ?_, ?_, ?_⟩
  · simpa [f] using (hzero 0).mpr ho
  · rw [hset, ncard_image_of_injOn hi.injOn, hc]
  · intro j hj
    obtain ⟨p, ⟨hp, hz⟩, hup⟩ := he j hj
    refine ⟨f p, ⟨(hseg j hj p).mpr hp, (hzero p).mpr hz⟩, ?_⟩
    intro q hq
    obtain ⟨s, rfl⟩ := hs q
    exact congrArg f (hup s ⟨(hseg j hj s).mp hq.1, (hzero s).mp hq.2⟩)
  · intro q hq
    obtain ⟨p, rfl⟩ := hs q
    rcases hclass p ((hzero p).mp hq) with rfl | ⟨j, hj, hp⟩
    · exact Or.inl (by simp [f])
    · exact Or.inr ⟨j, hj, (hseg j hj p).mpr hp⟩

end Polygon
#print axioms Polygon.placed_polygon
