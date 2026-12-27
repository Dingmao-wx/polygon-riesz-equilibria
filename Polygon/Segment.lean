import Polygon.Space
import Polygon.Angles
import Mathlib.Analysis.Convex.Segment

noncomputable section
open Real
namespace Polygon

private theorem vertex_mod_n {n : ℕ} (hn : 3 ≤ n) (i : ℕ) :
    vertex n (i % n) = vertex n i := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hi : ((i % n : ℕ) : ℝ) + (n : ℝ) * ((i / n : ℕ) : ℝ) = i := by
    exact_mod_cast Nat.mod_add_div i n
  have h : angle n i = angle n (i % n) + ((i / n : ℕ) : ℝ) * (2*π) := by
    unfold angle
    rw [← hi]
    field_simp
    ring
  unfold vertex ray
  rw [h, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-- The vector from the center to the midpoint of an edge has length
    equal to the apothem and bisects the vertex angles. -/
theorem edge_midpoint {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (1/2 : ℝ) • (vertex n j + vertex n ((j+1)%n)) = ray (mid n j) (apothem n) := by
  have h₁ : angle n j = mid n j - π/n := by unfold mid; ring
  have h₂ : angle n (j+1) = mid n j + π/n := by
    unfold mid angle
    push_cast
    ring
  rw [vertex_mod_n hn]
  simp only [vertex, ray, apothem, h₁, h₂, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    cos_sub, cos_add, sin_sub, sin_add, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

private theorem smul_ray (θ r s : ℝ) : s • ray θ r = ray θ (s * r) := by
  simp [ray, mul_assoc]

/-- The open segment from the origin to the midpoint of the edge,
    including when the successor wraps to vertex zero. -/
theorem spoke_segment {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    onSpoke n j = openSegment ℝ (0 : Point) ((1/2 : ℝ) • (vertex n j + vertex n ((j+1)%n))) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < apothem n := by
    apply cos_pos_of_mem_Ioo
    constructor
    · exact lt_trans (by linarith [pi_pos] : -(π/2) < 0) (by positivity)
    · exact div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)
  rw [edge_midpoint hn]
  ext p
  constructor
  · rintro ⟨r, hr, hr', rfl⟩
    refine ⟨1 - r / apothem n, r / apothem n,
      sub_pos.mpr ((div_lt_one ha).mpr hr'), div_pos hr ha, by ring, ?_⟩
    rw [smul_zero, zero_add, smul_ray, div_mul_cancel₀ r ha.ne']
  · rintro ⟨a, b, ha', hb, hab, he⟩
    rw [smul_zero, zero_add, smul_ray] at he
    refine ⟨b * apothem n, mul_pos hb ha, ?_, he.symm⟩
    exact mul_lt_of_lt_one_left ha (by linarith)

end Polygon
