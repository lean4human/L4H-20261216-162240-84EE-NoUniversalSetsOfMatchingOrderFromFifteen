import Geometry84EE.OuterInsertion

namespace StackedFamily

open QuartetGeometry

/-- Strict interior described by oriented side tests. -/
def triangleInterior (a b c : Pt45) : Set Pt45 :=
  {x | 0 < orient a b c * orient a b x ∧
       0 < orient a b c * orient b c x ∧
       0 < orient a b c * orient c a x}

/-- An explicit point in the strict interior of a nondegenerate triangle. -/
noncomputable def triangleCenter (a b c : Pt45) : Pt45 :=
  (1 / 3 : ℝ) • (a + b + c)

theorem triangleCenter_mem {a b c : Pt45} (hn : orient a b c ≠ 0) :
    triangleCenter a b c ∈ triangleInterior a b c := by
  have hab : orient a b (triangleCenter a b c) = orient a b c / 3 := by
    unfold triangleCenter orient
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hbc : orient b c (triangleCenter a b c) = orient a b c / 3 := by
    unfold triangleCenter orient
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hca : orient c a (triangleCenter a b c) = orient a b c / 3 := by
    unfold triangleCenter orient
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  change 0 < orient a b c * orient a b (triangleCenter a b c) ∧
    0 < orient a b c * orient b c (triangleCenter a b c) ∧
    0 < orient a b c * orient c a (triangleCenter a b c)
  rw [hab,hbc,hca]
  have h : 0 < orient a b c * (orient a b c / 3) := by
    rw [← mul_div_assoc]
    exact div_pos (mul_self_pos.mpr hn) (by norm_num)
  exact ⟨h,h,h⟩

private theorem side_positive_on_segment {a b v w z : Pt45} (s : ℝ)
    (hv : 0 < s * orient a b v) (hw : 0 ≤ s * orient a b w)
    (hz : z ∈ segment ℝ v w) (hne : z ≠ w) : 0 < s * orient a b z := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have tlt : t < 1 := lt_of_le_of_ne ht.2 (fun eq => hne (by simp [eq]))
  rw [orient_interpolate]
  nlinarith [mul_pos (sub_pos.mpr tlt) hv, mul_nonneg ht.1 hw]

/-- Apart from its boundary endpoint, each segment from an interior point
to a triangle vertex lies strictly inside the triangle. -/
theorem segment_to_corner_mem_interior {a b c v w z : Pt45}
    (hv : v ∈ triangleInterior a b c) (hw : w = a ∨ w = b ∨ w = c)
    (hz : z ∈ segment ℝ v w) (hne : z ≠ w) : z ∈ triangleInterior a b c := by
  have rootA : orient b c a = orient a b c := orient_rotate a b c
  have rootB : orient c a b = orient a b c := (orient_rotate b c a).trans rootA
  have endpoint (u v : Pt45) : orient u v u = 0 ∧ orient u v v = 0 := by
    unfold orient
    constructor <;> ring
  have hc : 0 ≤ orient a b c * orient a b c := mul_self_nonneg _
  have sides : 0 ≤ orient a b c * orient a b w ∧
      0 ≤ orient a b c * orient b c w ∧ 0 ≤ orient a b c * orient c a w := by
    rcases hw with ha | hb | hcw
    · rw [ha]
      simp [(endpoint a b).1, (endpoint c a).2, rootA, hc]
    · rw [hb]
      simp [(endpoint a b).2, (endpoint b c).1, rootB, hc]
    · rw [hcw]
      simp [(endpoint b c).2, (endpoint c a).1,hc]
  exact ⟨side_positive_on_segment _ hv.1 sides.1 hz hne,
    side_positive_on_segment _ hv.2.1 sides.2.1 hz hne,
    side_positive_on_segment _ hv.2.2 sides.2.2 hz hne⟩

end StackedFamily
