import Geometry84EE.TriangleInterior
import Geometry84EE.InteriorFaceStep

namespace StackedFamily

open QuartetGeometry

theorem triangleInterior_cycle (a b c : Pt45) :
    triangleInterior b c a = triangleInterior a b c := by
  ext x
  change (0 < orient b c a * orient b c x ∧ 0 < orient b c a * orient c a x ∧
    0 < orient b c a * orient a b x) ↔
    (0 < orient a b c * orient a b x ∧ 0 < orient a b c * orient b c x ∧
    0 < orient a b c * orient c a x)
  rw [orient_rotate a b c]
  tauto

theorem triangleCenter_cycle (a b c : Pt45) : triangleCenter b c a = triangleCenter a b c := by
  unfold triangleCenter
  congr 1
  abel

theorem triangleCenter_orient (a b c : Pt45) :
    orient a b (triangleCenter a b c) = orient a b c / 3 := by
  unfold triangleCenter orient
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

private theorem triangleCenter_side_relations (a b c x : Pt45) :
    orient b (triangleCenter a b c) x = (orient b c x - orient a b x) / 3 ∧
    orient (triangleCenter a b c) a x = (orient c a x - orient a b x) / 3 := by
  unfold triangleCenter orient
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  constructor <;> ring

theorem child_triangleInterior_subset (a b c : Pt45) :
    triangleInterior a b (triangleCenter a b c) ⊆ triangleInterior a b c := by
  intro x hx
  let v := triangleCenter a b c
  let s := orient a b c
  change (0 < orient a b v * orient a b x ∧ 0 < orient a b v * orient b v x ∧
    0 < orient a b v * orient v a x) at hx
  change 0 < s * orient a b x ∧ 0 < s * orient b c x ∧ 0 < s * orient c a x
  have he := triangleCenter_orient a b c
  have hr := triangleCenter_side_relations a b c x
  change orient a b v = s / 3 at he
  change orient b v x = (orient b c x - orient a b x) / 3 ∧
    orient v a x = (orient c a x - orient a b x) / 3 at hr
  rw [he, hr.1, hr.2] at hx
  obtain ⟨h₁,h₂,h₃⟩ := hx
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem child_triangleInteriors_disjoint (a b c : Pt45) :
    Disjoint (triangleInterior a b (triangleCenter a b c))
      (triangleInterior b c (triangleCenter a b c)) := by
  let v := triangleCenter a b c
  have ht₁ : orient a b v = orient a b c / 3 := triangleCenter_orient a b c
  have ht₂ : orient b c v = orient a b c / 3 := by
    rw [show v = triangleCenter b c a from (triangleCenter_cycle a b c).symm,
      triangleCenter_orient, orient_rotate a b c]
  apply Set.disjoint_left.mpr
  intro x h₁ h₂
  have hx₁ : 0 < orient a b v * orient b v x := h₁.2.1
  have hx₂ : 0 < orient b c v * orient v b x := h₂.2.2
  rw [ht₁] at hx₁
  rw [ht₂, orient_swap b v x, mul_neg] at hx₂
  linarith

theorem child_triangleInterior_avoids_spoke (a b c w : Pt45)
    (hw : w = a ∨ w = b ∨ w = c) :
    Disjoint (segment ℝ (triangleCenter a b c) w)
      (triangleInterior a b (triangleCenter a b c)) := by
  let v := triangleCenter a b c
  apply Set.disjoint_left.mpr
  intro x hx hi
  change x ∈ segment ℝ v w at hx
  have ht : orient a b v = orient a b c / 3 := triangleCenter_orient a b c
  have sideB : 0 < orient a b v * orient b v x := hi.2.1
  have sideA : 0 < orient a b v * orient v a x := hi.2.2
  rcases hw with rfl | hwb | hwc
  · rw [orient_segment_zero hx, mul_zero] at sideA
    exact (lt_irrefl 0) sideA
  · subst w
    rw [segment_symm] at hx
    rw [orient_segment_zero hx, mul_zero] at sideB
    exact (lt_irrefl 0) sideB
  · subst w
    have hvc : orient b v c = -(orient a b c / 3) := by
      rw [(triangleCenter_side_relations a b c c).1]
      have hzero : orient b c c = 0 := by unfold orient; ring
      rw [hzero]
      ring
    have hvv : orient b v v = 0 := by unfold orient; ring
    rw [segment_eq_image] at hx
    obtain ⟨t, htseg, rfl⟩ := hx
    rw [orient_interpolate, hvv, mul_zero, zero_add, hvc, ht] at sideB
    have hn : (orient a b c / 3) * (orient a b c / 3) ≥ 0 := mul_self_nonneg _
    nlinarith [mul_nonneg htseg.1 hn]

theorem child_nondegenerate {a b c : Pt45} (hn : orient a b c ≠ 0) :
    orient a b (triangleCenter a b c) ≠ 0 :=
  triangleCenter_orient a b c ▸ div_ne_zero hn (by norm_num)

end StackedFamily
