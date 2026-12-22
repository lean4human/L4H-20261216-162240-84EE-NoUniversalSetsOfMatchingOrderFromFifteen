import Geometry84EE.AffineQuartet
import Geometry84EE.OuterTriangle

namespace StackedFamily

open QuartetGeometry

/-- Move one vertex of the outer triangle outward, leaving the opposite side fixed. -/
noncomputable def newApex (a b c : Pt45) : Pt45 :=
  (2 : ℝ) • a - (1 / 2 : ℝ) • (b + c)

theorem newApex_orientations (a b c x : Pt45) :
    orient (newApex a b c) b x = 2 * orient a b x + (1 / 2) * orient b c x ∧
    orient c (newApex a b c) x = 2 * orient c a x + (1 / 2) * orient b c x ∧
    orient a b (newApex a b c) = -(1 / 2) * orient a b c ∧
    orient c a (newApex a b c) = -(1 / 2) * orient a b c ∧
    orient b c (newApex a b c) = 2 * orient a b c := by
  unfold newApex orient
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- All old points in the triangle other than the fixed-side endpoints
lie strictly inside the enlarged triangle. -/
theorem oriented_inside_newApex {a b c x : Pt45}
    (ab : 0 ≤ orient a b c * orient a b x)
    (bc : 0 < orient a b c * orient b c x)
    (ca : 0 ≤ orient a b c * orient c a x) :
    0 < orient (newApex a b c) b c * orient (newApex a b c) b x ∧
    0 < orient b c (newApex a b c) * orient b c x ∧
    0 < orient c (newApex a b c) b * orient c (newApex a b c) x := by
  have h := newApex_orientations a b c x
  have hroot₁ := (orient_rotate (newApex a b c) b c).symm.trans h.2.2.2.2
  have hroot₃ := (orient_rotate c (newApex a b c) b).symm.trans hroot₁
  simp only [hroot₁, hroot₃, h.1, h.2.1, h.2.2.2.2]
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- A segment from a strict opposite half-plane to a point on its boundary
can intersect an interior-side segment only at that boundary endpoint. -/
theorem external_segment_meets_only_endpoint {a b v w r s z : Pt45} (sign : ℝ)
    (opposite : sign * orient a b v < 0) (boundary : orient a b w = 0)
    (interiorR : 0 ≤ sign * orient a b r) (interiorS : 0 ≤ sign * orient a b s)
    (hnew : z ∈ segment ℝ v w) (hold : z ∈ segment ℝ r s) : z = w := by
  rw [segment_eq_image] at hnew hold
  obtain ⟨t, ht, tz⟩ := hnew
  obtain ⟨u, hu, uz⟩ := hold
  have oldSide : 0 ≤ sign * orient a b z := by
    rw [← uz, orient_interpolate]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) interiorR, mul_nonneg hu.1 interiorS]
  have ht1 : t = 1 := by
    by_contra hn
    have hpos : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht.2 hn)
    rw [← tz, orient_interpolate, boundary, mul_zero, add_zero] at oldSide
    nlinarith [mul_neg_of_pos_of_neg hpos opposite]
  simpa [ht1] using tz.symm

end StackedFamily
