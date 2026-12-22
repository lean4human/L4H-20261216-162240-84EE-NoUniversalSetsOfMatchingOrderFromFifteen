import Geometry84EE.OuterInsertion
import Geometry84EE.EmptyRegions

namespace StackedFamily

open QuartetGeometry

theorem triangleInterior_swap (a b c : Pt45) :
    triangleInterior b a c = triangleInterior a b c := by
  ext x
  change (0 < orient b a c * orient b a x ∧ 0 < orient b a c * orient a c x ∧
    0 < orient b a c * orient c b x) ↔
    (0 < orient a b c * orient a b x ∧ 0 < orient a b c * orient b c x ∧
    0 < orient a b c * orient c a x)
  rw [orient_swap a b c, orient_swap a b x, orient_swap c a x, orient_swap b c x]
  simp only [neg_mul_neg]
  tauto

theorem apex_child_outside_parent (a b c : Pt45) :
    triangleInterior a b (newApex a b c) ⊆
      {x | orient a b c * orient a b x < 0} := by
  intro x hx
  have h₁ : 0 < orient a b (newApex a b c) * orient a b x := hx.1
  rw [(newApex_orientations a b c x).2.2.1] at h₁
  change orient a b c * orient a b x < 0
  nlinarith

theorem apex_children_disjoint (a b c : Pt45) :
    Disjoint (triangleInterior a b (newApex a b c))
      (triangleInterior c a (newApex a b c)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  let v := newApex a b c
  have hx' : 0 < orient a b v * orient v a x := hx.2.2
  have hy' : 0 < orient c a v * orient a v x := hy.2.1
  obtain ⟨_, _, hab, hca, _⟩ := newApex_orientations a b c x
  change orient a b v = -(1/2) * orient a b c at hab
  change orient c a v = -(1/2) * orient a b c at hca
  rw [hab, orient_swap a v x, mul_neg] at hx'
  rw [hca] at hy'
  linarith

theorem apex_child_avoids_spoke (a b c w : Pt45)
    (hw : w = a ∨ w = b ∨ w = c) :
    Disjoint (segment ℝ (newApex a b c) w) (triangleInterior a b (newApex a b c)) := by
  let v := newApex a b c
  apply Set.disjoint_left.mpr
  intro x hx hi
  change x ∈ segment ℝ v w at hx
  have sideA : 0 < orient a b v * orient v a x := hi.2.2
  have sideB : 0 < orient a b v * orient b v x := hi.2.1
  rcases hw with ha | hb | hc
  · rw [ha] at hx
    rw [orient_segment_zero hx, mul_zero] at sideA
    exact (lt_irrefl 0) sideA
  · rw [hb, segment_symm] at hx
    rw [orient_segment_zero hx, mul_zero] at sideB
    exact (lt_irrefl 0) sideB
  · rw [hc] at hx
    obtain ⟨_, _, hab, hca, _⟩ := newApex_orientations a b c c
    change orient a b v = -(1/2) * orient a b c at hab
    change orient c a v = -(1/2) * orient a b c at hca
    have hvc : orient v a c = (1/2) * orient a b c := by
      rw [← orient_rotate v a c, orient_swap c a v, hca]
      ring
    have hvv : orient v a v = 0 := by unfold orient; ring
    rw [segment_eq_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [orient_interpolate, hvv, mul_zero, zero_add, hvc, hab] at sideA
    nlinarith [mul_nonneg ht.1 (mul_self_nonneg (orient a b c))]

private theorem side_nonneg_on_segment {a b u v x : Pt45} {s : ℝ}
    (hu : 0 ≤ s * orient a b u) (hv : 0 ≤ s * orient a b v)
    (hx : x ∈ segment ℝ u v) : 0 ≤ s * orient a b x := by
  rw [segment_eq_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [orient_interpolate]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hu, mul_nonneg ht.1 hv]

/-- The bounded child along the old edge AB is empty after an outer split. -/
theorem emptyRegion_child_of_exterior_step {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    {p : Fin n → Pt45} {a b c : Fin n}
    (side : ∀ i : Fin n, 0 ≤ orient (p a) (p b) (p c) * orient (p a) (p b) (p i))
    (neighbors : ∀ i : Fin n, G.Adj (Fin.last n) i.castSucc → i = a ∨ i = b ∨ i = c) :
    let v := newApex (p a) (p b) (p c)
    EmptyRegion G (Fin.lastCases v p) (triangleInterior (p a) (p b) v) := by
  let v := newApex (p a) (p b) (p c)
  have negative := apex_child_outside_parent (p a) (p b) (p c)
  have empty : EmptyRegion (G.comap Fin.castSucc) p (triangleInterior (p a) (p b) v) := by
    constructor
    · intro i hi
      exact (not_lt_of_ge (side i)) (negative hi)
    · intro i j _
      apply Set.disjoint_left.mpr
      intro x hx hi
      exact (not_lt_of_ge (side_nonneg_on_segment (side i) (side j) hx)) (negative hi)
  have noSpoke (i : Fin n) (hs : i = a ∨ i = b ∨ i = c) :
      Disjoint (segment ℝ v (p i)) (triangleInterior (p a) (p b) v) :=
    apex_child_avoids_spoke _ _ _ _ (hs.imp (congrArg p) (Or.imp (congrArg p) (congrArg p)))
  apply emptyRegion_extend empty
  · exact fun h => Set.disjoint_left.mp (noSpoke a (Or.inl rfl)) (left_mem_segment ℝ _ _) h
  · exact fun i hi => noSpoke i (neighbors i hi)

end StackedFamily
