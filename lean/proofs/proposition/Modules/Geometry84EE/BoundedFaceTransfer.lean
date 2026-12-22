import Geometry84EE.OuterRetention
import Geometry84EE.TriangleHalfplanes
import Geometry84EE.ExteriorSubdivision
import Geometry84EE.OuterFaceStep

namespace StackedFamily

open QuartetGeometry GeneralPosition

/-- Every triangle whose corners are drawn vertices lies in the three
closed supporting half-planes of the prescribed outer face. -/
theorem OuterTriangle.halfplanes_contain_triangle {n : ℕ} {p : Config n}
    {a b c u v w : Fin n} (outer : OuterTriangle p a b c)
    {x : Pt45} (hx : x ∈ triangleInterior (p u) (p v) (p w)) :
    0 ≤ orient (p a) (p b) (p c) * orient (p a) (p b) x ∧
      0 ≤ orient (p b) (p c) (p a) * orient (p b) (p c) x ∧
      0 ≤ orient (p c) (p a) (p b) * orient (p c) (p a) x :=
  ⟨triangleInterior_subset_halfplane hx (outer.side_nonneg u) (outer.side_nonneg v)
      (outer.side_nonneg w),
    triangleInterior_subset_halfplane hx (outer.cycle.side_nonneg u) (outer.cycle.side_nonneg v)
      (outer.cycle.side_nonneg w),
    triangleInterior_subset_halfplane hx (outer.cycle.cycle.side_nonneg u)
      (outer.cycle.cycle.side_nonneg v) (outer.cycle.cycle.side_nonneg w)⟩

theorem newApex_swap_fixed (a b c : Pt45) : newApex a c b = newApex a b c := by
  unfold newApex
  rw [add_comm c b]

/-- After splitting the outer face, its two bounded children are empty,
and every surviving bounded face is still empty and disjoint from them. -/
theorem exterior_bounded_faces {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    {p : Config n} {a b c : Fin n} (outer : OuterTriangle p a b c)
    (neighbors : ∀ i : Fin n, G.Adj (Fin.last n) i.castSucc → i = a ∨ i = b ∨ i = c) :
    let v := newApex (p a) (p b) (p c)
    let q := Fin.lastCases v p
    let f₁ := triangleInterior (p a) (p b) v
    let f₂ := triangleInterior (p c) (p a) v
    EmptyRegion G q f₁ ∧ EmptyRegion G q f₂ ∧ Disjoint f₁ f₂ ∧
      ∀ u w z : Fin n, EmptyRegion (G.comap Fin.castSucc) p (triangleInterior (p u) (p w) (p z)) →
        EmptyRegion G q (triangleInterior (p u) (p w) (p z)) ∧
          Disjoint f₁ (triangleInterior (p u) (p w) (p z)) ∧
          Disjoint f₂ (triangleInterior (p u) (p w) (p z)) := by
  let v := newApex (p a) (p b) (p c)
  have sw : newApex (p a) (p c) (p b) = v := newApex_swap_fixed _ _ _
  have ab := emptyRegion_child_of_exterior_step outer.side_nonneg neighbors
  have ac : EmptyRegion G (Fin.lastCases v p) (triangleInterior (p c) (p a) v) := by
    have sides (i : Fin n) : 0 ≤ orient (p a) (p c) (p b) * orient (p a) (p c) (p i) := by
      rw [orient_swap_last (p a) (p b) (p c), orient_swap (p c) (p a) (p i),
        neg_mul_neg, orient_rotate (p c) (p a) (p b)]
      exact outer.cycle.cycle.side_nonneg i
    have h := emptyRegion_child_of_exterior_step sides (fun i hi =>
      (neighbors i hi).imp id Or.symm)
    dsimp only at h
    rw [sw, ← triangleInterior_swap] at h
    exact h
  refine ⟨ab, ac, apex_children_disjoint _ _ _, ?_⟩
  intro u w z empty
  have onSides (x : Pt45) (hx : x ∈ triangleInterior (p u) (p w) (p z)) :
      0 ≤ orient (p a) (p b) (p c) * orient (p a) (p b) x ∧
      0 ≤ orient (p a) (p b) (p c) * orient (p c) (p a) x := by
    obtain ⟨left, _, right⟩ := outer.halfplanes_contain_triangle hx
    rw [← orient_rotate (p c) (p a) (p b)] at right
    exact ⟨left, right⟩
  refine ⟨emptyRegion_survives_exterior_step empty outer.1 onSides neighbors, ?_, ?_⟩
  · exact Set.disjoint_left.mpr (fun x ha ho =>
      (not_lt_of_ge (onSides x ho).1) (apex_child_outside_parent _ _ _ ha))
  · apply Set.disjoint_left.mpr
    intro x ha ho
    have swapChild : x ∈ triangleInterior (p a) (p c) (newApex (p a) (p c) (p b)) := by
      rw [sw, ← triangleInterior_swap]
      exact ha
    have neg := apex_child_outside_parent _ _ _ swapChild
    change orient (p a) (p c) (p b) * orient (p a) (p c) x < 0 at neg
    rw [orient_swap_last (p a) (p b) (p c), orient_swap (p c) (p a) x, neg_mul_neg] at neg
    exact (not_lt_of_ge (onSides x ho).2) neg

/-- After splitting a bounded face, all three children are empty and
pairwise interior-disjoint. A survivor disjoint from the old face stays
empty and disjoint from the children. -/
theorem interior_bounded_faces {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    {p : Config n} {a b c : Fin n}
    (empty : EmptyRegion (G.comap Fin.castSucc) p (triangleInterior (p a) (p b) (p c)))
    (nondegenerate : orient (p a) (p b) (p c) ≠ 0)
    (neighbors : ∀ i : Fin n, G.Adj (Fin.last n) i.castSucc → i = a ∨ i = b ∨ i = c) :
    let v := triangleCenter (p a) (p b) (p c)
    let q := Fin.lastCases v p
    let f₁ := triangleInterior (p a) (p b) v
    let f₂ := triangleInterior (p b) (p c) v
    let f₃ := triangleInterior (p c) (p a) v
    EmptyRegion G q f₁ ∧ EmptyRegion G q f₂ ∧ EmptyRegion G q f₃ ∧
    Disjoint f₁ f₂ ∧ Disjoint f₂ f₃ ∧ Disjoint f₃ f₁ ∧
      ∀ region : Set Pt45, EmptyRegion (G.comap Fin.castSucc) p region →
        Disjoint (triangleInterior (p a) (p b) (p c)) region →
        EmptyRegion G q region ∧ Disjoint f₁ region ∧ Disjoint f₂ region ∧ Disjoint f₃ region := by
  let v := triangleCenter (p a) (p b) (p c)
  have c₁ : triangleCenter (p b) (p c) (p a) = v := triangleCenter_cycle _ _ _
  have c₂ : triangleCenter (p c) (p a) (p b) = v := (triangleCenter_cycle _ _ _).trans c₁
  have e₂ : EmptyRegion (G.comap Fin.castSucc) p (triangleInterior (p b) (p c) (p a)) := by
    rwa [triangleInterior_cycle]
  have e₃ : EmptyRegion (G.comap Fin.castSucc) p (triangleInterior (p c) (p a) (p b)) := by
    rwa [triangleInterior_cycle, triangleInterior_cycle]
  have adj₂ (i : Fin n) (h : G.Adj (Fin.last n) i.castSucc) : i = b ∨ i = c ∨ i = a := by
    have := neighbors i h
    tauto
  have adj₃ (i : Fin n) (h : G.Adj (Fin.last n) i.castSucc) : i = c ∨ i = a ∨ i = b := by
    have := neighbors i h
    tauto
  have f₂ := emptyRegion_child_of_interior_step e₂ adj₂
  have f₃ := emptyRegion_child_of_interior_step e₃ adj₃
  dsimp only at f₂ f₃
  rw [c₁] at f₂
  rw [c₂] at f₃
  refine ⟨emptyRegion_child_of_interior_step empty neighbors, f₂, f₃,
    child_triangleInteriors_disjoint _ _ _, ?_, ?_, ?_⟩
  · simpa only [c₁] using child_triangleInteriors_disjoint (p b) (p c) (p a)
  · simpa only [c₂] using child_triangleInteriors_disjoint (p c) (p a) (p b)
  · intro region old hd
    have sub₁ := child_triangleInterior_subset (p a) (p b) (p c)
    have sub₂ := child_triangleInterior_subset (p b) (p c) (p a)
    have sub₃ := child_triangleInterior_subset (p c) (p a) (p b)
    rw [c₁, triangleInterior_cycle (p a) (p b) (p c)] at sub₂
    rw [c₂, triangleInterior_cycle (p b) (p c) (p a), triangleInterior_cycle (p a) (p b) (p c)] at sub₃
    exact ⟨emptyRegion_survives_interior_step old nondegenerate hd neighbors, hd.mono_left sub₁,
      hd.mono_left sub₂, hd.mono_left sub₃⟩

end StackedFamily
