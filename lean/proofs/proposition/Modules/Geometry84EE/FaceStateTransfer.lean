import Geometry84EE.FaceCorners
import Geometry84EE.InteriorFaceStep

namespace StackedFamily

open GeneralPosition QuartetGeometry

/-- Every face in the state is geometrically certified, with one chosen
outer triangle and pairwise disjoint empty bounded triangles. -/
structure FaceStateDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (faces : Finset (Finset ℕ))
    (outer : Finset ℕ) where
  p : Config n
  strict : Strict45 G p
  outerBoundary : ∀ r : FaceCorners n outer, OuterTriangle p r.a r.b r.c
  bounded : ∀ f ∈ faces, f ≠ outer → ∀ r : FaceCorners n f,
    (r.region p).Nonempty ∧ EmptyRegion G p (r.region p)
  separate : ∀ f ∈ faces, ∀ g ∈ faces, f ≠ outer → g ≠ outer → f ≠ g →
    ∀ (r : FaceCorners n f) (s : FaceCorners n g), Disjoint (r.region p) (s.region p)

theorem child_mem_of_mem {m : ℕ} (state : FaceState m) (parent : state.faces)
    {x : ℕ} (hx : x ∈ parent.val) :
    child (m+4) parent.val x ∈ (splitFace state parent).faces := by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

theorem splitFace_cases {m : ℕ} (state : FaceState m) (parent : state.faces)
    {f : Finset ℕ} (hf : f ∈ (splitFace state parent).faces) :
    (f ∈ state.faces ∧ f ≠ parent.val) ∨
      ∃ x ∈ parent.val, f = child (m+4) parent.val x := by
  rcases Finset.mem_union.mp hf with h | h
  · obtain ⟨ne, mem⟩ := Finset.mem_erase.mp h
    exact Or.inl ⟨mem, ne⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨x, hx, rfl⟩

theorem FaceCorners.child_cases {n : ℕ} {f : Finset ℕ} (r : FaceCorners n f)
    {x : ℕ} (hx : x ∈ f) :
    child n f x = child n f r.a.val ∨ child n f x = child n f r.b.val ∨
      child n f x = child n f r.c.val := by
  rw [r.labels, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with e | e | e <;> rw [e]
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem child_ne_old_face {m : ℕ} (state : FaceState m) (parent : state.faces)
    (x : ℕ) {f : Finset ℕ} (hf : f ∈ state.faces) :
    child (m+4) parent.val x ≠ f := by
  intro eq
  have hm : m+4 ∈ child (m+4) parent.val x := Finset.mem_insert_self _ _
  have hlt := (state.valid f hf).2 _ (eq ▸ hm)
  omega

theorem FaceCorners.castSucc_region {n : ℕ} {f : Finset ℕ} (r : FaceCorners n f)
    (p : Config n) (z : Pt45) :
    r.castSucc.region (Fin.lastCases z p) = r.region p := by
  simp only [FaceCorners.region, FaceCorners.castSucc, Fin.lastCases_castSucc]

theorem FaceCorners.childAB_region {n : ℕ} {f : Finset ℕ} (r : FaceCorners n f)
    (p : Config n) (z : Pt45) :
    r.childAB.region (Fin.lastCases z p) = triangleInterior (p r.a) (p r.b) z := by
  simp only [FaceCorners.region, FaceCorners.childAB, Fin.lastCases_castSucc, Fin.lastCases_last]

theorem last_face_eq_chosen {m : ℕ} (h : FaceHistory (m+1)) :
    (chooseFace (faceStates m (prefixHistory h m (Nat.le_succ m))) (h (Fin.last m))).val =
      insertedNeighbors h (Fin.last m) := rfl

theorem faceStates_prefix_split {m : ℕ} (h : FaceHistory (m+1)) :
    faceStates (m+1) h =
      splitFace (faceStates m (prefixHistory h m (Nat.le_succ m)))
        (chooseFace (faceStates m (prefixHistory h m (Nat.le_succ m))) (h (Fin.last m))) := rfl

end StackedFamily
