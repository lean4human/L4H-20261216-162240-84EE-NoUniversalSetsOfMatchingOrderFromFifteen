import Geometry84EE.InteriorSubdivision

namespace StackedFamily

/-- A region is empty when no placed vertex or drawn edge meets it. -/
structure EmptyRegion {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45)
    (region : Set Pt45) : Prop where
  noVertex : ∀ i, p i ∉ region
  noEdge : ∀ i j, G.Adj i j → Disjoint (segment ℝ (p i) (p j)) region

theorem EmptyRegion.mono {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    {s t : Set Pt45} (hempty : EmptyRegion G p t) (hst : s ⊆ t) : EmptyRegion G p s :=
  ⟨fun i hi => hempty.noVertex i (hst hi),
    fun i j hadj => (hempty.noEdge i j hadj).mono_right hst⟩

theorem emptyRegion_extend {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    {p : Fin n → Pt45} {v : Pt45} {region : Set Pt45}
    (old : EmptyRegion (G.comap Fin.castSucc) p region)
    (point : v ∉ region)
    (edges : ∀ i : Fin n, G.Adj (Fin.last n) i.castSucc →
      Disjoint (segment ℝ v (p i)) region) :
    EmptyRegion G (Fin.lastCases v p) region := by
  constructor
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using point
    | cast i => simpa only [Fin.lastCases_castSucc] using old.noVertex i
  · intro i j hij
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact (G.irrefl hij).elim
    · simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using edges _ hij
    · simpa only [Fin.lastCases_last, Fin.lastCases_castSucc, segment_symm ℝ _ v]
        using edges _ hij.symm
    · simpa only [Fin.lastCases_castSucc] using old.noEdge _ _ hij

/-- Replacing a bounded face by its centroid split keeps each child interior
empty. The other two children are obtained by cyclically naming the corners. -/
theorem emptyRegion_child_of_interior_step {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    {p : Fin n → Pt45} {a b c : Fin n}
    (empty : EmptyRegion (G.comap Fin.castSucc) p (triangleInterior (p a) (p b) (p c)))
    (neighbors : ∀ i : Fin n, G.Adj (Fin.last n) i.castSucc → i = a ∨ i = b ∨ i = c) :
    let v := triangleCenter (p a) (p b) (p c)
    EmptyRegion G (Fin.lastCases v p) (triangleInterior (p a) (p b) v) := by
  let v := triangleCenter (p a) (p b) (p c)
  have old := empty.mono (child_triangleInterior_subset (p a) (p b) (p c))
  have noSpoke (i : Fin n) (hs : i = a ∨ i = b ∨ i = c) :
      Disjoint (segment ℝ v (p i)) (triangleInterior (p a) (p b) v) :=
    child_triangleInterior_avoids_spoke _ _ _ _
      (hs.imp (congrArg p) (Or.imp (congrArg p) (congrArg p)))
  apply emptyRegion_extend old
  · exact fun h => Set.disjoint_left.mp (noSpoke a (Or.inl rfl)) (left_mem_segment ℝ _ _) h
  · exact fun i hi => noSpoke i (neighbors i hi)

/-- A survivor region disjoint from the previously split bounded face stays empty. -/
theorem emptyRegion_survives_interior_step {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    {p : Fin n → Pt45} {a b c : Fin n} {region : Set Pt45}
    (old : EmptyRegion (G.comap Fin.castSucc) p region)
    (nondegenerate : QuartetGeometry.orient (p a) (p b) (p c) ≠ 0)
    (different : Disjoint (triangleInterior (p a) (p b) (p c)) region)
    (neighbors : ∀ i : Fin n, G.Adj (Fin.last n) i.castSucc → i = a ∨ i = b ∨ i = c) :
    EmptyRegion G (Fin.lastCases (triangleCenter (p a) (p b) (p c)) p) region := by
  have vin := triangleCenter_mem nondegenerate
  apply emptyRegion_extend old (fun h => Set.disjoint_left.mp different vin h)
  intro i hadj
  apply Set.disjoint_left.mpr
  intro x hx hr
  by_cases hs : x = p i
  · exact old.noVertex i (hs ▸ hr)
  · have hcorner := (neighbors i hadj).imp (congrArg p) (Or.imp (congrArg p) (congrArg p))
    exact Set.disjoint_left.mp different (segment_to_corner_mem_interior vin hcorner hx hs) hr

end StackedFamily
