import Geometry84EE.FaceStateTransfer

namespace StackedFamily

open GeneralPosition QuartetGeometry

/-- The face-state invariant survives an insertion into a bounded face. -/
theorem FaceStateDrawing.splitInterior {m : ℕ} (state : FaceState m) (parent : state.faces)
    {G : SimpleGraph (Fin (m+4+1))} {outer : Finset ℕ} (hout : outer ∈ state.faces)
    (old : FaceStateDrawing (G.comap Fin.castSucc) state.faces outer)
    (different : parent.val ≠ outer)
    (neighbors : ∀ i : Fin (m+4), G.Adj (Fin.last (m+4)) i.castSucc → i.val ∈ parent.val) :
    Nonempty (FaceStateDrawing G (splitFace state parent).faces outer) := by
  classical
  obtain ⟨r⟩ := faceCorners_nonempty state parent.property
  let p := old.p
  let z := triangleCenter (p r.a) (p r.b) (p r.c)
  let q : Config (m+4+1) := Fin.lastCases z p
  let A := r.childAB
  let B := r.cycle.childAB
  let C := r.cycle.cycle.childAB
  let fA := child (m+4) parent.val r.c.val
  let fB := child (m+4) parent.val r.a.val
  let fC := child (m+4) parent.val r.b.val
  have hN (i : Fin (m+4)) (hi : G.Adj (Fin.last (m+4)) i.castSucc) :
      i = r.a ∨ i = r.b ∨ i = r.c := by
    have h := neighbors i hi
    rw [r.labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at h
    exact h.imp Fin.ext (Or.imp Fin.ext Fin.ext)
  obtain ⟨nonempty, empty⟩ := old.bounded _ parent.property different r
  have hn := (r.triple_nondegenerate p).mp nonempty
  have split := interior_bounded_faces empty hn hN
  dsimp only at split
  obtain ⟨emptyA,emptyB,emptyC,AB,BC,CA,survive⟩ := split
  have HA : A.region q = triangleInterior (p r.a) (p r.b) z := r.childAB_region _ _
  have HB : B.region q = triangleInterior (p r.b) (p r.c) z := r.cycle.childAB_region _ _
  have HC : C.region q = triangleInterior (p r.c) (p r.a) z := r.cycle.cycle.childAB_region _ _
  have nA : (A.region q).Nonempty := by
    rw [HA]
    exact ⟨_, triangleCenter_mem (child_nondegenerate hn)⟩
  have nB : (B.region q).Nonempty := by
    rw [HB]
    have h : orient (p r.b) (p r.c) (p r.a) ≠ 0 := by rwa [orient_rotate]
    rw [show z = triangleCenter (p r.b) (p r.c) (p r.a) from (triangleCenter_cycle _ _ _).symm]
    exact ⟨_, triangleCenter_mem (child_nondegenerate h)⟩
  have nC : (C.region q).Nonempty := by
    rw [HC]
    have h : orient (p r.c) (p r.a) (p r.b) ≠ 0 := by rw [orient_rotate,orient_rotate]; exact hn
    rw [show z = triangleCenter (p r.c) (p r.a) (p r.b) from
      ((triangleCenter_cycle (p r.b) (p r.c) (p r.a)).trans (triangleCenter_cycle _ _ _)).symm]
    exact ⟨_, triangleCenter_mem (child_nondegenerate h)⟩
  have hOuter : OuterTriangle q (Classical.choice (faceCorners_nonempty state hout)).a.castSucc
      (Classical.choice (faceCorners_nonempty state hout)).b.castSucc
      (Classical.choice (faceCorners_nonempty state hout)).c.castSucc := by
    have outer := old.outerBoundary (Classical.choice (faceCorners_nonempty state hout))
    exact outer.extend_centroid r.ab r.ac r.bc
  have shape {f : Finset ℕ} (hf : f ∈ (splitFace state parent).faces) (s : FaceCorners (m+4+1) f) :
      (∃ t : FaceCorners (m+4) f, f ∈ state.faces ∧ f ≠ parent.val ∧ s.region q = t.region p) ∨
      (f = fA ∧ s.region q = A.region q) ∨
      (f = fB ∧ s.region q = B.region q) ∨
      (f = fC ∧ s.region q = C.region q) := by
    rcases splitFace_cases state parent hf with ⟨hold,hne⟩ | ⟨x,hx,eq⟩
    · obtain ⟨t⟩ := faceCorners_nonempty state hold
      exact Or.inl ⟨t,hold,hne,(t.castSucc.region_eq s q).trans (t.castSucc_region p z)⟩
    · rcases r.child_cases hx with h | h | h
      · have hf : f = fB := eq.trans h
        let s' : FaceCorners (m+4+1) fB := hf ▸ s
        exact Or.inr (Or.inr (Or.inl ⟨hf,(s.region_cast hf q).symm.trans (B.region_eq s' q)⟩))
      · have hf : f = fC := eq.trans h
        let s' : FaceCorners (m+4+1) fC := hf ▸ s
        exact Or.inr (Or.inr (Or.inr ⟨hf,(s.region_cast hf q).symm.trans (C.region_eq s' q)⟩))
      · have hf : f = fA := eq.trans h
        let s' : FaceCorners (m+4+1) fA := hf ▸ s
        exact Or.inr (Or.inl ⟨hf,(s.region_cast hf q).symm.trans (A.region_eq s' q)⟩)
  have oldDisjoint {f : Finset ℕ} (hf : f ∈ state.faces) (hfo : f ≠ outer)
      (hfp : f ≠ parent.val) (t : FaceCorners (m+4) f) : Disjoint (r.region p) (t.region p) :=
    old.separate _ parent.property _ hf different hfo hfp.symm r t
  have surv {f : Finset ℕ} (hf : f ∈ state.faces) (hfo : f ≠ outer)
      (hfp : f ≠ parent.val) (t : FaceCorners (m+4) f) :
      EmptyRegion G q (t.region p) ∧ Disjoint (A.region q) (t.region p) ∧
        Disjoint (B.region q) (t.region p) ∧ Disjoint (C.region q) (t.region p) := by
    rw [HA,HB,HC]
    exact survive _ (old.bounded f hf hfo t).2 (oldDisjoint hf hfo hfp t)
  refine ⟨⟨q, interior_step old.strict hn hN empty.noVertex empty.noEdge, ?_, ?_, ?_⟩⟩
  · intro s
    exact (Classical.choice (faceCorners_nonempty state hout)).castSucc.outer_transport s hOuter
  · intro f hf hfo s
    rcases shape hf s with ⟨t,hold,hne,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩
    · rw [eq]
      exact ⟨(old.bounded f hold hfo t).1,(surv hold hfo hne t).1⟩
    · rw [eq,HA]
      exact ⟨HA ▸ nA, emptyA⟩
    · rw [eq,HB]
      exact ⟨HB ▸ nB, emptyB⟩
    · rw [eq,HC]
      exact ⟨HC ▸ nC, emptyC⟩
  · intro f hf g hg hfo hgo hfg s t
    rcases shape hf s with ⟨s',hs,hsn,es⟩ | ⟨sf,es⟩ | ⟨sf,es⟩ | ⟨sf,es⟩ <;>
      rcases shape hg t with ⟨t',ht,htn,et⟩ | ⟨tf,et⟩ | ⟨tf,et⟩ | ⟨tf,et⟩ <;>
      rw [es,et]
    · exact old.separate _ hs _ ht hfo hgo hfg s' t'
    · exact (surv hs hfo hsn s').2.1.symm
    · exact (surv hs hfo hsn s').2.2.1.symm
    · exact (surv hs hfo hsn s').2.2.2.symm
    · exact (surv ht hgo htn t').2.1
    · exact (hfg (sf.trans tf.symm)).elim
    · simpa only [HA,HB] using AB
    · simpa only [HA,HC] using CA.symm
    · exact (surv ht hgo htn t').2.2.1
    · simpa only [HA,HB] using AB.symm
    · exact (hfg (sf.trans tf.symm)).elim
    · simpa only [HB,HC] using BC
    · exact (surv ht hgo htn t').2.2.2
    · simpa only [HA,HC] using CA
    · simpa only [HB,HC] using BC.symm
    · exact (hfg (sf.trans tf.symm)).elim

end StackedFamily
