import Geometry84EE.FaceStateTransfer

namespace StackedFamily

open GeneralPosition QuartetGeometry

/-- The state invariant survives an outer-face insertion, making the
child opposite the first corner the new outer face. -/
theorem FaceStateDrawing.splitExterior {m : ℕ} (state : FaceState m) (parent : state.faces)
    {G : SimpleGraph (Fin (m+4+1))}
    (old : FaceStateDrawing (G.comap Fin.castSucc) state.faces parent.val)
    (r : FaceCorners (m+4) parent.val)
    (neighbors : ∀ i : Fin (m+4), G.Adj (Fin.last (m+4)) i.castSucc → i.val ∈ parent.val) :
    Nonempty (FaceStateDrawing G (splitFace state parent).faces (child (m+4) parent.val r.a.val)) := by
  classical
  let p := old.p
  let z := newApex (p r.a) (p r.b) (p r.c)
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
  have houter := old.outerBoundary r
  have HA : A.region q = triangleInterior (p r.a) (p r.b) z := r.childAB_region _ _
  have HC : C.region q = triangleInterior (p r.c) (p r.a) z := r.cycle.cycle.childAB_region _ _
  have nA : (A.region q).Nonempty := by
    rw [HA]
    have hn : orient (p r.a) (p r.b) z ≠ 0 := by
      rw [(newApex_orientations (p r.a) (p r.b) (p r.c) (p r.a)).2.2.1]
      exact mul_ne_zero (by norm_num) houter.1
    exact ⟨_, triangleCenter_mem hn⟩
  have nC : (C.region q).Nonempty := by
    rw [HC]
    have hn : orient (p r.c) (p r.a) z ≠ 0 := by
      rw [(newApex_orientations (p r.a) (p r.b) (p r.c) (p r.a)).2.2.2.1]
      exact mul_ne_zero (by norm_num) houter.1
    exact ⟨_, triangleCenter_mem hn⟩
  obtain ⟨draw,outer⟩ := exterior_step old.strict houter hN
  have newOuter : OuterTriangle q B.a B.b B.c := outer.cycle
  obtain ⟨emptyA,emptyC,AC,survive⟩ := exterior_bounded_faces houter hN
  have shape {f : Finset ℕ} (hf : f ∈ (splitFace state parent).faces) (hn : f ≠ fB)
      (s : FaceCorners (m+4+1) f) :
      (∃ t : FaceCorners (m+4) f, f ∈ state.faces ∧ f ≠ parent.val ∧ s.region q = t.region p) ∨
      (f = fA ∧ s.region q = A.region q) ∨ (f = fC ∧ s.region q = C.region q) := by
    rcases splitFace_cases state parent hf with ⟨hold,hne⟩ | ⟨x,hx,eq⟩
    · obtain ⟨t⟩ := faceCorners_nonempty state hold
      exact Or.inl ⟨t,hold,hne,(t.castSucc.region_eq s q).trans (t.castSucc_region p z)⟩
    · rcases r.child_cases hx with h | h | h
      · exact (hn (eq.trans h)).elim
      · have hf : f = fC := eq.trans h
        let s' : FaceCorners (m+4+1) fC := hf ▸ s
        exact Or.inr (Or.inr ⟨hf,(s.region_cast hf q).symm.trans (C.region_eq s' q)⟩)
      · have hf : f = fA := eq.trans h
        let s' : FaceCorners (m+4+1) fA := hf ▸ s
        exact Or.inr (Or.inl ⟨hf,(s.region_cast hf q).symm.trans (A.region_eq s' q)⟩)
  have surv {f : Finset ℕ} (hf : f ∈ state.faces) (hfp : f ≠ parent.val)
      (t : FaceCorners (m+4) f) :
      EmptyRegion G q (t.region p) ∧ Disjoint (A.region q) (t.region p) ∧
        Disjoint (C.region q) (t.region p) := by
    rw [HA,HC]
    exact survive t.a t.b t.c (old.bounded f hf hfp t).2
  refine ⟨⟨q,draw,fun s => B.outer_transport s newOuter,?_,?_⟩⟩
  · intro f hf hfo s
    rcases shape hf hfo s with ⟨t,hold,hne,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩
    · rw [eq]
      exact ⟨(old.bounded f hold hne t).1,(surv hold hne t).1⟩
    · rw [eq,HA]
      exact ⟨HA ▸ nA, emptyA⟩
    · rw [eq,HC]
      exact ⟨HC ▸ nC, emptyC⟩
  · intro f hf g hg hfo hgo hfg s t
    rcases shape hf hfo s with ⟨s',hs,hsn,es⟩ | ⟨sf,es⟩ | ⟨sf,es⟩ <;>
      rcases shape hg hgo t with ⟨t',ht,htn,et⟩ | ⟨tf,et⟩ | ⟨tf,et⟩ <;>
      rw [es,et]
    · exact old.separate _ hs _ ht hsn htn hfg s' t'
    · exact (surv hs hsn s').2.1.symm
    · exact (surv hs hsn s').2.2.symm
    · exact (surv ht htn t').2.1
    · exact (hfg (sf.trans tf.symm)).elim
    · simpa only [HA,HC] using AC
    · exact (surv ht htn t').2.2
    · simpa only [HA,HC] using AC.symm
    · exact (hfg (sf.trans tf.symm)).elim

end StackedFamily
