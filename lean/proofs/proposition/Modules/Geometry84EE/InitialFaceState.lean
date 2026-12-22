import Geometry84EE.HistoryRealization
import Geometry84EE.OuterBase

namespace StackedFamily

open GeneralPosition QuartetGeometry

private theorem top_triangle_empty :
    EmptyRegion (⊤ : SimpleGraph (Fin 3)) parabola
      (triangleInterior (parabola (0 : Fin 3)) (parabola (1 : Fin 3)) (parabola (2 : Fin 3))) := by
  let a : Pt45 := parabola (0 : Fin 3)
  let b : Pt45 := parabola (1 : Fin 3)
  let c : Pt45 := parabola (2 : Fin 3)
  have ab : Disjoint (segment ℝ a b) (triangleInterior a b c) := by
    apply Set.disjoint_left.mpr
    intro x hx h
    have h₁ := h.1
    rw [orient_segment_zero hx, mul_zero] at h₁
    exact (lt_irrefl _) h₁
  have bc : Disjoint (segment ℝ b c) (triangleInterior a b c) := by
    apply Set.disjoint_left.mpr
    intro x hx h
    have h₂ := h.2.1
    rw [orient_segment_zero hx, mul_zero] at h₂
    exact (lt_irrefl _) h₂
  have ca : Disjoint (segment ℝ c a) (triangleInterior a b c) := by
    apply Set.disjoint_left.mpr
    intro x hx h
    have h₃ := h.2.2
    rw [orient_segment_zero hx, mul_zero] at h₃
    exact (lt_irrefl _) h₃
  constructor
  · intro i hi
    fin_cases i
    · exact Set.disjoint_left.mp ab (left_mem_segment ℝ _ _) hi
    · exact Set.disjoint_left.mp bc (left_mem_segment ℝ _ _) hi
    · exact Set.disjoint_left.mp ca (left_mem_segment ℝ _ _) hi
  · intro i j hij
    have ne := hij.ne
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim (ne rfl)
      | exact ab
      | exact bc
      | exact ca
      | solve | rwa [segment_symm] at ab
      | solve | rwa [segment_symm] at bc
      | solve | rwa [segment_symm] at ca

private def corner012 : FaceCorners 4 ({0,1,2} : Finset ℕ) :=
  ⟨0,1,2,by decide,by decide,by decide,rfl⟩

private def corner013 : FaceCorners 4 ({0,1,3} : Finset ℕ) :=
  ⟨0,1,3,by decide,by decide,by decide,rfl⟩

private def corner123 : FaceCorners 4 ({1,2,3} : Finset ℕ) :=
  ⟨1,2,3,by decide,by decide,by decide,rfl⟩

private def corner023 : FaceCorners 4 ({0,2,3} : Finset ℕ) :=
  ⟨2,0,3,by decide,by decide,by decide,by decide⟩

private theorem canonical_initial :
    Nonempty (FaceStateDrawing (⊤ : SimpleGraph (Fin 4)) initialFaces.faces {0,1,2}) := by
  let p : Config 3 := parabola
  let a := p 0
  let b := p 1
  let c := p 2
  let z := triangleCenter a b c
  let q : Config 4 := Fin.lastCases z p
  have eq : (⊤ : SimpleGraph (Fin 4)).comap Fin.castSucc = ⊤ := by
    ext i j
    change i.castSucc ≠ j.castSucc ↔ i ≠ j
    exact ⟨fun hne eq => hne (congrArg Fin.castSucc eq), (Fin.castSucc_injective _).ne⟩
  have draw : Strict45 ((⊤ : SimpleGraph (Fin 4)).comap Fin.castSucc) p := eq.symm ▸ top_triangle_strict
  have empty : EmptyRegion ((⊤ : SimpleGraph (Fin 4)).comap Fin.castSucc) p (triangleInterior a b c) :=
    eq.symm ▸ top_triangle_empty
  have hN (i : Fin 3) (_ : (⊤ : SimpleGraph (Fin 4)).Adj (Fin.last 3) i.castSucc) :
      i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  have hn : orient a b c ≠ 0 := top_triangle_outer.1
  obtain ⟨emptyA,emptyB,emptyC,AB,BC,CA,_⟩ := interior_bounded_faces empty hn hN
  have hOuter : OuterTriangle q 0 1 2 :=
    top_triangle_outer.extend_centroid (by decide) (by decide) (by decide)
  have nA : (corner013.region q).Nonempty := ⟨_, triangleCenter_mem (child_nondegenerate hn)⟩
  have nB : (corner123.region q).Nonempty := by
    have h : orient b c a ≠ 0 := by rwa [orient_rotate]
    have hc := child_nondegenerate h
    rw [triangleCenter_cycle] at hc
    exact ⟨_, triangleCenter_mem hc⟩
  have nC : (corner023.region q).Nonempty := by
    have h : orient c a b ≠ 0 := by rw [orient_rotate b c a, orient_rotate a b c]; exact hn
    have hc := child_nondegenerate h
    rw [triangleCenter_cycle b c a, triangleCenter_cycle a b c] at hc
    exact ⟨_, triangleCenter_mem hc⟩
  have cls {f : Finset ℕ} (hf : f ∈ initialFaces.faces) (hne : f ≠ {0,1,2}) :
      f = {0,1,3} ∨ f = {1,2,3} ∨ f = {0,2,3} := by
    simp only [initialFaces,Finset.mem_insert,Finset.mem_singleton] at hf
    tauto
  have shape {f : Finset ℕ} (hf : f ∈ initialFaces.faces) (hne : f ≠ {0,1,2})
      (r : FaceCorners 4 f) :
      (f = {0,1,3} ∧ r.region q = corner013.region q) ∨
      (f = {1,2,3} ∧ r.region q = corner123.region q) ∨
      (f = {0,2,3} ∧ r.region q = corner023.region q) := by
    rcases cls hf hne with h | h | h
    · subst f
      exact Or.inl ⟨rfl, corner013.region_eq r q⟩
    · subst f
      exact Or.inr (Or.inl ⟨rfl, corner123.region_eq r q⟩)
    · subst f
      exact Or.inr (Or.inr ⟨rfl, corner023.region_eq r q⟩)
  refine ⟨⟨q, interior_step draw hn hN empty.noVertex empty.noEdge,
    fun r => corner012.outer_transport r hOuter,?_,?_⟩⟩
  · intro f hf hn r
    rcases shape hf hn r with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e]
    · exact ⟨nA,emptyA⟩
    · exact ⟨nB,emptyB⟩
    · exact ⟨nC,emptyC⟩
  · intro f hf g hg hfo hgo hfg r s
    rcases shape hf hfo r with ⟨fr,er⟩ | ⟨fr,er⟩ | ⟨fr,er⟩ <;>
      rcases shape hg hgo s with ⟨gr,es⟩ | ⟨gr,es⟩ | ⟨gr,es⟩ <;>
      rw [er,es]
    · exact (hfg (fr.trans gr.symm)).elim
    · exact AB
    · exact CA.symm
    · exact AB.symm
    · exact (hfg (fr.trans gr.symm)).elim
    · exact BC
    · exact CA
    · exact BC.symm
    · exact (hfg (fr.trans gr.symm)).elim

private def mapLabel (e : Equiv.Perm (Fin 4)) (x : ℕ) : ℕ :=
  if h : x < 4 then (e ⟨x,h⟩).val else x

private theorem mapLabel_injective (e : Equiv.Perm (Fin 4)) :
    Function.Injective (mapLabel e) := by
  intro x y he
  by_cases hx : x < 4 <;> by_cases hy : y < 4
  · rw [mapLabel, dite_eq_left hx, mapLabel, dite_eq_left hy] at he
    exact congrArg Fin.val (e.injective (Fin.ext he))
  · rw [mapLabel, dite_eq_left hx, mapLabel, dite_eq_right hy] at he
    have := (e ⟨x,hx⟩).isLt
    omega
  · rw [mapLabel, dite_eq_right hx, mapLabel, dite_eq_left hy] at he
    have := (e ⟨y,hy⟩).isLt
    omega
  · simpa [mapLabel,hx,hy] using he

private def mapCorners (e : Equiv.Perm (Fin 4)) {f : Finset ℕ} (r : FaceCorners 4 f) :
    FaceCorners 4 (f.image (mapLabel e)) := by
  refine ⟨e r.a,e r.b,e r.c,e.injective.ne r.ab,e.injective.ne r.ac,e.injective.ne r.bc,?_⟩
  simp [r.labels,mapLabel]

private theorem corners_mem_initial {f : Finset ℕ} (r : FaceCorners 4 f) :
    f ∈ initialFaces.faces := by
  have h (a b c : Fin 4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      {a.val,b.val,c.val} ∈ initialFaces.faces := by
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first | contradiction | decide
  exact r.labels.symm ▸ h r.a r.b r.c r.ab r.ac r.bc

private theorem complete4_initial (f : Finset ℕ) (hf : f ∈ initialFaces.faces) :
    Nonempty (FaceStateDrawing (⊤ : SimpleGraph (Fin 4)) initialFaces.faces f) := by
  classical
  obtain ⟨r⟩ := faceCorners_nonempty initialFaces hf
  have extra : ∃ d : Fin 4, d.val ∉ f := by
    by_contra! hall
    have hinc : Finset.univ.image (Fin.val : Fin 4 → ℕ) ⊆ f := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hall i
    have hcard := Finset.card_le_card hinc
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ, Fintype.card_fin,
      (initialFaces.valid f hf).1] at hcard
    omega
  obtain ⟨d, hd⟩ := extra
  have da : d ≠ r.a := fun h => hd (h.symm ▸ (by simp [r.labels] : r.a.val ∈ f))
  have db : d ≠ r.b := fun h => hd (h.symm ▸ (by simp [r.labels] : r.b.val ∈ f))
  have dc : d ≠ r.c := fun h => hd (h.symm ▸ (by simp [r.labels] : r.c.val ∈ f))
  let fn : Fin 4 → Fin 4 := ![r.a,r.b,r.c,d]
  have inj : Function.Injective fn := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [fn,r.ab,r.ab.symm,r.ac,r.ac.symm,r.bc,r.bc.symm,
      da,da.symm,db,db.symm,dc,dc.symm] at h ⊢
  let e := (Equiv.ofBijective fn ⟨inj,Finite.surjective_of_injective inj⟩).symm
  have ea : e r.a = 0 := e.eq_symm_apply.mp rfl
  have eb : e r.b = 1 := e.eq_symm_apply.mp rfl
  have ec : e r.c = 2 := e.eq_symm_apply.mp rfl
  have fmapped : f.image (mapLabel e) = {0,1,2} := by
    simp [r.labels,mapLabel,ea,eb,ec]
  obtain ⟨ref⟩ := canonical_initial
  let p : Config 4 := ref.p ∘ e
  have eTop : (⊤ : SimpleGraph (Fin 4)).comap e.toEmbedding = ⊤ := by
    ext i j
    change e i ≠ e j ↔ i ≠ j
    exact ⟨fun hne he => hne (congrArg e he),e.injective.ne⟩
  have draw := strict_comap_embedding ref.strict e.toEmbedding
  rw [eTop] at draw
  have mapEmpty {region : Set Pt45} (h : EmptyRegion (⊤ : SimpleGraph (Fin 4)) ref.p region) :
      EmptyRegion (⊤ : SimpleGraph (Fin 4)) p region :=
    ⟨fun i => h.noVertex (e i), fun i j hadj => h.noEdge (e i) (e j) (e.injective.ne hadj.ne)⟩
  have mapNe {g h : Finset ℕ} (hne : g ≠ h) : g.image (mapLabel e) ≠ h.image (mapLabel e) :=
    (Finset.image_injective (mapLabel_injective e)).ne hne
  refine ⟨⟨p,draw,?_,?_,?_⟩⟩
  · intro t
    let refCorners : FaceCorners 4 (f.image (mapLabel e)) := mapCorners e t
    let r0 : FaceCorners 4 ({0,1,2} : Finset ℕ) := fmapped ▸ refCorners
    have align {g h : Finset ℕ} (t : FaceCorners 4 g) (eh : g = h) :
        let u : FaceCorners 4 h := eh ▸ t
        OuterTriangle ref.p u.a u.b u.c ↔ OuterTriangle ref.p t.a t.b t.c := by
      subst h
      rfl
    have hor := (align refCorners fmapped).mp (ref.outerBoundary r0)
    change OuterTriangle ref.p (e t.a) (e t.b) (e t.c) at hor
    exact ⟨hor.1, fun i ha hb hc => hor.2 (e i) (e.injective.ne ha)
      (e.injective.ne hb) (e.injective.ne hc)⟩
  · intro g _ hgo t
    have hgo' := mapNe hgo
    rw [fmapped] at hgo'
    let r' := mapCorners e t
    obtain ⟨nonempty,empty⟩ := ref.bounded _ (corners_mem_initial r') hgo' r'
    exact ⟨nonempty,mapEmpty empty⟩
  · intro g _ h _ hgo hho hgh s t
    have hgo' := mapNe hgo
    have hho' := mapNe hho
    rw [fmapped] at hgo' hho'
    let s' := mapCorners e s
    let t' := mapCorners e t
    exact ref.separate _ (corners_mem_initial s') _ (corners_mem_initial t') hgo' hho'
      (mapNe hgh) s' t'

theorem initial_face_state (h : FaceHistory 0) (f : Finset ℕ) (hf : f ∈ initialFaces.faces) :
    Nonempty (FaceStateDrawing (buildGraph h) initialFaces.faces f) := by
  have eq : buildGraph h = ⊤ := by
    ext i j
    change (earlierAdj h i j ∨ earlierAdj h j i) ↔ i ≠ j
    have hi : i.val < 4 := i.isLt
    have hj : j.val < 4 := j.isLt
    simp only [earlierAdj, hi, hj, true_or, and_true]
    omega
  rw [eq]
  exact complete4_initial f hf

theorem planar_history {m : ℕ} (h : FaceHistory m) : planar45 (buildGraph h) :=
  planar_history_of_initial initial_face_state h

theorem frozen_target_of_edge_bound
    (edgeBound : ∀ {n : ℕ}, 4 ≤ n → ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Pt45),
      Strict45 G p → G.edgeSet.ncard + 6 ≤ 3*n) : (∀ n : ℕ, 15 ≤ n → ∀ P : Finset Pt45, universal45 n P → n < P.card) :=
  frozen_target_of_initial_and_edge_bound initial_face_state edgeBound

end StackedFamily
