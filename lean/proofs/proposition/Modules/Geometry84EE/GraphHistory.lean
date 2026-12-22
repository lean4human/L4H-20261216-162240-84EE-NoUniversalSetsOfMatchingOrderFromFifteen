import Geometry84EE.FaceSplits
import Target

namespace StackedFamily

noncomputable def chooseFace {m : ℕ} (s : FaceState m) (i : Fin (2*m+4)) : s.faces :=
  Fintype.equivOfCardEq (by simpa using s.count.symm) i

/-- Recursively choose faces by index, remembering the old states. -/
noncomputable def faceStates : (m : ℕ) → FaceHistory m → FaceState m
  | 0, _ => initialFaces
  | m+1, h =>
    let prev := faceStates m (fun i => h i.castSucc)
    splitFace prev (chooseFace prev (h (Fin.last m)))

/-- For each insertion, record the three vertices of the chosen face. -/
noncomputable def insertedNeighbors {m : ℕ} (h : FaceHistory m) (i : Fin m) : Finset ℕ :=
  let prev := faceStates i.val (fun j => h ⟨j.val, by omega⟩)
  (chooseFace prev (h i)).val

theorem insertedNeighbors_card {m : ℕ} (h : FaceHistory m) (i : Fin m) :
    (insertedNeighbors h i).card = 3 := by
  unfold insertedNeighbors
  exact (FaceState.valid _ _ (Subtype.property _)).1

theorem insertedNeighbors_lt {m : ℕ} (h : FaceHistory m) (i : Fin m) {x : ℕ}
    (hx : x ∈ insertedNeighbors h i) : x < i.val+4 := by
  unfold insertedNeighbors at hx
  exact (FaceState.valid _ _ (Subtype.property _)).2 x hx

/-- The two endpoints of an edge are compared in the fixed label order.
The initial quartet is complete and each later label joins its earlier chosen face. -/
noncomputable def earlierAdj {m : ℕ} (h : FaceHistory m) (a b : Fin (m+4)) : Prop :=
  a.val < b.val ∧ (b.val < 4 ∨ ∃ i : Fin m, i.val+4=b.val ∧ a.val ∈ insertedNeighbors h i)

noncomputable def buildGraph {m : ℕ} (h : FaceHistory m) : SimpleGraph (Fin (m+4)) where
  Adj a b := earlierAdj h a b ∨ earlierAdj h b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a => by simp [earlierAdj]⟩

theorem chosen_neighbor_iff_adj {m : ℕ} (h : FaceHistory m) (i : Fin m) (x : ℕ)
    (hx : x < i.val+4) :
    (buildGraph h).Adj ⟨x, by omega⟩ ⟨i.val+4, by omega⟩ ↔
      x ∈ insertedNeighbors h i := by
  unfold buildGraph earlierAdj
  constructor
  · rintro (h | h)
    · rcases h.2 with low | ⟨j,hj,hm⟩
      · change i.val+4 < 4 at low
        omega
      · change j.val+4 = i.val+4 at hj
        have eq : j = i := Fin.ext (by omega)
        simpa [eq] using hm
    · have wrong := h.1
      change i.val+4<x at wrong
      omega
  · intro h
    exact Or.inl ⟨hx, Or.inr ⟨i,rfl,h⟩⟩

theorem neighbors_of_graph_eq {m : ℕ} {h k : FaceHistory m}
    (he : buildGraph h = buildGraph k) : ∀ i, insertedNeighbors h i = insertedNeighbors k i := by
  intro i
  ext x
  by_cases hx : x < i.val+4
  · rw [← chosen_neighbor_iff_adj h i x hx, ← chosen_neighbor_iff_adj k i x hx, he]
  · exact ⟨fun hx' => False.elim (hx (insertedNeighbors_lt h i hx')),
      fun hx' => False.elim (hx (insertedNeighbors_lt k i hx'))⟩

theorem history_injective_of_neighbors {m : ℕ} {h k : FaceHistory m}
    (hneighbors : ∀ i, insertedNeighbors h i = insertedNeighbors k i) :
    h = k := by
  funext i
  have earlier : ∀ (r : ℕ), ∀ j : Fin m, j.val = r → h j = k j := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro j hj
      subst r
      have hprefix : (fun a : Fin j.val => h ⟨a.val, by omega⟩) =
          (fun a : Fin j.val => k ⟨a.val, by omega⟩) := by
        funext a
        exact ih a.val a.isLt ⟨a.val,by omega⟩ rfl
      have hn := hneighbors j
      unfold insertedNeighbors at hn
      rw [hprefix] at hn
      exact (Fintype.equivOfCardEq _).injective (Subtype.ext hn)
  exact earlier i.val i rfl

theorem buildGraph_injective (m : ℕ) : Function.Injective (@buildGraph m) :=
  fun _ _ he => history_injective_of_neighbors (neighbors_of_graph_eq he)

noncomputable def graphFamily (m : ℕ) : Finset (SimpleGraph (Fin (m+4))) := by
  classical
  exact Finset.univ.image (@buildGraph m)

theorem graphFamily_card (m : ℕ) :
    (graphFamily m).card = 2^m * (m+1).factorial := by
  classical
  unfold graphFamily
  rw [Finset.card_image_of_injective _ (buildGraph_injective m), Finset.card_univ, faceHistory_card]

theorem graphFamily_base_clique {m : ℕ} {G : SimpleGraph (Fin (m+4))}
    (hG : G ∈ graphFamily m) {a b : Fin (m+4)}
    (ha : a.val < 4) (hb : b.val < 4) (hne : a ≠ b) : G.Adj a b := by
  classical
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hG
  rcases lt_or_gt_of_ne (fun e : a.val = b.val => hne (Fin.ext e)) with hab | hba
  · exact Or.inl ⟨hab,Or.inl hb⟩
  · exact Or.inr ⟨hba,Or.inl ha⟩

end StackedFamily
