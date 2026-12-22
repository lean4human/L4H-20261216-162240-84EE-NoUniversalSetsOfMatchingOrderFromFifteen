import Geometry84EE.InteriorStateStep
import Geometry84EE.ExteriorStateStep
import Geometry84EE.StackedTarget

namespace StackedFamily

/-- The realization invariant propagates through every face choice once the
initial complete graph has the same face certificate. -/
theorem faceHistory_realization_of_initial
    (base : ∀ (h : FaceHistory 0) (outer : Finset ℕ), outer ∈ initialFaces.faces →
      Nonempty (FaceStateDrawing (buildGraph h) initialFaces.faces outer))
    (m : ℕ) (h : FaceHistory m) (outer : Finset ℕ) (ho : outer ∈ (faceStates m h).faces) :
    Nonempty (FaceStateDrawing (buildGraph h) (faceStates m h).faces outer) := by
  induction m generalizing outer with
  | zero => exact base h outer ho
  | succ m ih =>
    let cut := prefixHistory h m (Nat.le_succ m)
    let state := faceStates m cut
    let parent : state.faces := chooseFace state (h (Fin.last m))
    rw [faceStates_prefix_split] at ho ⊢
    change outer ∈ (splitFace state parent).faces at ho
    change Nonempty (FaceStateDrawing (buildGraph h) (splitFace state parent).faces outer)
    have resident (i : Fin (m+4)) (hi : (buildGraph h).Adj (Fin.last (m+4)) i.castSucc) :
        i.val ∈ parent.val := by
      have hi' : i.val < (Fin.last m).val+4 := i.isLt
      have hm := (chosen_neighbor_iff_adj h (Fin.last m) i.val hi').mp hi.symm
      exact hm
    have narrow : buildGraph cut = (buildGraph h).comap Fin.castSucc :=
      prefix_buildGraph (Nat.le_succ m) h
    rcases splitFace_cases state parent ho with ⟨oldFace, different⟩ | ⟨x,hx,eq⟩
    · obtain ⟨d⟩ := ih cut outer oldFace
      have d' : FaceStateDrawing ((buildGraph h).comap Fin.castSucc) state.faces outer :=
        narrow ▸ d
      exact d'.splitInterior state parent oldFace different.symm resident
    · obtain ⟨r⟩ := faceCorners_nonempty state parent.property
      obtain ⟨d⟩ := ih cut parent.val parent.property
      have d' : FaceStateDrawing ((buildGraph h).comap Fin.castSucc) state.faces parent.val :=
        narrow ▸ d
      rw [eq]
      rcases r.child_cases hx with hx | hx | hx
      · rw [hx]
        exact d'.splitExterior state parent r resident
      · rw [hx]
        exact d'.splitExterior state parent r.cycle resident
      · rw [hx]
        exact d'.splitExterior state parent r.cycle.cycle resident

theorem planar_history_of_initial
    (base : ∀ (h : FaceHistory 0) (outer : Finset ℕ), outer ∈ initialFaces.faces →
      Nonempty (FaceStateDrawing (buildGraph h) initialFaces.faces outer))
    {m : ℕ} (h : FaceHistory m) : planar45 (buildGraph h) := by
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (faceStates m h).faces.card by
    rw [(faceStates m h).count]
    omega)
  obtain ⟨d⟩ := faceHistory_realization_of_initial base m h f hf
  exact ⟨d.p,d.strict⟩

theorem frozen_target_of_initial_and_edge_bound
    (base : ∀ (h : FaceHistory 0) (outer : Finset ℕ), outer ∈ initialFaces.faces →
      Nonempty (FaceStateDrawing (buildGraph h) initialFaces.faces outer))
    (edgeBound : ∀ {n : ℕ}, 4 ≤ n → ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Pt45),
      Strict45 G p → G.edgeSet.ncard + 6 ≤ 3*n) : (∀ n : ℕ, 15 ≤ n → ∀ P : Finset Pt45, universal45 n P → n < P.card) :=
  frozen_target_of_planar_histories_and_edge_bound (planar_history_of_initial base) edgeBound

end StackedFamily
