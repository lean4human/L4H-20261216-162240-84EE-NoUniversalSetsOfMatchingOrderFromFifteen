import Geometry84EE.FixedPlacement
import Geometry84EE.HistoryEdgeCount

namespace StackedFamily

/-- Restrict a drawing to the selected vertices. -/
theorem strict_comap_embedding {m n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin n → Pt45} (h : Strict45 G p) (e : Fin m ↪ Fin n) :
    Strict45 (G.comap e) (p ∘ e) := by
  obtain ⟨hi, hv, he⟩ := GeneralPosition.separated_of_strict h
  apply GeneralPosition.strict_of_separated
  exact ⟨fun a b hne => hi _ _ (e.injective.ne hne),
    fun a b c hab hca hcb => hv _ _ _ hab (e.injective.ne hca) (e.injective.ne hcb),
    fun a b c d hab hcd hac had hbc hbd =>
      he _ _ _ _ hab hcd (e.injective.ne hac) (e.injective.ne had)
        (e.injective.ne hbc) (e.injective.ne hbd)⟩

def prefixHistory {m : ℕ} (h : FaceHistory m) (r : ℕ) (hr : r ≤ m) : FaceHistory r :=
  fun i => h (i.castLE hr)

theorem prefix_buildGraph {m r : ℕ} (hr : r ≤ m) (h : FaceHistory m) :
    buildGraph (prefixHistory h r hr) =
      (buildGraph h).comap (Fin.castLE (by omega : r + 4 ≤ m + 4)) := by
  ext a b
  have earlier (u v : Fin (r + 4)) :
      earlierAdj (prefixHistory h r hr) u v ↔
        earlierAdj h (u.castLE (by omega : r + 4 ≤ m + 4))
          (v.castLE (by omega : r + 4 ≤ m + 4)) := by
    unfold earlierAdj
    simp only [Fin.val_castLE, and_congr_right_iff]
    intro _
    constructor
    · rintro (small | ⟨i,hi,hmem⟩)
      · exact Or.inl small
      · exact Or.inr ⟨i.castLE hr,hi,hmem⟩
    · rintro (small | ⟨i,hi,hmem⟩)
      · exact Or.inl small
      · have hi' : i.val < r := by have := v.isLt; omega
        exact Or.inr ⟨⟨i.val,hi'⟩,hi,hmem⟩
  exact or_congr (earlier a b) (earlier b a)

private theorem chosenFace_eq_of_prefix {m : ℕ} {h k : FaceHistory m} (i : Fin m)
    (historyAgree : ∀ j : Fin m, j.val ≤ i.val → h j = k j) :
    insertedNeighbors h i = insertedNeighbors k i := by
  unfold insertedNeighbors
  have eq : (fun a : Fin i.val => h ⟨a.val, by omega⟩) =
      (fun a : Fin i.val => k ⟨a.val, by omega⟩) := by
    funext a
    apply historyAgree
    exact a.isLt.le
  rw [eq, historyAgree i le_rfl]

private theorem prefix_agree_except_last {m : ℕ} {h k : FaceHistory m} (i : Fin m)
    (prev : ∀ j : Fin m, j.val < i.val → h j = k j)
    (a b : Fin (i.val+1+4)) (ha : a.val ≠ i.val+4) (hb : b.val ≠ i.val+4) :
    (buildGraph (prefixHistory h (i.val+1) (by omega))).Adj a b ↔
      (buildGraph (prefixHistory k (i.val+1) (by omega))).Adj a b := by
  let r := i.val+1
  have hr : r ≤ m := by dsimp [r]; omega
  have agreeEarlier (u v : Fin (r+4)) (hv : v.val ≠ i.val+4) :
      earlierAdj (prefixHistory h r hr) u v ↔ earlierAdj (prefixHistory k r hr) u v := by
    unfold earlierAdj
    apply and_congr_right'
    apply or_congr_right
    apply exists_congr
    intro j
    by_cases hj : j.val+4 = v.val
    · have hjlt : j.val < i.val := by have := j.isLt; dsimp [r] at this; omega
      have eq : insertedNeighbors (prefixHistory h r hr) j =
          insertedNeighbors (prefixHistory k r hr) j := by
        apply chosenFace_eq_of_prefix
        intro l hl
        exact prev (l.castLE hr) (lt_of_le_of_lt hl hjlt)
      simp [hj, eq]
    · simp [hj]
  exact or_congr (agreeEarlier a b hb) (agreeEarlier b a ha)

/-- At the first differing insertion, take the union of the two strict drawings. -/
theorem history_eq_of_strict_drawings
    (edgeBound : ∀ {n : ℕ}, 4 ≤ n → ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Pt45),
      Strict45 G p → G.edgeSet.ncard + 6 ≤ 3*n)
    {m : ℕ} {h k : FaceHistory m} {p : Fin (m+4) → Pt45}
    (hG : Strict45 (buildGraph h) p) (hH : Strict45 (buildGraph k) p) : h = k := by
  funext i
  have historyEqual : ∀ (r : ℕ) (j : Fin m), j.val = r → h j = k j := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | h idx ih =>
      intro j hj
      subst idx
      have prev (i : Fin m) (hi : i.val < j.val) : h i = k i := ih _ hi i rfl
      let r := j.val + 1
      have hr : r ≤ m := by dsimp [r]; omega
      let h' := prefixHistory h r hr
      let k' := prefixHistory k r hr
      let e : Fin (r+4) ↪ Fin (m+4) := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
      have drawingH : Strict45 (buildGraph h') (p ∘ e) := by
        rw [show buildGraph h' = (buildGraph h).comap e from prefix_buildGraph hr h]
        exact strict_comap_embedding hG e
      have drawingK : Strict45 (buildGraph k') (p ∘ e) := by
        rw [show buildGraph k' = (buildGraph k).comap e from prefix_buildGraph hr k]
        exact strict_comap_embedding hH e
      let v : Fin (r+4) := ⟨j.val+4, by dsimp [r]; omega⟩
      have eq := strict_eq_of_saturated_and_differences_at_vertex
        (edgeBound (by omega)) drawingH drawingK (buildGraph_edge_count h') (buildGraph_edge_count k') v
        (fun a b ha hb => prefix_agree_except_last j prev a b
          (fun he => ha (Fin.ext he)) (fun he => hb (Fin.ext he)))
      have heq := buildGraph_injective r eq
      exact congrFun heq (⟨j.val, by dsimp [r]; omega⟩ : Fin r)
  exact historyEqual i.val i rfl

/-- A prescribed placement supports at most one member of the labeled family. -/
theorem graphFamily_unique_of_edge_bound
    (edgeBound : ∀ {n : ℕ}, 4 ≤ n → ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Pt45),
      Strict45 G p → G.edgeSet.ncard + 6 ≤ 3*n)
    {m : ℕ} {G H : SimpleGraph (Fin (m+4))} (g : G ∈ graphFamily m) (h : H ∈ graphFamily m)
    (p : Fin (m+4) → Pt45) (drawG : Strict45 G p) (drawH : Strict45 H p) : G = H := by
  classical
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp g
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h
  exact congrArg buildGraph (history_eq_of_strict_drawings edgeBound drawG drawH)

end StackedFamily
