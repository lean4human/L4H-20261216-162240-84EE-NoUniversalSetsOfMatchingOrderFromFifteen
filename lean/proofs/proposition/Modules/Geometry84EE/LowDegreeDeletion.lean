import Geometry84EE.PrefixUniqueness

namespace StackedFamily

open SimpleGraph Finset

/-- Restriction to the complement of a vertex removes exactly its degree
many edges, with the remaining vertices reindexed by Fin. -/
theorem card_edgeFinset_comap_succAbove {n : ℕ} (G : SimpleGraph (Fin (n+1))) (x : Fin (n+1)) :
    (G.comap x.succAbove).edgeSet.ncard = G.edgeSet.ncard - (by classical exact G.degree x) := by
  classical
  let f (i : Fin n) : ↥({x}ᶜ : Set (Fin (n+1))) :=
    ⟨x.succAbove i, (fun he => x.succAbove_ne i he)⟩
  have inj : Function.Injective f :=
    fun i j h => x.succAbove_right_injective (congrArg Subtype.val h)
  have surj : Function.Surjective f := by
    intro y
    have hy : y.val ∈ Set.range x.succAbove := x.range_succAbove.symm ▸ y.property
    obtain ⟨i, hi⟩ := hy
    exact ⟨i,Subtype.ext hi⟩
  let iso : (G.comap x.succAbove) ≃g (G.induce ({x}ᶜ : Set (Fin (n+1)))) :=
    ⟨Equiv.ofBijective f ⟨inj,surj⟩, fun {_ _} => Iff.rfl⟩
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, iso.card_edgeFinset_eq,
    card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- Lift a planar edge bound for graphs with at least two neighbors at each
vertex to all strict drawings by deleting low-degree vertices. -/
theorem strict_edge_bound_of_two_neighbors
    (bound : ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Pt45),
      Strict45 G p → (∀ v : Fin n, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b) →
        G.edgeSet.ncard + 6 ≤ 3*n) (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (p : Fin n → Pt45) (draw : Strict45 G p) :
    G.edgeSet.ncard + 6 ≤ 3 * n := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n < 3
    · have hs : n = 2 := by omega
      subst n
      have hc := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin, show (2+1 : ℕ).choose 2 = 3 by decide] at hc
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    · by_cases neighbors : ∀ v : Fin (n+1), ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b
      · exact bound _ (Nat.succ_pos n) G p draw neighbors
      · push Not at neighbors
        obtain ⟨x, hx⟩ := neighbors
        have deg : G.degree x ≤ 1 := by
          rw [← G.card_neighborFinset_eq_degree]
          apply Finset.card_le_one.mpr
          intro a ha b hb
          exact hx a b (G.mem_neighborFinset x a |>.mp ha) (G.mem_neighborFinset x b |>.mp hb)
        let e : Fin n ↪ Fin (n+1) := ⟨x.succAbove,x.succAbove_right_injective⟩
        have draw' := strict_comap_embedding draw e
        have hnew := ih (by omega) (G.comap x.succAbove) (p ∘ x.succAbove) draw'
        rw [card_edgeFinset_comap_succAbove G x] at hnew
        omega

end StackedFamily
