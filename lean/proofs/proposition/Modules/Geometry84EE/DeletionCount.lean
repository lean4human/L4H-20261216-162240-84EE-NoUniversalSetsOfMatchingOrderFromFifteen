import Mathlib

open scoped BigOperators

/-- Distinct deleted vertices expose disjoint families of newly supporting
edges. If each of the h supporting vertices exposes at least 5-h edges,
there are at least h(5-h) distinct newly supporting edges overall. -/
theorem near_hull_bound {V E : Type*} [DecidableEq E]
    (hullVertices : Finset V) (nearEdges : Finset E) (exposed : V → Finset E) (h : ℕ)
    (enoughVertices : h ≤ hullVertices.card)
    (localCount : ∀ v ∈ hullVertices, 5 - h ≤ (exposed v).card)
    (contained : ∀ v ∈ hullVertices, exposed v ⊆ nearEdges)
    (disjoint : (↑hullVertices : Set V).PairwiseDisjoint exposed) :
    h * (5 - h) ≤ nearEdges.card := by
  classical
  calc
    h * (5 - h) ≤ hullVertices.card * (5 - h) := Nat.mul_le_mul_right _ enoughVertices
    _ = ∑ _v ∈ hullVertices, (5 - h) := by simp
    _ ≤ ∑ v ∈ hullVertices, (exposed v).card := Finset.sum_le_sum localCount
    _ = (hullVertices.biUnion exposed).card := (Finset.card_biUnion disjoint).symm
    _ ≤ nearEdges.card := Finset.card_le_card (Finset.biUnion_subset.mpr contained)
