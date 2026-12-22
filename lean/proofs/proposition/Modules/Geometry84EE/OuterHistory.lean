import Geometry84EE.OuterFaceStep
import Geometry84EE.PrefixUniqueness

namespace StackedFamily

/-- If the last history step inserts into a prescribed outer face, then it
has a strict realization with the child opposite the omitted old vertex
as its outer face. -/
theorem history_exterior_step {m : ℕ} (h : FaceHistory (m+1)) {p : Fin (m+4) → Pt45}
    {a b c : Fin (m+4)}
    (draw : Strict45 (buildGraph (prefixHistory h m (Nat.le_succ m))) p)
    (outer : OuterTriangle p a b c)
    (face : insertedNeighbors h (Fin.last m) = {a.val,b.val,c.val}) :
    ∃ q : Fin (m+1+4) → Pt45, Strict45 (buildGraph h) q ∧
      OuterTriangle q (Fin.last (m+4)) b.castSucc c.castSucc := by
  have draw' : Strict45 ((buildGraph h).comap Fin.castSucc) p := by
    have eq : buildGraph (prefixHistory h m (Nat.le_succ m)) =
        (buildGraph h).comap Fin.castSucc := prefix_buildGraph (Nat.le_succ m) h
    rwa [← eq]
  have adj (i : Fin (m+4)) (hi : (buildGraph h).Adj (Fin.last (m+4)) i.castSucc) :
      i = a ∨ i = b ∨ i = c := by
    have old : i.val < (Fin.last m).val+4 := i.isLt
    have mem := (chosen_neighbor_iff_adj h (Fin.last m) i.val old).mp hi.symm
    rw [face] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    exact mem.imp Fin.ext (Or.imp Fin.ext Fin.ext)
  exact ⟨_, exterior_step draw' outer adj⟩

end StackedFamily
