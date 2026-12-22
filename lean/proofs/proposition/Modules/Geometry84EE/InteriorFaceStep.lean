import Geometry84EE.StrictStar
import Geometry84EE.TriangleInterior
import Geometry84EE.PrefixUniqueness

namespace StackedFamily

/-- Insert a vertex in an empty bounded triangular face. Existing edges and
vertices must avoid its strict interior. -/
theorem interior_step {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    {p : Fin n → Pt45} {a b c : Fin n}
    (draw : Strict45 (G.comap Fin.castSucc) p)
    (nondegenerate : QuartetGeometry.orient (p a) (p b) (p c) ≠ 0)
    (neighbors : ∀ i : Fin n, G.Adj (Fin.last n) i.castSucc → i = a ∨ i = b ∨ i = c)
    (pointEmpty : ∀ i : Fin n, p i ∉ triangleInterior (p a) (p b) (p c))
    (edgeEmpty : ∀ i j : Fin n, G.Adj i.castSucc j.castSucc →
      Disjoint (segment ℝ (p i) (p j)) (triangleInterior (p a) (p b) (p c))) :
    Strict45 G (Fin.lastCases (triangleCenter (p a) (p b) (p c)) p) := by
  let v := triangleCenter (p a) (p b) (p c)
  have vin : v ∈ triangleInterior (p a) (p b) (p c) := triangleCenter_mem nondegenerate
  have stays (i : Fin n) (hi : G.Adj (Fin.last n) i.castSucc) {w : Pt45}
      (hw : w ∈ segment ℝ v (p i)) (hne : w ≠ p i) :
      w ∈ triangleInterior (p a) (p b) (p c) := by
    exact segment_to_corner_mem_interior vin (Or.imp (congrArg p) (Or.imp (congrArg p) (congrArg p))
      (neighbors i hi)) hw hne
  apply strict_extend_star draw
  · intro i he
    exact pointEmpty i (he ▸ vin)
  · intro i j adj h
    exact Set.disjoint_left.mp (edgeEmpty i j adj) h vin
  · intro i j hi hne hj
    exact pointEmpty j (stays i hi hj (draw.1.1.ne hne))
  · intro i j k hi hjk hij hik
    rintro ⟨w, hw, hk⟩
    by_cases same : w = p i
    · exact (draw.2 j k hjk i (same ▸ hk)).elim hij hik
    · exact Set.disjoint_left.mp (edgeEmpty j k hjk) hk (stays i hi hw same)

/-- The bounded-face step expressed directly for the last insertion of a history. -/
theorem history_interior_step {m : ℕ} (h : FaceHistory (m+1)) {p : Fin (m+4) → Pt45}
    {a b c : Fin (m+4)}
    (draw : Strict45 (buildGraph (prefixHistory h m (Nat.le_succ m))) p)
    (nondegenerate : QuartetGeometry.orient (p a) (p b) (p c) ≠ 0)
    (face : insertedNeighbors h (Fin.last m) = {a.val,b.val,c.val})
    (pointEmpty : ∀ i : Fin (m+4), p i ∉ triangleInterior (p a) (p b) (p c))
    (edgeEmpty : ∀ i j : Fin (m+4),
      (buildGraph (prefixHistory h m (Nat.le_succ m))).Adj i j →
      Disjoint (segment ℝ (p i) (p j)) (triangleInterior (p a) (p b) (p c))) :
    planar45 (buildGraph h) := by
  have eq : buildGraph (prefixHistory h m (Nat.le_succ m)) =
      (buildGraph h).comap Fin.castSucc := prefix_buildGraph (Nat.le_succ m) h
  rw [eq] at draw edgeEmpty
  have adj (i : Fin (m+4)) (hi : (buildGraph h).Adj (Fin.last (m+4)) i.castSucc) :
      i = a ∨ i = b ∨ i = c := by
    have old : i.val < (Fin.last m).val+4 := i.isLt
    have mem := (chosen_neighbor_iff_adj h (Fin.last m) i.val old).mp hi.symm
    rw [face] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    exact mem.imp Fin.ext (Or.imp Fin.ext Fin.ext)
  exact ⟨_, interior_step draw nondegenerate adj pointEmpty edgeEmpty⟩

end StackedFamily
