import Geometry84EE.FamilyReduction
import Geometry84EE.PrefixUniqueness

namespace StackedFamily

/-- The two geometric statements needed to connect the counted history family
to the frozen universal-set obstruction. -/
theorem frozen_target_of_planar_histories_and_edge_bound
    (drawHistories : ∀ {m : ℕ} (h : FaceHistory m), planar45 (buildGraph h))
    (edgeBound : ∀ {n : ℕ}, 4 ≤ n → ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Pt45),
      Strict45 G p → G.edgeSet.ncard + 6 ≤ 3*n) :
    (∀ n : ℕ, 15 ≤ n → ∀ P : Finset Pt45, universal45 n P → n < P.card) := by
  classical
  let familyAt (m : ℕ) : UniversalSetObstructionFamily (m+4) :=
    { graphs := graphFamily m
      many := by
        rw [graphFamily_card, show m+4-4=m by omega, show m+4-3=m+1 by omega]
      planar := by
        intro G hG
        obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hG
        exact drawHistories h
      unique := by
        intro G hG H hH p hDrawG hDrawH
        exact graphFamily_unique_of_edge_bound edgeBound hG hH p hDrawG hDrawH }
  let family (n : ℕ) (hn : 15 ≤ n) : UniversalSetObstructionFamily n :=
    if eq : n = 15 then eq.symm ▸ familyAt 11
    else (show n-4+4 = n by omega) ▸ familyAt (n-4)
  let base : Finset (Fin 15) := {0,1,2,3}
  apply target_of_stacked_families family base (by decide)
  intro G hG a ha b hb hab
  have hFamily : (family 15 le_rfl).graphs = graphFamily 11 := by
    simp only [family, dite_eq_left rfl]
    rfl
  rw [hFamily] at hG
  have aLt : a.val < 4 := by
    change a ∈ ({0,1,2,3} : Finset (Fin 15)) at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  have bLt : b.val < 4 := by
    change b ∈ ({0,1,2,3} : Finset (Fin 15)) at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  exact graphFamily_base_clique hG aLt bLt hab

end StackedFamily
