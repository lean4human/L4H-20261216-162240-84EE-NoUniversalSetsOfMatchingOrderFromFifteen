import Geometry84EE.Perturbation
import Geometry84EE.GraphHistory

namespace StackedFamily

/-- Two strict drawings at the same placement can be united if all edges
on which they differ are incident with a single shared vertex. -/
theorem strict_sup_of_differences_at_vertex {n : ℕ} {G H : SimpleGraph (Fin n)}
    {p : Fin n → Pt45} (hG : Strict45 G p) (hH : Strict45 H p)
    (v : Fin n) (agree : ∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ H.Adj a b)) :
    Strict45 (G ⊔ H) p := by
  obtain ⟨hinj, hvG, heG⟩ := GeneralPosition.separated_of_strict hG
  obtain ⟨_, hvH, heH⟩ := GeneralPosition.separated_of_strict hH
  apply GeneralPosition.strict_of_separated
  refine ⟨hinj, ?_, ?_⟩
  · rintro a b w (hab | hab) hwa hwb
    · exact hvG a b w hab hwa hwb
    · exact hvH a b w hab hwa hwb
  · intro a b c d hab hcd hac had hbc hbd
    change G.Adj a b ∨ H.Adj a b at hab
    change G.Adj c d ∨ H.Adj c d at hcd
    by_cases av : a = v
    · subst a
      have h := agree c d hac.symm had.symm
      rcases hab with h₁ | h₁
      · exact heG _ _ _ _ h₁ (hcd.elim id h.mpr) hac had hbc hbd
      · exact heH _ _ _ _ h₁ (hcd.elim h.mp id) hac had hbc hbd
    by_cases bv : b = v
    · subst b
      have h := agree c d hbc.symm hbd.symm
      rcases hab with h₁ | h₁
      · exact heG _ _ _ _ h₁ (hcd.elim id h.mpr) hac had hbc hbd
      · exact heH _ _ _ _ h₁ (hcd.elim h.mp id) hac had hbc hbd
    have h := agree a b av bv
    rcases hcd with h₂ | h₂
    · exact heG _ _ _ _ (hab.elim id h.mpr) h₂ hac had hbc hbd
    · exact heH _ _ _ _ (hab.elim h.mp id) h₂ hac had hbc hbd

/-- The planar edge bound excludes distinct saturated graphs when all their
differences are incident with one vertex and the placement is fixed. -/
theorem strict_eq_of_saturated_and_differences_at_vertex {n : ℕ}
    (bound : ∀ (K : SimpleGraph (Fin n)) (q : Fin n → Pt45),
      Strict45 K q → K.edgeSet.ncard + 6 ≤ 3 * n)
    {G H : SimpleGraph (Fin n)} {p : Fin n → Pt45} (hG : Strict45 G p) (hH : Strict45 H p)
    (satG : G.edgeSet.ncard + 6 = 3 * n) (satH : H.edgeSet.ncard + 6 = 3 * n)
    (v : Fin n) (agree : ∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ H.Adj a b)) :
    G = H := by
  classical
  have hu := bound (G ⊔ H) p (strict_sup_of_differences_at_vertex hG hH v agree)
  have leG : G.edgeSet ⊆ (G ⊔ H).edgeSet := SimpleGraph.edgeSet_mono le_sup_left
  have leH : H.edgeSet ⊆ (G ⊔ H).edgeSet := SimpleGraph.edgeSet_mono le_sup_right
  have eqG : (G ⊔ H).edgeSet = G.edgeSet :=
    (Set.eq_of_subset_of_ncard_le leG (by omega)).symm
  have eqH : (G ⊔ H).edgeSet = H.edgeSet :=
    (Set.eq_of_subset_of_ncard_le leH (by omega)).symm
  exact SimpleGraph.edgeSet_injective (eqG.symm.trans eqH)
