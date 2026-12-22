import Geometry84EE.GeneralPositionReduction
import Geometry84EE.SevenCrossing

open PlacementCounting

/-- The labeled family data needed by the counting argument. -/
structure UniversalSetObstructionFamily (n : ℕ) where
  graphs : Finset (SimpleGraph (Fin n))
  many : 2^(n - 4) * (n - 3).factorial ≤ graphs.card
  planar : ∀ G ∈ graphs, planar45 G
  unique : ∀ G ∈ graphs, ∀ H ∈ graphs, ∀ p : Fin n → Pt45,
    Strict45 G p → Strict45 H p → G = H

/-- Resolve the frozen target once the geometric graph family has been constructed. -/
theorem target_of_stacked_families
    (families : ∀ n, 15 ≤ n → UniversalSetObstructionFamily n)
    (base : Finset (Fin 15)) (baseSize : base.card = 4)
    (clique : ∀ G ∈ (families 15 le_rfl).graphs,
      ∀ a ∈ base, ∀ b ∈ base, a ≠ b → G.Adj a b) :
    (∀ n : ℕ, 15 ≤ n → ∀ P : Finset Pt45, universal45 n P → n < P.card) := by
  classical
  apply target_of_general_position_obstruction
  intro n hn q hi gen universal
  have size : (Finset.univ.image q).card = n := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  by_cases h : n = 15
  · subst n
    let f := families 15 le_rfl
    let p := fun i => (placementEquiv size i).val
    have mem (i : Fin 15) : ∃ j, q j = p i := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (placementEquiv size i).property
      exact ⟨j, hj⟩
    let j (i : Fin 15) := (mem i).choose
    have eq (i : Fin 15) : q (j i) = p i := (mem i).choose_spec
    have jp : Function.Injective j := by
      intro i k h
      exact (placementEquiv size).injective (Subtype.ext ((eq i).symm.trans ((congrArg q h).trans (eq k))))
    have gp : GeneralPosition.noThree p := by
      intro a b c hab hac hbc
      rw [← eq a, ← eq b, ← eq c]
      exact gen _ _ _ (jp.ne hab) (jp.ne hac) (jp.ne hbc)
    exact SupportBridge.fifteen_obstruction_of_family size universal gp
      f.graphs f.many f.planar base baseSize clique
      (fun G hG H hH _ hdraw hdraw' => f.unique G hG H hH _ hdraw hdraw')
  · let f := families n hn
    exact obstruction_from_family_sixteen (by omega) size universal f.graphs f.many f.planar
      (fun G hG H hH _ hdraw hdraw' => f.unique G hG H hH _ hdraw hdraw')
