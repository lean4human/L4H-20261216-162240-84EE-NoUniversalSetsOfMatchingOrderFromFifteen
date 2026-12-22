import Geometry84EE.PlacementCounting
import Geometry84EE.Perturbation

/-- The obstruction may be established on an indexed general-position set
of exactly n distinct sites. The perturbation preserves all graph drawings
simultaneously, even if the original universal set has collinear triples. -/
theorem target_of_general_position_obstruction
    (obstruction : ∀ (n : ℕ), 15 ≤ n → ∀ q : Fin n → Pt45,
      Function.Injective q → GeneralPosition.noThree q →
      ¬ universal45 n (Finset.univ.image q)) :
    (∀ n : ℕ, 15 ≤ n → ∀ P : Finset Pt45, universal45 n P → n < P.card) := by
  classical
  intro n hn P hP
  have lower := universal45_card_lower hP
  by_contra! h
  have exactCard : P.card = n := le_antisymm h lower
  obtain ⟨Q, _, hu, q, hi, gen, hQ⟩ := GeneralPosition.universal45_general_position hP
  subst Q
  let e : Fin n ≃ Fin P.card := Fin.castOrderIso exactCard.symm |>.toEquiv
  have hgen : GeneralPosition.noThree (q ∘ e) := by
    intro i j k hij hik hjk
    exact gen _ _ _ (fun eq => hij (e.injective eq)) (fun eq => hik (e.injective eq))
      (fun eq => hjk (e.injective eq))
  have images : Finset.univ.image (q ∘ e) = Finset.univ.image q := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨e.symm j,by simp⟩
  exact obstruction n hn (q ∘ e) (hi.comp e.injective) hgen (images.symm ▸ hu)
