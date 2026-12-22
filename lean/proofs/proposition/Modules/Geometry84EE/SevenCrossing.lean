import Geometry84EE.QuartetGlobalSum
import Geometry84EE.SevenPairTotal
import Geometry84EE.FifteenObstruction
import Geometry84EE.Perturbation

namespace SupportBridge
open QuartetGeometry
open scoped Classical

/-- Every seven-point configuration in general position has at least nine crossing four-sets. -/
theorem seven_crossing_bound (p : Fin 7 → Pt45)
    (inj : Function.Injective p)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0) :
    9 ≤ (((Finset.univ : Finset (Fin 7)).powersetCard 4).filter (quartetCrossing p)).card := by
  apply seven_crossing_bound_from_quartet_total p inj general
  have h := sum_incidences_add_crossing p general
  calc
    _ = ((Finset.univ : Finset (Fin 7)).powersetCard 4).card * 3 := h
    _ = 105 := by rw [Finset.card_powersetCard]; rfl

/-- The three pairing choices are equivalent to allowing an arbitrary ordering of the endpoints. -/
theorem quartetCrossing_fin15_iff (p : Fin 15 → Pt45) (s : Finset (Fin 15)) :
    quartetCrossing p s ↔ crossingFour p s := by
  constructor
  · rintro ⟨a,b,c,d,hs,hab,hac,had,hbc,hbd,hcd,h⟩
    have mem (j : Fin 15) : j ∈ s ↔ j = a ∨ j = b ∨ j = c ∨ j = d := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        Iff.of_eq (congrArg (fun t : Finset (Fin 15) => j ∈ t) hs)
    rcases h with h | h | h
    · refine ⟨a,b,c,d,?_,hab,hac,had,hbc,hbd,hcd,h⟩
      ext j
      simpa only [Finset.mem_insert, Finset.mem_singleton] using mem j
    · refine ⟨a,c,b,d,?_,hac,hab,had,hbc.symm,hcd,hbd,h⟩
      ext j
      simp only [mem, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · refine ⟨a,d,b,c,?_,had,hab,hac,hbd.symm,hcd.symm,hbc,h⟩
      ext j
      simp only [mem, Finset.mem_insert, Finset.mem_singleton]
      tauto
  · rintro ⟨a,b,c,d,hs,hab,hac,had,hbc,hbd,hcd,h⟩
    refine ⟨a,b,c,d,?_,hab,hac,had,hbc,hbd,hcd,Or.inl h⟩
    ext j
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      Iff.of_eq (congrArg (fun t : Finset (Fin 15) => j ∈ t) hs)

/-- Transfer the seven-point bound to every seven-subset of a fifteen-site configuration. -/
theorem seven_subsets_crossing_bound (p : Fin 15 → Pt45) (inj : Function.Injective p)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0)
    (t : Finset (Fin 15)) (ht : t.card = 7) :
    9 ≤ ((t.powersetCard 4).filter (crossingFour p)).card := by
  let f := t.orderEmbOfFin ht
  apply (seven_crossing_bound (p ∘ f) (inj.comp f.injective) (fun _ _ _ h₁ h₂ h₃ =>
    general _ _ _ (f.injective.ne h₁) (f.injective.ne h₂) (f.injective.ne h₃))).trans
  refine Finset.card_le_card_of_injOn (fun s => s.map f.toEmbedding) ?_ ?_
  · intro s hs
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.orderEmbOfFin_mem t ht i
    · rw [Finset.card_map]
      exact (Finset.mem_powersetCard.mp hs).2
    · apply (quartetCrossing_fin15_iff p _).mp
      obtain ⟨a,b,c,d,he,hab,hac,had,hbc,hbd,hcd,h⟩ := hc
      refine ⟨f a,f b,f c,f d,?_,f.injective.ne hab,f.injective.ne hac,f.injective.ne had,
        f.injective.ne hbc,f.injective.ne hbd,f.injective.ne hcd,h⟩
      rw [he]
      simp only [Finset.map_insert, Finset.map_singleton]
      ext j
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rfl
  · intro s _ u _ h
    exact Finset.map_injective f.toEmbedding h

/-- The fifteen-point obstruction given the labeled family and its placement uniqueness. -/
theorem fifteen_obstruction_of_family {P : Finset Pt45}
    (size : P.card = 15) (universal : universal45 15 P)
    (general : GeneralPosition.noThree (fun i => (PlacementCounting.placementEquiv size i).val))
    (family : Finset (SimpleGraph (Fin 15))) (many : 2^11 * (12 : ℕ).factorial ≤ family.card)
    (planar : ∀ G ∈ family, planar45 G)
    (base : Finset (Fin 15)) (baseSize : base.card = 4)
    (clique : ∀ G ∈ family, ∀ a ∈ base, ∀ b ∈ base, a ≠ b → G.Adj a b)
    (unique : ∀ G ∈ family, ∀ H ∈ family, ∀ p : Equiv.Perm (Fin 15),
      Strict45 G (fun i => (PlacementCounting.placementEquiv size (p i)).val) →
      Strict45 H (fun i => (PlacementCounting.placementEquiv size (p i)).val) → G = H) :
    False := by
  apply obstruction_at_fifteen_of_crossing_quartets size universal family many planar base baseSize
    clique _ unique
  intro t ht
  apply seven_subsets_crossing_bound _ _ general t (Finset.mem_powersetCard.mp ht).2
  intro i j hij
  exact (PlacementCounting.placementEquiv size).injective (Subtype.ext hij)

end SupportBridge
