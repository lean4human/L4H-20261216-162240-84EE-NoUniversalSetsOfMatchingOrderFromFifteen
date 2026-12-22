import Geometry84EE.QuartetPermutations
import Geometry84EE.PlacementCounting
import Geometry84EE.AffineQuartet

open QuartetGeometry PlacementCounting

noncomputable local instance propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- A four-set that admits a crossing consists exactly of the endpoints
of two disjoint intersecting segments. -/
def crossingFour (q : Fin 15 → Pt45) (s : Finset (Fin 15)) : Prop :=
  ∃ a b c d, s = {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
    b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (segment ℝ (q a) (q b) ∩ segment ℝ (q c) (q d)).Nonempty

private theorem crossingFour_excludes_clique {G : SimpleGraph (Fin 15)}
    {base : Finset (Fin 15)} (clique : ∀ a ∈ base, ∀ b ∈ base, a ≠ b → G.Adj a b)
    {q : Fin 15 → Pt45} {p : Equiv.Perm (Fin 15)}
    (h : crossingFour q (base.image p)) : ¬ Strict45 G (q ∘ p) := by
  classical
  obtain ⟨a, b, c, d, hs, hab, hac, had, hbc, hbd, hcd, z, hz⟩ := h
  have mem (x : Fin 15) (hx : x ∈ base.image p) : p.symm x ∈ base := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simpa using hi
  have ha := mem a (by simp [hs])
  have hb := mem b (by simp [hs])
  have hc := mem c (by simp [hs])
  have hd := mem d (by simp [hs])
  have adjAB := clique _ ha _ hb (p.symm.injective.ne hab)
  have adjCD := clique _ hc _ hd (p.symm.injective.ne hcd)
  have different : s(p.symm a, p.symm b) ≠ s(p.symm c, p.symm d) := by
    intro he
    have hmem : p.symm a ∈ s(p.symm c, p.symm d) := he ▸ Sym2.mem_mk_left _ _
    exact (Sym2.mem_iff.mp hmem).elim (p.symm.injective.ne hac) (p.symm.injective.ne had)
  intro draw
  have hcross : z ∈ segment ℝ ((q ∘ p) (p.symm a)) ((q ∘ p) (p.symm b)) ∩
      segment ℝ ((q ∘ p) (p.symm c)) ((q ∘ p) (p.symm d)) := by
    simpa using hz
  obtain ⟨i, ⟨hiAB, hiCD⟩, _⟩ := draw.1.2 _ _ _ _ adjAB adjCD different hcross
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hiAB hiCD
  rcases hiAB with hi | hi <;> rcases hiCD with hj | hj
  · exact (p.symm.injective.ne hac) (hi.symm.trans hj)
  · exact (p.symm.injective.ne had) (hi.symm.trans hj)
  · exact (p.symm.injective.ne hbc) (hi.symm.trans hj)
  · exact (p.symm.injective.ne hbd) (hi.symm.trans hj)

/-- The fifteen-site counting argument, conditional on the geometric
seven-subset bound and the labeled planar family with a fixed four-clique. -/
theorem obstruction_at_fifteen_of_crossing_quartets {P : Finset Pt45}
    (size : P.card = 15) (universal : universal45 15 P)
    (family : Finset (SimpleGraph (Fin 15)))
    (many : 2^11 * (12 : ℕ).factorial ≤ family.card)
    (planar : ∀ G ∈ family, planar45 G)
    (base : Finset (Fin 15)) (baseSize : base.card = 4)
    (clique : ∀ G ∈ family, ∀ a ∈ base, ∀ b ∈ base, a ≠ b → G.Adj a b)
    (localBound : ∀ t ∈ (Finset.univ : Finset (Fin 15)).powersetCard 7,
      9 ≤ ((t.powersetCard 4).filter (crossingFour
        (fun i => (placementEquiv size i).val))).card)
    (unique : ∀ G ∈ family, ∀ H ∈ family, ∀ p : Equiv.Perm (Fin 15),
      Strict45 G (fun i => (placementEquiv size (p i)).val) →
      Strict45 H (fun i => (placementEquiv size (p i)).val) → G = H) : False := by
  classical
  let q := fun i => (placementEquiv size i).val
  let selected := ((Finset.univ : Finset (Fin 15)).powersetCard 4).filter (crossingFour q)
  have sub : selected ⊆ (Finset.univ : Finset (Fin 15)).powersetCard 4 :=
    Finset.filter_subset _ _
  have inside (t : Finset (Fin 15)) :
      (selected.filter (· ⊆ t)) = (t.powersetCard 4).filter (crossingFour q) := by
    ext s
    simp only [selected, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  have count : 351 ≤ selected.card :=
    fifteen_quartets_of_seven (Finset.card_univ (α := Fin 15)) sub
      (fun t ht => (inside t).symm ▸ localBound t ht)
  let forbidden := (Finset.univ : Finset (Equiv.Perm (Fin 15))).filter
    (fun (p : Equiv.Perm (Fin 15)) => base.image p ∈ selected)
  refine obstruction_at_fifteen_from_quarter size universal family many planar forbidden
    (quarter_of_fifteen_of_four_sets base baseSize selected sub count) ?_ unique
  intro G hG p hp
  have forbiddenQuartet := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2
  exact crossingFour_excludes_clique (clique G hG) forbiddenQuartet
