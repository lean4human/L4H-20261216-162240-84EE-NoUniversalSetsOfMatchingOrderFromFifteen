import Mathlib

open scoped BigOperators

/-- In a seven-point configuration, the separating-pair identity and
the first-layer bounds from deleting each hull vertex imply nine convex quartets. -/
theorem seven_quartets_of_edge_counts (hull nearHull convex : ℕ)
    (hullAtLeastThree : 3 ≤ hull)
    (separations : convex + 21 = 6 * hull + 2 * nearHull)
    (triangle : hull = 3 → 6 ≤ nearHull)
    (quadrilateral : hull = 4 → 4 ≤ nearHull) : 9 ≤ convex := by
  rcases eq_or_ne hull 3 with h | h
  · have hn := triangle h
    omega
  rcases eq_or_ne hull 4 with h' | h'
  · have hn := quadrilateral h'
    omega
  omega

/-- Count incidences between selected four-sets and all seven-sets on a
fifteen-element ground set. A certificate of nine selected four-sets
inside each seven-set gives at least 351 selected four-sets overall. -/
theorem fifteen_quartets_of_seven {α : Type*} [DecidableEq α]
    {s : Finset α} (size : s.card = 15) {selected : Finset (Finset α)}
    (hselected : selected ⊆ s.powersetCard 4)
    (localBound : ∀ t ∈ s.powersetCard 7,
      9 ≤ (selected.filter (· ⊆ t)).card) :
    351 ≤ selected.card := by
  classical
  have incidences :
      (∑ t ∈ s.powersetCard 7, (selected.filter (· ⊆ t)).card) =
        ∑ q ∈ selected, ((s.powersetCard 7).filter (q ⊆ ·)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have perQuartet : ∀ q ∈ selected, ((s.powersetCard 7).filter (q ⊆ ·)).card = 165 := by
    intro q hq
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (hselected hq)
    rw [Finset.card_filter_powersetCard_subset q s 7 hsub (by omega), size, hcard]
    decide
  have hcount : (∑ _t ∈ s.powersetCard 7, (9 : ℕ)) ≤
      ∑ t ∈ s.powersetCard 7, (selected.filter (· ⊆ t)).card :=
    Finset.sum_le_sum localBound
  rw [incidences, show (∑ q ∈ selected, ((s.powersetCard 7).filter (q ⊆ ·)).card) =
    ∑ _q ∈ selected, (165 : ℕ) from Finset.sum_congr rfl perQuartet] at hcount
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, size] at hcount
  have hchoose : (15 : ℕ).choose 7 = 6435 := by decide
  rw [hchoose] at hcount
  norm_num at hcount
  omega

/-- For the order-fifteen obstruction, 351 quartets provide more than
a quarter of the permutations when each quartet is the initial set of
exactly 4!·11! permutations. -/
theorem quarter_of_fifteen_permutations (k : ℕ) (hk : 351 ≤ k) :
    (15 : ℕ).factorial ≤ 4 * (k * (4 : ℕ).factorial * (11 : ℕ).factorial) := by
  norm_num at *
  omega
