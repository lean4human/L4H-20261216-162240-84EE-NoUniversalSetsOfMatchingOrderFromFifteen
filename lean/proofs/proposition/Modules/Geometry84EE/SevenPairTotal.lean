import Geometry84EE.PairSplits
import Geometry84EE.QuartetIdentity
import Geometry84EE.QuartetCounting

namespace SupportBridge
open scoped BigOperators
open QuartetGeometry

private theorem leftOf_card_eq_rightCount {V : Type*} [Fintype V] (p : V → Pt45)
    (e : V × V) : (leftOf p e).card = rightCount p e.2 e.1 := by
  unfold rightCount
  congr 1
  ext z
  simp only [leftOf,rightSide,Finset.mem_filter, Finset.mem_univ, true_and,
    orient_swap (p e.1) (p e.2), neg_lt_zero]

private theorem correction_card (p : Fin 7 → Pt45) (k : ℕ) :
    let _ := Classical.propDecidable
    ((increasingPairs (Fin 7)).filter fun e =>
      (leftOf p e).card = k ∨ (rightOf p e).card = k).card = (splitPairs p k).card := by
  classical
  dsimp only
  congr 1
  ext e
  have hl := leftOf_card_eq_rightCount p e
  have hr : (rightOf p e).card = rightCount p e.1 e.2 := rfl
  have hfilter := @Finset.mem_filter _ (fun a => (leftOf p a).card = k ∨ (rightOf p a).card = k)
    (fun _ => Classical.propDecidable _) (increasingPairs (Fin 7)) e
  rw [hfilter]
  have hinc : e ∈ increasingPairs (Fin 7) ↔ e.1 < e.2 := by
    unfold increasingPairs
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hs : e ∈ splitPairs p k ↔ e.1 < e.2 ∧
      (rightCount p e.1 e.2 = k ∨ rightCount p e.2 e.1 = k) := by
    unfold splitPairs
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [hl,hr,hinc,hs, or_comm]

theorem seven_pair_total (p : Fin 7 → Pt45)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0) :
    (∑ e ∈ increasingPairs (Fin 7), (leftOf p e).card * (rightOf p e).card) +
      6 * (supportPairs p).card + 2 * (nearPairs p).card = 126 := by
  classical
  have hdistinct : ∀ e ∈ increasingPairs (Fin 7), e.1 ≠ e.2 := by
    intro e he
    exact ((Finset.mem_filter.mp he).2).ne
  have hz := correction_card p 0
  have ho := correction_card p 1
  dsimp only at hz ho
  rw [splitPairs_zero_card (by simp) general] at hz
  rw [splitPairs_one_card (by simp) general] at ho
  have hc : (increasingPairs (Fin 7)).card = 21 := by
    unfold increasingPairs
    decide
  have h := seven_separation_total p (increasingPairs (Fin 7)) (by simp) hdistinct general
  dsimp only at h
  rw [hz,ho,hc] at h
  exact h

open scoped Classical in
theorem seven_crossing_bound_from_quartet_total (p : Fin 7 → Pt45)
    (inj : Function.Injective p)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (q : ℕ)
    (hlocal : (∑ s ∈ (Finset.univ : Finset (Fin 7)).powersetCard 4,
        ((increasingPairs (Fin 7)).filter fun e => SeparatingIncidence p e s).card)
          + q = 105) :
    9 ≤ q := by
  classical
  have hdistinct : ∀ e ∈ increasingPairs (Fin 7), e.1 ≠ e.2 := by
    intro e he
    exact ((Finset.mem_filter.mp he).2).ne
  have hd := separating_double_count p (increasingPairs (Fin 7)) hdistinct
  dsimp only at hd
  have hpair := seven_pair_total p general
  rw [hd] at hpair
  have hidentity : q + 21 = 6 * (supportPairs p).card + 2 * (nearPairs p).card := by omega
  have hthird : ∀ a b : Fin 7, ∃ c, c ≠ a ∧ c ≠ b := by decide
  have hs : 3 ≤ (supportPairs p).card := three_supports inj hthird general
  have hn := nearPairs_lower_of_card (p := p) (by simp) inj general
  apply seven_quartets_of_edge_counts _ _ _ hs hidentity
  · intro h
    rw [h] at hn
    exact hn
  · intro h
    rw [h] at hn
    exact hn

end SupportBridge
