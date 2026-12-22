import Geometry84EE.SeparationFibers

namespace SupportBridge

open QuartetGeometry
open scoped BigOperators

/-- Commuting the finite incidence sums matches the two counting directions. -/
theorem separating_double_count {V : Type*} [Fintype V]
    (p : V → Pt45) (pairs : Finset (V × V))
    (distinct : ∀ e ∈ pairs, e.1 ≠ e.2) :
    let _ := Classical.decEq V
    let _ := Classical.propDecidable
    ∑ e ∈ pairs, (leftOf p e).card * (rightOf p e).card =
      ∑ s ∈ (Finset.univ : Finset V).powersetCard 4,
        (pairs.filter fun e => SeparatingIncidence p e s).card := by
  classical
  dsimp only
  calc
    _ = ∑ e ∈ pairs, (((Finset.univ : Finset V).powersetCard 4).filter
        (SeparatingIncidence p e)).card :=
      Finset.sum_congr rfl (fun e he => (separation_fiber_card p e (distinct e he)).symm)
    _ = _ := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm (s := pairs) (t := (Finset.univ : Finset V).powersetCard 4)]

end SupportBridge
