import Geometry84EE.SupportExistence
import Geometry84EE.DeletionCount

namespace SupportBridge

open QuartetGeometry

/-- A newly supporting oriented pair after deletion has the deleted point
strictly on its right and all surviving non-endpoints on its left. -/
def Exposed {V : Type*} (p : V → Pt45) (v : V) (e : V × V) : Prop :=
  e.1 ≠ e.2 ∧ v ≠ e.1 ∧ v ≠ e.2 ∧
    orient (p e.1) (p e.2) (p v) < 0 ∧
    ∀ w, w ≠ e.1 → w ≠ e.2 → w ≠ v → 0 < orient (p e.1) (p e.2) (p w)

theorem exposed_iff_support_after_deletion {V : Type*} {p : V → Pt45} {v : V}
    {e : V × V} (ha : e.1 ≠ v) (hb : e.2 ≠ v)
    (hne : orient (p e.1) (p e.2) (p v) ≠ 0) :
    Exposed p v e ↔
      Supporting (fun x : {w : V // w ≠ v} => p x.val) ⟨e.1,ha⟩ ⟨e.2,hb⟩ ∧
        ¬ Supporting p e.1 e.2 := by
  constructor
  · rintro ⟨he,hva,hvb,hn,hs⟩
    refine ⟨⟨fun eq => he (congrArg Subtype.val eq), ?_⟩, ?_⟩
    · intro w hwa hwb
      exact hs w.val (fun h => hwa (Subtype.ext h)) (fun h => hwb (Subtype.ext h)) w.property
    · intro h
      exact (not_lt_of_ge (h.2 v hva hvb).le) hn
  · rintro ⟨⟨hneq,hpos⟩,hns⟩
    have he : e.1 ≠ e.2 := fun eq => hneq (Subtype.ext eq)
    have leftOf (w : V) (hwa : w ≠ e.1) (hwb : w ≠ e.2) (hwv : w ≠ v) :
        0 < orient (p e.1) (p e.2) (p w) :=
      hpos ⟨w,hwv⟩ (fun eq => hwa (congrArg Subtype.val eq))
        (fun eq => hwb (congrArg Subtype.val eq))
    refine ⟨he,ha.symm,hb.symm,?_,leftOf⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exfalso
      apply hns
      refine ⟨he, fun w hwa hwb => ?_⟩
      by_cases hwv : w = v
      · simpa only [hwv] using h
      · exact leftOf w hwa hwb hwv

theorem exposed_unique {V : Type*} {p : V → Pt45} {v w : V} {e : V × V}
    (hv : Exposed p v e) (hw : Exposed p w e) : v = w := by
  by_contra h
  exact (not_lt_of_ge (hv.2.2.2.2 w hw.2.1 hw.2.2.1 (fun eq => h eq.symm)).le) hw.2.2.2.1

noncomputable def exposedPairs {V : Type*} [Fintype V] (p : V → Pt45) (v : V) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter (Exposed p v)

noncomputable def nearPairs {V : Type*} [Fintype V] (p : V → Pt45) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e => ∃ v, Exposed p v e)

/-- Summing over possible deleted vertices counts each directed newly
supporting edge at most once. -/
theorem nearPairs_lower {V : Type*} [Fintype V] (p : V → Pt45) (vertices : Finset V) (h : ℕ)
    (hv : h ≤ vertices.card)
    (localCount : ∀ v ∈ vertices, 5 - h ≤ (exposedPairs p v).card) :
    h * (5 - h) ≤ (nearPairs p).card := by
  classical
  apply near_hull_bound vertices (nearPairs p) (exposedPairs p) h hv localCount
  · intro v _ e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, (Finset.mem_filter.mp he).2⟩
  · intro v _ w _ hne
    apply Finset.disjoint_left.mpr
    intro e he hw
    exact hne (exposed_unique (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hw).2)

end SupportBridge
