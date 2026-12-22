import Geometry84EE.QuartetDoubleCount

namespace SupportBridge

open QuartetGeometry

noncomputable def increasingPairs (V : Type*) [Fintype V] [LinearOrder V] :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e => e.1 < e.2)

theorem incidence_iff {V : Type*} [LinearOrder V] (p : V → Pt45)
    {a b c d : V} (_hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let _ := Classical.decEq V
    SeparatingIncidence p (a,b) ({a,b,c,d} : Finset V) ↔
      separates (p a) (p b) (p c) (p d) := by
  classical
  dsimp only
  have oa : orient (p a) (p b) (p a) = 0 := by unfold orient; ring
  have ob : orient (p a) (p b) (p b) = 0 := by unfold orient; ring
  constructor
  · rintro ⟨l,r,hl,hr,eq⟩
    have em : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ↔ x = a ∨ x = b ∨ x = l ∨ x = r := by
      intro x
      have h := congrArg (fun s : Finset V => x ∈ s) eq
      simpa only [Finset.mem_insert, Finset.mem_singleton, Prod.fst, Prod.snd] using Iff.of_eq h
    have hlm : l = a ∨ l = b ∨ l = c ∨ l = d := (em l).mpr (by tauto)
    have hrm : r = a ∨ r = b ∨ r = c ∨ r = d := (em r).mpr (by tauto)
    have hlne : l ≠ r := fun h => hr.asymm (h ▸ hl)
    change 0 < orient (p a) (p b) (p l) at hl
    change orient (p a) (p b) (p r) < 0 at hr
    have hlab : l ≠ a ∧ l ≠ b := ⟨fun h => by simp [h, oa] at hl,
      fun h => by simp [h, ob] at hl⟩
    have hrab : r ≠ a ∧ r ≠ b := ⟨fun h => by simp [h, oa] at hr,
      fun h => by simp [h, ob] at hr⟩
    have cases : (l = c ∧ r = d) ∨ (l = d ∧ r = c) := by
      by_cases hc : l = c
      · have hrc : r ≠ c := fun e => hlne (hc.trans e.symm)
        tauto
      · by_cases hd : l = d
        · have hrd : r ≠ d := fun e => hlne (hd.trans e.symm)
          tauto
        · tauto
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact mul_neg_of_pos_of_neg hl hr
    · exact mul_neg_of_neg_of_pos hr hl
  · intro h
    rcases mul_neg_iff.mp h with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact ⟨c,d,hl,hr,rfl⟩
    · refine ⟨d,c,hr,hl,?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto

/-- The six increasing pairs of an ordered four-point set. -/
theorem pair_filter_explicit {V : Type*} [Fintype V] [LinearOrder V]
    (p : V → Pt45) {a b c d : V} (ab : a < b) (bc : b < c) (cd : c < d) :
    let _ := Classical.decEq V
    let _ := Classical.propDecidable
    ((increasingPairs V).filter fun e => SeparatingIncidence p e {a,b,c,d}) =
      (({(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)} : Finset (V × V)).filter
        fun e => SeparatingIncidence p e {a,b,c,d}) := by
  classical
  dsimp only
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ac.trans cd
  ext ⟨x,y⟩
  simp only [increasingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hxy, hs⟩
    refine ⟨?_,hs⟩
    obtain ⟨l,r,_,_,eq⟩ := hs
    have mem (z : V) : z = a ∨ z = b ∨ z = c ∨ z = d ↔
        z = x ∨ z = y ∨ z = l ∨ z = r := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Prod.fst, Prod.snd]
        using Iff.of_eq (congrArg (fun t : Finset V => z ∈ t) eq)
    have hx := (mem x).mpr (by tauto)
    have hy := (mem y).mpr (by tauto)
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact (hxy.asymm (by assumption)).elim | simp_all
  · rintro ⟨hm,hs⟩
    refine ⟨?_,hs⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [ab, ac, ad, bc, bd, cd]

end SupportBridge
