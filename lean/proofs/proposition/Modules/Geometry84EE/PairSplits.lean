import Geometry84EE.HullDeletion

namespace SupportBridge

open QuartetGeometry
open scoped Classical

noncomputable def rightSide {V : Type*} [Fintype V] (p : V → Pt45) (a b : V) : Finset V :=
  Finset.univ.filter fun c => orient (p a) (p b) (p c) < 0

noncomputable def rightCount {V : Type*} [Fintype V] (p : V → Pt45) (a b : V) : ℕ :=
  (rightSide p a b).card

noncomputable def splitPairs {V : Type*} [Fintype V] [LinearOrder V]
    (p : V → Pt45) (k : ℕ) : Finset (V × V) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧
    (rightCount p e.1 e.2 = k ∨ rightCount p e.2 e.1 = k)

private theorem mem_rightSide {V : Type*} [Fintype V] (p : V → Pt45) (a b c : V) :
    c ∈ rightSide p a b ↔ orient (p a) (p b) (p c) < 0 := by
  simp [rightSide]

private theorem rightSide_endpoints {V : Type*} [Fintype V] {p : V → Pt45} {a b c : V}
    (hc : c ∈ rightSide p a b) : c ≠ a ∧ c ≠ b := by
  rw [mem_rightSide] at hc
  constructor
  · rintro rfl
    simp [orient] at hc
  · rintro rfl
    simp [orient, mul_comm] at hc

theorem rightCount_sum {V : Type*} [Fintype V] {p : V → Pt45} {a b : V}
    (hab : a ≠ b)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      orient (p i) (p j) (p k) ≠ 0) :
    rightCount p a b + rightCount p b a = Fintype.card V - 2 := by
  have hdis : Disjoint (rightSide p a b) (rightSide p b a) := by
    apply Finset.disjoint_left.mpr
    intro c hc hd
    rw [mem_rightSide] at hc hd
    rw [orient_swap (p a) (p b), neg_lt_zero] at hd
    exact (not_lt_of_ge hd.le) hc
  have hu : rightSide p a b ∪ rightSide p b a = (Finset.univ.erase a).erase b := by
    ext c
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (hc | hc)
      · exact (rightSide_endpoints hc).symm
      · exact rightSide_endpoints hc
    · rintro ⟨hcb,hca⟩
      rw [mem_rightSide, mem_rightSide, orient_swap (p a) (p b), neg_lt_zero]
      exact lt_or_gt_of_ne (general a b c hab hca.symm hcb.symm)
  unfold rightCount
  rw [← Finset.card_union_of_disjoint hdis, hu,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  omega

theorem supporting_iff_rightCount_zero {V : Type*} [Fintype V] {p : V → Pt45} {a b : V}
    (hab : a ≠ b)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      orient (p i) (p j) (p k) ≠ 0) :
    Supporting p a b ↔ rightCount p a b = 0 := by
  unfold rightCount
  rw [Finset.card_eq_zero]
  constructor
  · intro hs
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨hca,hcb⟩ := rightSide_endpoints hc
    exact (not_lt_of_ge (hs.2 c hca hcb).le) ((mem_rightSide p a b c).mp hc)
  · intro he
    refine ⟨hab, fun c hca hcb => ?_⟩
    have hn : ¬ orient (p a) (p b) (p c) < 0 := by
      intro hh
      have hm := (mem_rightSide p a b c).mpr hh
      rw [he] at hm
      exact Finset.notMem_empty c hm
    exact lt_of_le_of_ne (le_of_not_gt hn) (general a b c hab hca.symm hcb.symm).symm

theorem exposed_iff_rightCount_one {V : Type*} [Fintype V] {p : V → Pt45} {a b : V}
    (hab : a ≠ b)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      orient (p i) (p j) (p k) ≠ 0) :
    (∃ v, Exposed p v (a,b)) ↔ rightCount p a b = 1 := by
  unfold rightCount
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨v, _, _, _, hv, hw⟩
    refine ⟨v, ?_⟩
    ext c
    rw [Finset.mem_singleton]
    constructor
    · intro hc
      obtain ⟨hca,hcb⟩ := rightSide_endpoints hc
      by_contra hcv
      exact (not_lt_of_ge (hw c hca hcb hcv).le) ((mem_rightSide p a b c).mp hc)
    · rintro rfl
      exact (mem_rightSide p a b c).mpr hv
  · rintro ⟨v,hv⟩
    have hm : v ∈ rightSide p a b := hv ▸ Finset.mem_singleton_self v
    obtain ⟨hva,hvb⟩ := rightSide_endpoints hm
    refine ⟨v, hab,hva,hvb,(mem_rightSide p a b v).mp hm,?_⟩
    intro w hwa hwb hwv
    have hn : ¬ orient (p a) (p b) (p w) < 0 := by
      intro hh
      have hw := (mem_rightSide p a b w).mpr hh
      rw [hv] at hw
      exact hwv (Finset.mem_singleton.mp hw)
    exact lt_of_le_of_ne (le_of_not_gt hn) (general a b w hab hwa.symm hwb.symm).symm


private def sortPair {V : Type*} [LinearOrder V] (e : V × V) :
    V × V := if e.1 < e.2 then e else (e.2,e.1)

private theorem card_sort_rightCount {V : Type*} [Fintype V] [LinearOrder V]
    {p : V → Pt45} (k : ℕ) (hsmall : 2*k < Fintype.card V - 2)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      orient (p i) (p j) (p k) ≠ 0) :
    (splitPairs p k).card = ((Finset.univ : Finset (V × V)).filter
      fun e => e.1 ≠ e.2 ∧ rightCount p e.1 e.2 = k).card := by
  let source := (Finset.univ : Finset (V × V)).filter
    fun e => e.1 ≠ e.2 ∧ rightCount p e.1 e.2 = k
  have single {a b : V} (hne : a ≠ b) (h₁ : rightCount p a b = k)
      (h₂ : rightCount p b a = k) : False := by
    have h := rightCount_sum (p := p) hne general
    omega
  have hImage : source.image sortPair = splitPairs p k := by
    ext e
    rcases e with ⟨a,b⟩
    simp only [source, splitPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x,y⟩, ⟨hne, hr⟩, heq⟩
      rcases lt_or_gt_of_ne hne with h | h
      · have heq' : (x,y) = (a,b) := by simpa only [sortPair, ite_eq_left h] using heq
        cases heq'
        exact ⟨h, Or.inl hr⟩
      · have heq' : (y,x) = (a,b) := by
          simpa only [sortPair, ite_eq_right (not_lt_of_ge h.le)] using heq
        cases heq'
        exact ⟨h, Or.inr hr⟩
    · rintro ⟨hab, h | h⟩
      · exact ⟨(a,b), ⟨hab.ne,h⟩, by simp only [sortPair, ite_eq_left hab]⟩
      · exact ⟨(b,a), ⟨hab.ne.symm,h⟩, by
          simp only [sortPair, ite_eq_right (not_lt_of_ge hab.le)]⟩
  rw [← hImage]
  apply Finset.card_image_of_injOn
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  rcases lt_or_gt_of_ne ha'.1 with haa | haa <;> rcases lt_or_gt_of_ne hb'.1 with hbb | hbb
  · simpa only [sortPair, ite_eq_left haa, ite_eq_left hbb] using he
  · have he' : (a,b) = (d,c) := by
      simpa only [sortPair, ite_eq_left haa, ite_eq_right (not_lt_of_ge hbb.le)] using he
    have haeq : a = d := congrArg Prod.fst he'
    have hbeq : b = c := congrArg Prod.snd he'
    subst d
    subst c
    exact (single ha'.1 ha'.2 hb'.2).elim
  · have he' : (b,a) = (c,d) := by
      simpa only [sortPair, ite_eq_left hbb, ite_eq_right (not_lt_of_ge haa.le)] using he
    have hbeq : b = c := congrArg Prod.fst he'
    have haeq : a = d := congrArg Prod.snd he'
    subst d
    subst c
    exact (single ha'.1 ha'.2 hb'.2).elim
  · have he' : (b,a) = (d,c) := by
      simpa only [sortPair, ite_eq_right (not_lt_of_ge haa.le),
        ite_eq_right (not_lt_of_ge hbb.le)] using he
    exact Prod.ext (congrArg Prod.snd he') (congrArg Prod.fst he')

theorem splitPairs_zero_card {V : Type*} [Fintype V] [LinearOrder V] {p : V → Pt45}
    (hcard : 3 ≤ Fintype.card V)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      orient (p i) (p j) (p k) ≠ 0) :
    (splitPairs p 0).card = (supportPairs p).card := by
  rw [card_sort_rightCount 0 (by omega) general]
  congr 1
  ext ⟨a,b⟩
  simp only [supportPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h,hn⟩ => (supporting_iff_rightCount_zero h general).mpr hn,
    fun h => ⟨h.1,(supporting_iff_rightCount_zero h.1 general).mp h⟩⟩

theorem splitPairs_one_card {V : Type*} [Fintype V] [LinearOrder V] {p : V → Pt45}
    (hcard : 5 ≤ Fintype.card V)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      orient (p i) (p j) (p k) ≠ 0) :
    (splitPairs p 1).card = (nearPairs p).card := by
  rw [card_sort_rightCount 1 (by omega) general]
  congr 1
  ext ⟨a,b⟩
  simp only [nearPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨h,hn⟩ => (exposed_iff_rightCount_one h general).mpr hn, ?_⟩
  rintro ⟨v,h⟩
  exact ⟨h.1,(exposed_iff_rightCount_one h.1 general).mp ⟨v,h⟩⟩

end SupportBridge
