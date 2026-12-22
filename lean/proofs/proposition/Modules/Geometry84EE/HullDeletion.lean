import Geometry84EE.ExposedSupports

namespace SupportBridge

open QuartetGeometry
open scoped Classical

noncomputable def supportPairs {V : Type*} [Fintype V] (p : V → Pt45) :
    Finset (V × V) :=
  Finset.univ.filter fun e => Supporting p e.1 e.2

noncomputable def supportVertices {V : Type*} [Fintype V] (p : V → Pt45) :
    Finset V := (supportPairs p).image Prod.fst

theorem supportVertices_card {V : Type*} [Fintype V] (p : V → Pt45) :
    (supportVertices p).card = (supportPairs p).card := by
  unfold supportVertices
  apply Finset.card_image_of_injOn
  intro e he f hf h
  rcases e with ⟨i,j⟩
  rcases f with ⟨k,l⟩
  change i = k at h
  subst k
  have hj : Supporting p i j := (Finset.mem_filter.mp he).2
  have hl : Supporting p i l := (Finset.mem_filter.mp hf).2
  rw [outgoing_unique hj hl]

private theorem deleted_support_count {V : Type*} [Fintype V] {p : V → Pt45} (v : V)
    (hv : v ∈ supportVertices p)
    (third : ∀ i j : V, ∃ z, z ≠ i ∧ z ≠ j)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      orient (p a) (p b) (p c) ≠ 0) :
    let survivors := (supportPairs p).filter fun e => e.1 ≠ v ∧ e.2 ≠ v
    survivors.card + 2 = (supportPairs p).card := by
  obtain ⟨e,he,hfirst⟩ := Finset.mem_image.mp hv
  rcases e with ⟨i,j⟩
  change i = v at hfirst
  subst i
  have hj : Supporting p v j := (Finset.mem_filter.mp he).2
  obtain ⟨k,hkj,hk⟩ := exists_incoming hj (third v j) general
  have hk_mem : (k,v) ∈ supportPairs p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
  have hne : (v,j) ≠ (k,v) := fun h => hk.1 (congrArg Prod.fst h).symm
  have heu : ∀ e ∈ supportPairs p, e.1 = v ∨ e.2 = v →
      e = (v,j) ∨ e = (k,v) := by
    rintro ⟨a,b⟩ he' h'
    have hab : Supporting p a b := (Finset.mem_filter.mp he').2
    rcases h' with h' | h'
    · change a=v at h'
      subst a
      exact Or.inl (by rw [outgoing_unique hab hj])
    · change b=v at h'
      subst b
      exact Or.inr (by rw [incoming_unique hab hk])
  have hf : ((supportPairs p).filter fun e => e.1 = v ∨ e.2 = v) =
      {(v,j),(k,v)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he',h'⟩
      exact heu e he' h'
    · rintro (rfl | rfl)
      · exact ⟨he,Or.inl rfl⟩
      · exact ⟨hk_mem,Or.inr rfl⟩
  have hc : ((supportPairs p).filter fun e => e.1 = v ∨ e.2 = v).card = 2 := by
    rw [hf]
    simp [hne]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := supportPairs p) (p := fun e => e.1 = v ∨ e.2 = v)
  simpa only [hc, not_or, add_comm 2] using hsum

theorem local_exposed_count {V : Type*} [Fintype V] {p : V → Pt45} (v : V)
    (hv : v ∈ supportVertices p)
    (third : ∀ i j : V, ∃ z, z ≠ i ∧ z ≠ j)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      orient (p a) (p b) (p c) ≠ 0)
    (hafter : 3 ≤ (supportPairs (fun x : {w : V // w ≠ v} => p x.val)).card) :
    5 - (supportPairs p).card ≤ (exposedPairs p v).card := by
  let f : ({w : V // w ≠ v} × {w : V // w ≠ v}) ↪ (V × V) :=
    ⟨fun e => (e.1.val,e.2.val), fun a b h => Prod.ext
      (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
  let after := (supportPairs (fun x : {w : V // w ≠ v} => p x.val)).map f
  let survivors := (supportPairs p).filter fun e => e.1 ≠ v ∧ e.2 ≠ v
  have hcard : 3 ≤ after.card := by simpa [after] using hafter
  have hsub : after ⊆ survivors ∪ exposedPairs p v := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    have hsup : Supporting (fun x : {w : V // w ≠ v} => p x.val) a.1 a.2 :=
      (Finset.mem_filter.mp ha).2
    have hn : a.1.val ≠ a.2.val := fun eq => hsup.1 (Subtype.ext eq)
    by_cases h : Supporting p a.1.val a.2.val
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,a.1.property,a.2.property⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply (exposed_iff_support_after_deletion a.1.property a.2.property
        (general _ _ _ hn a.1.property a.2.property)).mpr
      exact ⟨hsup,h⟩
  have hsurv := deleted_support_count v hv third general
  change survivors.card + 2 = (supportPairs p).card at hsurv
  have hsum := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private theorem third_of_card {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) (i j : V) :
    ∃ z, z ≠ i ∧ z ≠ j := by
  by_contra! h
  have hsub : (Finset.univ : Finset V) ⊆ {i,j} := by
    intro z _
    by_cases hz : z = i
    · simp [hz]
    · simp [h z hz]
  have hc := Finset.card_le_card hsub
  have hbound : ({i,j} : Finset V).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  rw [Finset.card_univ] at hc
  omega

/-- Deletion of each supporting vertex contributes at least 5 minus the
original support count, and a near-supporting pair is exposed only once. -/
theorem nearPairs_lower_of_card {V : Type*} [Fintype V] {p : V → Pt45}
    (hV : 4 ≤ Fintype.card V)
    (inj : Function.Injective p)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      orient (p a) (p b) (p c) ≠ 0) :
    (supportPairs p).card * (5 - (supportPairs p).card) ≤ (nearPairs p).card := by
  apply nearPairs_lower p (supportVertices p) _
  · rw [supportVertices_card]
  · intro v hv
    have hsub : 3 ≤ Fintype.card {z : V // z ≠ v} := by
      rw [Fintype.card_subtype_compl (· = v), Fintype.card_subtype_eq]
      omega
    have : Nontrivial {z : V // z ≠ v} :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    apply local_exposed_count v hv (third_of_card (by omega)) general
    apply three_supports (inj.comp Subtype.val_injective) (third_of_card hsub)
    intro a b c hab hac hbc
    exact general a.val b.val c.val
      (fun e => hab (Subtype.ext e)) (fun e => hac (Subtype.ext e))
      (fun e => hbc (Subtype.ext e))

end SupportBridge
