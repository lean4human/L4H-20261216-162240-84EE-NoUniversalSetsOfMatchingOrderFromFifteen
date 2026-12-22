import Geometry84EE.QuartetCounting

open scoped BigOperators

private theorem perm_image_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {s t : Finset α} (hc : s.card = t.card) :
    ∃ e : Equiv.Perm α, s.image e = t := by
  have h : Fintype.card s = Fintype.card t := by simpa using hc
  let e : s ≃ t := Fintype.equivOfCardEq h
  let f : {x // x ∉ s} ≃ {x // x ∉ t} :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl (· ∈ s) (· ∈ t) h)
  let p := Equiv.subtypeCongr e f
  have val (x : s) : p x = (e x).val := by
    simp [p, Equiv.subtypeCongr, x.property]
  refine ⟨p, Finset.Subset.antisymm ?_ ?_⟩
  · rw [Finset.image_subset_iff]
    intro x hx
    simpa only [val ⟨x, hx⟩] using (e ⟨x, hx⟩).property
  · intro y hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    exact Finset.mem_image.mpr ⟨x, x.property, (val x).trans (congrArg Subtype.val hx)⟩

private theorem perm_image_card_fiber {α : Type*} [Fintype α] [DecidableEq α]
    (base : Finset α) {s t : Finset α} (hc : s.card = t.card) :
    ((Finset.univ : Finset (Equiv.Perm α)).filter (fun (p : Equiv.Perm α) => base.image p = s)).card =
      ((Finset.univ : Finset (Equiv.Perm α)).filter (fun (p : Equiv.Perm α) => base.image p = t)).card := by
  obtain ⟨e, he⟩ := perm_image_of_card_eq hc
  have he' : t.image e.symm = s := by
    rw [← he, Finset.image_image]
    simp [Function.comp_def]
  apply Finset.card_bij (fun p _ => p.trans e)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simpa only [Equiv.coe_trans, Finset.image_comp, hp] using he
  · intro p _ q _ eq
    exact Equiv.ext fun x => e.injective (congrArg (fun r : Equiv.Perm α => r x) eq)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨p.trans e.symm, ?_, Equiv.ext fun x => e.apply_symm_apply (p x)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [Equiv.coe_trans, Finset.image_comp, hp] using he'

/-- Every (k)-set occurs equally often as the image of a distinguished
(k)-set under a permutation of the ground set. -/
private theorem proportion_of_images {α : Type*} [Fintype α] [DecidableEq α]
    (base : Finset α) (selected : Finset (Finset α))
    (hs : selected ⊆ (Finset.univ : Finset α).powersetCard base.card) :
    ∃ fiber : ℕ,
      (Fintype.card α).factorial = (Fintype.card α).choose base.card * fiber ∧
      ((Finset.univ : Finset (Equiv.Perm α)).filter
        (fun (p : Equiv.Perm α) => base.image p ∈ selected)).card =
        selected.card * fiber := by
  classical
  let fourSets : Finset (Finset α) := (Finset.univ : Finset α).powersetCard base.card
  let perms : Finset (Equiv.Perm α) := Finset.univ
  let fiber : ℕ := (perms.filter (fun (p : Equiv.Perm α) => base.image p = base)).card
  have hcard {s : Finset α} (hs' : s ∈ fourSets) :
      (perms.filter (fun (p : Equiv.Perm α) => base.image p = s)).card = fiber :=
    perm_image_card_fiber base (Finset.mem_powersetCard.mp hs').2
  have maps (p : Equiv.Perm α) : base.image p ∈ fourSets :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_image_of_injective _ p.injective⟩
  refine ⟨fiber, ?_, ?_⟩
  · calc
      _ = perms.card := by simp [perms, Fintype.card_perm]
      _ = ∑ s ∈ fourSets, (perms.filter (fun (p : Equiv.Perm α) => base.image p = s)).card :=
        Finset.card_eq_sum_card_fiberwise (fun p _ => maps p)
      _ = _ := by
        rw [Finset.sum_const_nat (fun _ h => hcard h)]
        simp [fourSets, Finset.card_powersetCard]
  · rw [← Finset.sum_card_fiberwise_eq_card_filter perms selected (fun p => base.image p)]
    rw [Finset.sum_const_nat (fun _ h => hcard (hs h))]

/-- At least 351 forbidden four-sets exclude over a quarter of all
bijections of a fifteen-element ground set. -/
theorem quarter_of_fifteen_of_four_sets
    (base : Finset (Fin 15)) (hbase : base.card = 4)
    (selected : Finset (Finset (Fin 15)))
    (hs : selected ⊆ (Finset.univ : Finset (Fin 15)).powersetCard 4)
    (bound : 351 ≤ selected.card) :
    (15 : ℕ).factorial ≤ 4 *
      ((Finset.univ : Finset (Equiv.Perm (Fin 15))).filter
        (fun (p : Equiv.Perm (Fin 15)) => base.image p ∈ selected)).card := by
  obtain ⟨fiber, total, chosen⟩ := proportion_of_images base selected (hbase.symm ▸ hs)
  rw [Fintype.card_fin, hbase, show (15 : ℕ).choose 4 = 1365 by decide] at total
  rw [total, chosen, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)
