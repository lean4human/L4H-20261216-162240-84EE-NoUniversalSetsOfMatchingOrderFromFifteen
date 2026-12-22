import Geometry84EE.SupportBridge

namespace SupportBridge

open QuartetGeometry

private def reflect (a : Pt45) : Pt45 := WithLp.toLp 2 ![a 0, -a 1]

private theorem orient_reflect (a b c : Pt45) :
    orient (reflect a) (reflect b) (reflect c) = -orient a b c := by
  change (b 0 - a 0) * (-c 1 - -a 1) - (-b 1 - -a 1) * (c 0 - a 0) = _
  unfold orient
  ring

private theorem reflects_support_iff {ι : Type*} (p : ι → Pt45) (i j : ι) :
    Supporting (reflect ∘ p) i j ↔ Supporting p j i := by
  unfold Supporting
  simp only [Function.comp_apply, orient_reflect, neg_pos]
  constructor
  · rintro ⟨hne, hp⟩
    refine ⟨hne.symm, fun k hkj hki => ?_⟩
    rw [orient_swap, neg_pos]
    exact hp k hki hkj
  · rintro ⟨hne, hp⟩
    refine ⟨hne.symm, fun k hki hkj => ?_⟩
    have h := hp k hkj hki
    rw [orient_swap (p i) (p j) (p k), neg_pos] at h
    exact h

theorem exists_outgoing {ι : Type*} [Fintype ι] {p : ι → Pt45} {i j : ι}
    (hji : Supporting p j i) (third : ∃ z, z ≠ i ∧ z ≠ j)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      orient (p a) (p b) (p c) ≠ 0) :
    ∃ k, k ≠ j ∧ Supporting p i k := by
  have gen : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      orient ((reflect ∘ p) a) ((reflect ∘ p) b) ((reflect ∘ p) c) ≠ 0 := by
    intro a b c hab hac hbc
    simpa only [Function.comp_apply, orient_reflect, neg_ne_zero] using general a b c hab hac hbc
  obtain ⟨k, hk, hs⟩ := exists_incoming ((reflects_support_iff p i j).mpr hji) third gen
  exact ⟨k, hk, (reflects_support_iff p k i).mp hs⟩

private theorem injective_shear {ι : Type*} [Fintype ι] {p : ι → Pt45}
    (inj : Function.Injective p) :
    ∃ t : ℝ, Function.Injective (fun i => p i 0 + t * p i 1) := by
  classical
  let forbidden := (Finset.univ : Finset (ι × ι)).image fun (i,j) =>
    (p j 0 - p i 0) / (p i 1 - p j 1)
  obtain ⟨t, ht⟩ := forbidden.exists_notMem
  refine ⟨t, fun i j hij => ?_⟩
  change p i 0 + t * p i 1 = p j 0 + t * p j 1 at hij
  by_cases hy : p i 1 = p j 1
  · have hx : p i 0 = p j 0 := by
      rw [hy] at hij
      exact add_right_cancel hij
    exact inj (PiLp.ext fun k => by fin_cases k <;> assumption)
  · exact False.elim (ht (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, by
      symm
      apply (eq_div_iff (sub_ne_zero.mpr hy)).mpr
      linear_combination hij⟩))

/-- Take the lowest slope from the unique leftmost point in sheared coordinates. -/
theorem supporting_exists {ι : Type*} [Fintype ι] [Nontrivial ι] {p : ι → Pt45}
    (inj : Function.Injective p)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      orient (p a) (p b) (p c) ≠ 0) :
    ∃ i j, Supporting p i j := by
  classical
  obtain ⟨t, ht⟩ := injective_shear inj
  let x (i : ι) := p i 0 + t * p i 1
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have hpos : ∀ j, j ≠ i → 0 < x j - x i := by
    intro j hj
    have hle := hmin j (Finset.mem_univ j)
    exact sub_pos.mpr (lt_of_le_of_ne hle (fun e => hj (ht e).symm))
  let candidates : Finset ι := Finset.univ.erase i
  let slope (j : ι) := (p j 1 - p i 1) / (x j - x i)
  obtain ⟨z,hzi⟩ := exists_ne i
  have hnonempty : candidates.Nonempty := ⟨z, Finset.mem_erase.mpr ⟨hzi, Finset.mem_univ z⟩⟩
  obtain ⟨j, hj, hminSlope⟩ := Finset.exists_min_image candidates slope hnonempty
  have hji := (Finset.mem_erase.mp hj).1
  refine ⟨i,j,hji.symm,?_⟩
  intro k hki hkj
  have hle := hminSlope k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
  have hprod := (div_le_div_iff₀ (hpos j hji) (hpos k hki)).mp hle
  have ident : orient (p i) (p j) (p k) =
      (x j - x i) * (p k 1 - p i 1) - (x k - x i) * (p j 1 - p i 1) := by
    unfold orient x
    ring
  refine lt_of_le_of_ne ?_ (general i j k hji.symm hki.symm hkj.symm).symm
  rw [ident]
  linarith only [hprod]

open scoped Classical in
/-- There are at least three distinct directed supports. -/
theorem three_supports {ι : Type*} [Fintype ι] [Nontrivial ι] {p : ι → Pt45}
    (inj : Function.Injective p)
    (third : ∀ i j : ι, ∃ z, z ≠ i ∧ z ≠ j)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      orient (p a) (p b) (p c) ≠ 0) :
    3 ≤ ((Finset.univ : Finset (ι × ι)).filter fun e => Supporting p e.1 e.2).card := by
  classical
  obtain ⟨i, j, hij⟩ := supporting_exists inj general
  obtain ⟨k,hkj,hki⟩ := exists_incoming hij (third i j) general
  obtain ⟨l,_,hjl⟩ := exists_outgoing hij (third j i) general
  let e₁ : ι × ι := (k,i)
  let e₂ : ι × ι := (i,j)
  let e₃ : ι × ι := (j,l)
  have hn₁₂ : e₁ ≠ e₂ := fun h => hki.1 (congrArg Prod.fst h)
  have hn₁₃ : e₁ ≠ e₃ := fun h => hkj (congrArg Prod.fst h)
  have hn₂₃ : e₂ ≠ e₃ := fun h => hij.1 (congrArg Prod.fst h)
  have hsub : ({e₁,e₂,e₃} : Finset (ι × ι)) ⊆
      ((Finset.univ : Finset (ι × ι)).filter fun e => Supporting p e.1 e.2) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ e, ?_⟩
    rcases he with rfl | rfl | rfl
    · exact hki
    · exact hij
    · exact hjl
  have hcard := Finset.card_le_card hsub
  have hsize : ({e₁,e₂,e₃} : Finset (ι × ι)).card = 3 := by
    simp [Finset.card_insert_of_notMem, hn₁₂, hn₁₃, hn₂₃]
  exact hsize ▸ hcard

end SupportBridge
