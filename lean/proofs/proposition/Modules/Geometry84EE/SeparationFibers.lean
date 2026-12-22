import Geometry84EE.HullDeletion

open scoped BigOperators
open QuartetGeometry

namespace SupportBridge

/-- Count the pairs separated by a line by choosing one label on each side. -/
noncomputable def leftOf {V : Type*} [Fintype V] (p : V → Pt45) (e : V × V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => 0 < orient (p e.1) (p e.2) (p v)

noncomputable def rightOf {V : Type*} [Fintype V] (p : V → Pt45) (e : V × V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => orient (p e.1) (p e.2) (p v) < 0

theorem side_card_add {V : Type*} [Fintype V] (p : V → Pt45) (e : V × V)
    (he : e.1 ≠ e.2)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0) :
    (leftOf p e).card + (rightOf p e).card = Fintype.card V - 2 := by
  classical
  have disj : Disjoint (leftOf p e) (rightOf p e) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact ((Finset.mem_filter.mp hv').2).asymm (Finset.mem_filter.mp hv).2
  have hull : leftOf p e ∪ rightOf p e = Finset.univ \ {e.1, e.2} := by
    have o1 : orient (p e.1) (p e.2) (p e.1) = 0 := by unfold orient; ring
    have o2 : orient (p e.1) (p e.2) (p e.2) = 0 := by unfold orient; ring
    ext v
    simp only [leftOf, rightOf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      all_goals
        rintro (rfl | rfl) <;> simp_all
    · intro h
      simp only [not_or] at h
      exact (lt_or_gt_of_ne (general _ _ _ he (Ne.symm h.1) (Ne.symm h.2))).symm
  rw [← Finset.card_union_of_disjoint disj, hull, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [he]

/-- The three weighted cases in the seven-point separation double count.
The baseline is six per unordered pair, with corrections for 0/5 and 1/4. -/
theorem seven_side_product (left right : ℕ) (h : left + right = 5) :
    left * right + 6 * (if left = 0 ∨ right = 0 then 1 else 0) +
      2 * (if left = 1 ∨ right = 1 then 1 else 0) = 6 := by
  have hr : right = 5 - left := by omega
  subst right
  have hleft : left ≤ 5 := by omega
  interval_cases left <;>
    decide

/-- An unordered quartet contributes once to the incidence of a fixed
oriented pair exactly when its two other vertices lie on opposite sides. -/
def SeparatingIncidence {V : Type*} (p : V → Pt45) (e : V × V) (s : Finset V) : Prop := by
  classical
  exact ∃ l r, 0 < orient (p e.1) (p e.2) (p l) ∧
    orient (p e.1) (p e.2) (p r) < 0 ∧ s = {e.1, e.2, l, r}

/-- For a fixed pair, separating quartets are in bijection with choices
of one point from each open half-plane. -/
theorem separation_fiber_card {V : Type*} [Fintype V]
    (p : V → Pt45) (e : V × V) (he : e.1 ≠ e.2) :
    let _ := Classical.decEq V
    let _ : DecidablePred (SeparatingIncidence p e) := Classical.decPred _
    (((Finset.univ : Finset V).powersetCard 4).filter (SeparatingIncidence p e)).card =
      (leftOf p e).card * (rightOf p e).card := by
  classical
  dsimp only
  rw [← Finset.card_product]
  have oa : orient (p e.1) (p e.2) (p e.1) = 0 := by unfold orient; ring
  have ob : orient (p e.1) (p e.2) (p e.2) = 0 := by unfold orient; ring
  have aLeft (v : V) (h : 0 < orient (p e.1) (p e.2) (p v)) :
      v ≠ e.1 ∧ v ≠ e.2 := by
    constructor <;> intro eq <;> simp [eq, oa, ob] at h
  have aRight (v : V) (h : orient (p e.1) (p e.2) (p v) < 0) :
      v ≠ e.1 ∧ v ≠ e.2 := by
    constructor <;> intro eq <;> simp [eq, oa, ob] at h
  have mk (z : V × V) (hz : z ∈ (leftOf p e).product (rightOf p e)) :
      0 < orient (p e.1) (p e.2) (p z.1) ∧ orient (p e.1) (p e.2) (p z.2) < 0 := by
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hz
    exact ⟨(Finset.mem_filter.mp hl).2, (Finset.mem_filter.mp hr).2⟩
  symm
  refine Finset.card_bij (fun z _ => {e.1,e.2,z.1,z.2}) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hl,hr⟩ := mk z hz
    obtain ⟨hl₁,hl₂⟩ := aLeft z.1 hl
    obtain ⟨hr₁,hr₂⟩ := aRight z.2 hr
    have hlr : z.1 ≠ z.2 := fun h => hr.asymm (h ▸ hl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simp [he,hl₁.symm,hl₂.symm,hr₁.symm,hr₂.symm,hlr]⟩,
      z.1,z.2,hl,hr,rfl⟩
  · intro z hz w hw eq
    obtain ⟨zl,zr⟩ := mk z hz
    obtain ⟨wl,wr⟩ := mk w hw
    obtain ⟨zla,zlb⟩ := aLeft z.1 zl
    obtain ⟨zra,zrb⟩ := aRight z.2 zr
    have h₁ : z.1 ∈ ({e.1,e.2,w.1,w.2} : Finset V) := eq ▸ (by simp)
    have h₂ : z.2 ∈ ({e.1,e.2,w.1,w.2} : Finset V) := eq ▸ (by simp)
    have hleft : z.1 ≠ w.2 := fun h => wr.asymm (h ▸ zl)
    have hright : z.2 ≠ w.1 := fun h => wl.asymm (h ▸ zr)
    exact Prod.ext (by simpa [zla,zlb,hleft] using h₁) (by simpa [zra,zrb,hright] using h₂)
  · intro s hs
    obtain ⟨l,r,hl,hr,hs⟩ := (Finset.mem_filter.mp hs).2
    exact ⟨(l,r), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩,hs.symm⟩

/-- Summing over one orientation of each pair gives the total number of
separating incidences, with explicit corrections for the two extreme splits. -/
theorem seven_separation_total {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Pt45) (pairs : Finset (V × V))
    (seven : Fintype.card V = 7) (distinct : ∀ e ∈ pairs, e.1 ≠ e.2)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0) :
    let _ := Classical.propDecidable
    (∑ e ∈ pairs, (leftOf p e).card * (rightOf p e).card) +
      6 * (pairs.filter fun e => (leftOf p e).card = 0 ∨ (rightOf p e).card = 0).card +
      2 * (pairs.filter fun e => (leftOf p e).card = 1 ∨ (rightOf p e).card = 1).card =
        6 * pairs.card := by
  classical
  dsimp only
  calc
    _ = ∑ e ∈ pairs,
      ((leftOf p e).card * (rightOf p e).card +
        6 * (if (leftOf p e).card = 0 ∨ (rightOf p e).card = 0 then 1 else 0) +
        2 * (if (leftOf p e).card = 1 ∨ (rightOf p e).card = 1 then 1 else 0)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_eq_sum_ones,
        Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_const_nat]
      · exact Nat.mul_comm _ _
      · intro e he
        apply seven_side_product
        rw [side_card_add p e (distinct e he) general, seven]

end SupportBridge
