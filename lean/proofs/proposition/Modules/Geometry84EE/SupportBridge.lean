import Geometry84EE.AffineQuartet

namespace SupportBridge

open QuartetGeometry

/-- A directed supporting pair has every other point strictly on its left. -/
def Supporting {ι : Type*} (p : ι → Pt45) (i j : ι) : Prop :=
  i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → 0 < orient (p i) (p j) (p k)

theorem outgoing_unique {ι : Type*} {p : ι → Pt45} {i j k : ι}
    (hj : Supporting p i j) (hk : Supporting p i k) : j = k := by
  by_contra h
  have hjk := hj.2 k hk.1.symm (fun e => h e.symm)
  have hkj := hk.2 j hj.1.symm h
  rw [orient_swap_last] at hkj
  linarith

theorem incoming_unique {ι : Type*} {p : ι → Pt45} {i j k : ι}
    (hj : Supporting p j i) (hk : Supporting p k i) : j = k := by
  by_contra h
  have hjk := hj.2 k (fun e => h e.symm) hk.1
  have hkj := hk.2 j h hj.1
  rw [orient_rotate, orient_swap_last] at hjk
  linarith

private def dotAt (a b c : Pt45) : ℝ :=
  (b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1)

private theorem dotAt_orient (a b c d : Pt45) :
    dotAt a b c * orient a b d - orient a b c * dotAt a b d =
      dotAt a b b * orient a c d := by
  unfold dotAt orient
  ring

/-- Given a directed support, a minimum of the cotangent ratio of the other
rays gives an incoming support at its initial vertex. -/
theorem exists_incoming {ι : Type*} [Fintype ι] {p : ι → Pt45} {i j : ι}
    (hij : Supporting p i j) (third : ∃ z, z ≠ i ∧ z ≠ j)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      orient (p a) (p b) (p c) ≠ 0) :
    ∃ k, k ≠ j ∧ Supporting p k i := by
  classical
  let candidates := Finset.univ.filter fun k : ι => k ≠ i ∧ k ≠ j
  let ratio (k : ι) := dotAt (p i) (p j) (p k) / orient (p i) (p j) (p k)
  obtain ⟨z, hzi, hzj⟩ := third
  have nonempty : candidates.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzi,hzj⟩⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image candidates ratio nonempty
  obtain ⟨hki,hkj⟩ := (Finset.mem_filter.mp hk).2
  have hp : 0 < dotAt (p i) (p j) (p j) := by
    have hne := hij.2 z hzi hzj
    unfold dotAt
    by_contra! hz
    have hx : p j 0 - p i 0 = 0 := by
      nlinarith [sq_nonneg (p j 0 - p i 0), sq_nonneg (p j 1 - p i 1)]
    have hy : p j 1 - p i 1 = 0 := by
      nlinarith [sq_nonneg (p j 0 - p i 0), sq_nonneg (p j 1 - p i 1)]
    simp [orient,hx,hy] at hne
  refine ⟨k,hkj,hki,?_⟩
  intro w hwk hwi
  rw [orient_swap, neg_pos]
  by_cases hwj : w = j
  · subst w
    rw [orient_swap_last]
    exact neg_lt_zero.mpr (hij.2 k hki hkj)
  have hw : w ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwi,hwj⟩
  have hle := hmin w hw
  dsimp [ratio] at hle
  have hprod := (div_le_div_iff₀ (hij.2 k hki hkj) (hij.2 w hwi hwj)).mp hle
  have hident := dotAt_orient (p i) (p j) (p k) (p w)
  have hnonpos : dotAt (p i) (p j) (p j) * orient (p i) (p k) (p w) ≤ 0 := by
    rw [← hident]
    linarith only [hprod]
  exact lt_of_le_of_ne (nonpos_of_mul_nonpos_right hnonpos hp)
    (general i k w hki.symm hwi.symm hwk.symm)

/-- A vertex with an outgoing support has exactly two incident supporting pairs. -/
theorem degree_two_of_outgoing {ι : Type*} [Fintype ι] {p : ι → Pt45} {i j : ι}
    (hij : Supporting p i j) (third : ∃ z, z ≠ i ∧ z ≠ j)
    (general : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      orient (p a) (p b) (p c) ≠ 0) :
    ∃ k, k ≠ j ∧ ∀ w, (Supporting p i w ∨ Supporting p w i) ↔ w = j ∨ w = k := by
  obtain ⟨k, hkj, hki⟩ := exists_incoming hij third general
  refine ⟨k, hkj, fun w => ⟨?_, ?_⟩⟩
  · rintro (hw | hw)
    · exact Or.inl (outgoing_unique hw hij)
    · exact Or.inr (incoming_unique hw hki)
  · rintro (rfl | rfl)
    · exact Or.inl hij
    · exact Or.inr hki

end SupportBridge
