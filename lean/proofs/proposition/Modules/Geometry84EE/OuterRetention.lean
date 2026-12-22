import Geometry84EE.TriangleInterior
import Geometry84EE.OuterTriangle

namespace StackedFamily

open QuartetGeometry GeneralPosition

theorem OuterTriangle.side_positive {n : ℕ} {p : Config n} {a b c i : Fin n}
    (outer : OuterTriangle p a b c) (ha : i ≠ a) (hb : i ≠ b) :
    0 < orient (p a) (p b) (p c) * orient (p a) (p b) (p i) := by
  by_cases hc : i = c
  · subst i
    exact mul_self_pos.mpr outer.1
  · exact (outer.2 i ha hb hc).1

theorem OuterTriangle.side_nonneg {n : ℕ} {p : Config n} {a b c : Fin n}
    (outer : OuterTriangle p a b c) (i : Fin n) :
    0 ≤ orient (p a) (p b) (p c) * orient (p a) (p b) (p i) := by
  by_cases ha : i = a
  · subst i
    have hz : orient (p a) (p b) (p a) = 0 := by unfold orient; ring
    rw [hz, mul_zero]
  by_cases hb : i = b
  · subst i
    have hz : orient (p a) (p b) (p b) = 0 := by unfold orient; ring
    rw [hz, mul_zero]
  exact (outer.side_positive ha hb).le

theorem OuterTriangle.cycle {n : ℕ} {p : Config n} {a b c : Fin n}
    (outer : OuterTriangle p a b c) : OuterTriangle p b c a := by
  refine ⟨?_, ?_⟩
  · change orient (p b) (p c) (p a) ≠ 0
    rw [orient_rotate]
    exact outer.1
  · intro x hb hc ha
    exact ⟨(outer.2 x ha hb hc).2.1, (outer.2 x ha hb hc).2.2, (outer.2 x ha hb hc).1⟩

private theorem side_centroid (a b c u v : Pt45) :
    orient u v (triangleCenter a b c) =
      (orient u v a + orient u v b + orient u v c) / 3 := by
  unfold triangleCenter orient
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

theorem OuterTriangle.side_positive_centroid {n : ℕ} {p : Config n} {a b c u v w : Fin n}
    (outer : OuterTriangle p a b c) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    0 < orient (p a) (p b) (p c) *
      orient (p a) (p b) (triangleCenter (p u) (p v) (p w)) := by
  rw [side_centroid]
  let f (i : Fin n) := orient (p a) (p b) (p c) * orient (p a) (p b) (p i)
  have h (i : Fin n) : 0 ≤ f i := outer.side_nonneg i
  have onePositive : 0 < f u ∨ 0 < f v ∨ 0 < f w := by
    by_cases hua : u = a
    · subst u
      by_cases hvb : v = b
      · subst v
        exact Or.inr (Or.inr (outer.side_positive huw.symm hvw.symm))
      · exact Or.inr (Or.inl (outer.side_positive huv.symm hvb))
    · by_cases hub : u = b
      · subst u
        by_cases hva : v = a
        · subst v
          exact Or.inr (Or.inr (outer.side_positive hvw.symm huw.symm))
        · exact Or.inr (Or.inl (outer.side_positive hva huv.symm))
      · exact Or.inl (outer.side_positive hua hub)
  have hsum : 0 < f u + f v + f w := by
    rcases onePositive with ha | hb | hc <;> linarith [h u, h v, h w]
  rw [← mul_div_assoc, mul_add, mul_add]
  exact div_pos hsum (by norm_num)

/-- An insertion at the centroid of any noncollapsed triple preserves the
specified outer face. -/
theorem OuterTriangle.extend_centroid {n : ℕ} {p : Config n} {a b c u v w : Fin n}
    (outer : OuterTriangle p a b c) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    OuterTriangle (Fin.lastCases (triangleCenter (p u) (p v) (p w)) p)
      a.castSucc b.castSucc c.castSucc := by
  constructor
  · simpa only [Fin.lastCases_castSucc] using outer.1
  · intro x ha hb hc
    induction x using Fin.lastCases with
    | last =>
      simpa only [Fin.lastCases_castSucc, Fin.lastCases_last] using
        ⟨outer.side_positive_centroid huv huw hvw,
          outer.cycle.side_positive_centroid huv huw hvw,
          outer.cycle.cycle.side_positive_centroid huv huw hvw⟩
    | cast i =>
      simpa only [Fin.lastCases_castSucc] using outer.2 i
        (fun eq => ha (congrArg Fin.castSucc eq)) (fun eq => hb (congrArg Fin.castSucc eq))
        (fun eq => hc (congrArg Fin.castSucc eq))

end StackedFamily
