import Geometry84EE.OuterInsertion
import Geometry84EE.StrictStar

namespace StackedFamily

open QuartetGeometry GeneralPosition

private theorem segment_nonneg_side {a b r s z : Pt45} {sign : ℝ}
    (hr : 0 ≤ sign * orient a b r) (hs : 0 ≤ sign * orient a b s)
    (mem : z ∈ segment ℝ r s) : 0 ≤ sign * orient a b z := by
  rw [segment_eq_image] at mem
  obtain ⟨t, ht, rfl⟩ := mem
  rw [orient_interpolate]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hr, mul_nonneg ht.1 hs]

/-- Extend a strict drawing by one exterior vertex. For each new edge,
a supporting line through its old endpoint separates the new vertex
strictly from every old vertex. -/
theorem strict_extend_external_star {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    {p : Fin n → Pt45} {z : Pt45}
    (draw : Strict45 (G.comap Fin.castSucc) p)
    (outside : ∃ a b : Pt45, ∃ sign : ℝ,
      sign * orient a b z < 0 ∧ ∀ i, 0 ≤ sign * orient a b (p i))
    (supported : ∀ i : Fin n, G.Adj (Fin.last n) i.castSucc →
      ∃ a b : Pt45, ∃ sign : ℝ, sign * orient a b z < 0 ∧
        orient a b (p i) = 0 ∧ ∀ j, 0 ≤ sign * orient a b (p j)) :
    Strict45 G (Fin.lastCases z p) := by
  have hi := (separated_of_strict draw).1
  obtain ⟨a,b,sign,outZ,oldNonneg⟩ := outside
  have z_ne (i : Fin n) : z ≠ p i := by
    intro eq
    have h := oldNonneg i
    rw [← eq] at h
    exact (not_lt_of_ge h) outZ
  have ve (i j : Fin n) (adj : G.Adj (Fin.last n) i.castSucc) (hne : j ≠ i) :
      p j ∉ segment ℝ z (p i) := by
    intro mem
    obtain ⟨a,b,s,op,bd,side⟩ := supported i adj
    have same := external_segment_meets_only_endpoint s op bd (side j) (side j) mem
      (left_mem_segment ℝ _ _)
    exact hi j i hne same
  have ee (i j k : Fin n) (adj : G.Adj (Fin.last n) i.castSucc) (old : G.Adj j.castSucc k.castSucc) (hij : i ≠ j) (hik : i ≠ k) :
      ¬ (segment ℝ z (p i) ∩ segment ℝ (p j) (p k)).Nonempty := by
    rintro ⟨w, hw, hw'⟩
    obtain ⟨a,b,s,op,bd,side⟩ := supported i adj
    have eq := external_segment_meets_only_endpoint s op bd (side j) (side k) hw hw'
    have hex := (draw.2 j k old i (eq ▸ hw'))
    exact hex.elim hij hik
  refine strict_extend_star draw z_ne ?_ ve ee
  intro i j _ mem
  exact (not_lt_of_ge (segment_nonneg_side (oldNonneg i) (oldNonneg j) mem)) outZ

end StackedFamily
