import Geometry84EE.ExternalStar

namespace StackedFamily

open QuartetGeometry GeneralPosition

private theorem orient_endpoint (a b : Pt45) : orient a b a = 0 ∧ orient a b b = 0 := by
  unfold orient
  constructor <;> ring

/-- Insert a vertex next to three boundary vertices, choosing either of the
three child faces by naming its omitted vertex first. -/
theorem exterior_step {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    {p : Fin n → Pt45} {a b c : Fin n}
    (draw : Strict45 (G.comap Fin.castSucc) p) (outer : OuterTriangle p a b c)
    (neighbors : ∀ i : Fin n, G.Adj (Fin.last n) i.castSucc → i = a ∨ i = b ∨ i = c) :
    let q := Fin.lastCases (newApex (p a) (p b) (p c)) p
    Strict45 G q ∧ OuterTriangle q (Fin.last n) b.castSucc c.castSucc := by
  let A := p a
  let B := p b
  let C := p c
  let s := orient A B C
  let v := newApex A B C
  have sNe : s ≠ 0 := outer.1
  have sSq : 0 < s*s := mul_self_pos.mpr sNe
  have rot₁ : orient B C A = s := orient_rotate A B C
  have rot₂ : orient C A B = s := (orient_rotate B C A).trans rot₁
  have oldStrict (i : Fin n) (ha : i ≠ a) (hb : i ≠ b) (hc : i ≠ c) :
      0 < s * orient A B (p i) ∧ 0 < s * orient B C (p i) ∧ 0 < s * orient C A (p i) := by
    have h := outer.2 i ha hb hc
    change 0 < s * orient A B (p i) ∧ 0 < orient B C A * orient B C (p i) ∧
      0 < orient C A B * orient C A (p i) at h
    rwa [rot₁, rot₂] at h
  have oldNonneg (i : Fin n) :
      0 ≤ s * orient A B (p i) ∧ 0 ≤ s * orient B C (p i) ∧ 0 ≤ s * orient C A (p i) := by
    by_cases ea : i = a
    · subst i
      change 0 ≤ s * orient A B A ∧ 0 ≤ s * orient B C A ∧ 0 ≤ s * orient C A A
      simp [rot₁, (orient_endpoint A B).1, (orient_endpoint C A).2, sSq.le]
    by_cases eb : i = b
    · subst i
      change 0 ≤ s * orient A B B ∧ 0 ≤ s * orient B C B ∧ 0 ≤ s * orient C A B
      simp [rot₂, (orient_endpoint A B).2, (orient_endpoint B C).1, sSq.le]
    by_cases ec : i = c
    · subst i
      change 0 ≤ s * orient A B C ∧ 0 ≤ s * orient B C C ∧ 0 ≤ s * orient C A C
      change 0 ≤ s*s ∧ _
      simp [(orient_endpoint B C).2, (orient_endpoint C A).1, sSq.le]
    obtain ⟨u,w,y⟩ := oldStrict i ea eb ec
    exact ⟨u.le,w.le,y.le⟩
  have bcStrict (i : Fin n) (hb : i ≠ b) (hc : i ≠ c) : 0 < s * orient B C (p i) := by
    by_cases eq : i = a
    · subst i
      change 0 < s * orient B C A
      rwa [rot₁]
    · exact (oldStrict i eq hb hc).2.1
  have hvAB : s * orient A B v < 0 := by
    rw [(newApex_orientations A B C A).2.2.1]
    change s * (-(1/2) * s) < 0
    nlinarith
  have hvCA : s * orient C A v < 0 := by
    rw [(newApex_orientations A B C A).2.2.2.1]
    change s * (-(1/2) * s) < 0
    nlinarith
  refine ⟨strict_extend_external_star draw ⟨A,B,s,hvAB, fun i => (oldNonneg i).1⟩ ?_, ?_⟩
  · intro i adj
    rcases neighbors i adj with rfl | rfl | rfl
    · exact ⟨A,B,s,hvAB,(orient_endpoint A B).1, fun i => (oldNonneg i).1⟩
    · exact ⟨A,B,s,hvAB,(orient_endpoint A B).2, fun i => (oldNonneg i).1⟩
    · exact ⟨C,A,s,hvCA,(orient_endpoint C A).1, fun i => (oldNonneg i).2.2⟩
  · constructor
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      change orient v B C ≠ 0
      rw [← orient_rotate v B C, (newApex_orientations A B C A).2.2.2.2]
      exact mul_ne_zero (by norm_num) sNe
    · intro i hv hb hc
      induction i using Fin.lastCases with
      | last => exact (hv rfl).elim
      | cast i =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact oriented_inside_newApex (oldNonneg i).1
          (bcStrict i (fun eq => hb (congrArg Fin.castSucc eq)) (fun eq => hc (congrArg Fin.castSucc eq)))
          (oldNonneg i).2.2

end StackedFamily
