import Geometry84EE.OuterHistory

namespace StackedFamily

open GeneralPosition

theorem top_triangle_strict : Strict45 (⊤ : SimpleGraph (Fin 3)) (parabola : Config 3) := by
  apply strict_of_separated
  refine ⟨?_, ?_, ?_⟩
  · intro i j hne he
    have eq := congrArg (fun x : Pt45 => x 0) he
    change (i.val : ℝ) = (j.val : ℝ) at eq
    exact hne (Fin.ext (by exact_mod_cast eq))
  · intro i j k hij hki hkj hk
    have zero := QuartetGeometry.orient_segment_zero hk
    exact parabola_noThree i j k hij.ne hki.symm hkj.symm zero
  · intro i j k l hij hkl hik hil hjk hjl
    have impossible : ∀ i j k l : Fin 3, i ≠ j → k ≠ l →
        i ≠ k → i ≠ l → j ≠ k → j ≠ l → False := by
      intro i j k l hij hkl hik hil hjk hjl
      let f : Fin 4 → Fin 3 := ![i,j,k,l]
      have inj : Function.Injective f := by
        intro a b he
        fin_cases a <;> fin_cases b <;>
          simp [f, hij, hij.symm, hkl, hkl.symm, hik, hik.symm, hil, hil.symm,
            hjk, hjk.symm, hjl, hjl.symm] at he ⊢
      have h := Fintype.card_le_of_injective f inj
      simp only [Fintype.card_fin] at h
      omega
    exact (impossible i j k l hij.ne hkl.ne hik hil hjk hjl).elim

theorem top_triangle_outer : OuterTriangle (parabola : Config 3) 0 1 2 := by
  refine ⟨parabola_noThree 0 1 2 (by decide) (by decide) (by decide), ?_⟩
  intro i h0 h1 h2
  fin_cases i
  · exact (h0 rfl).elim
  · exact (h1 rfl).elim
  · exact (h2 rfl).elim

private theorem top_four_one_outer :
    ∃ p : Config 4, Strict45 (⊤ : SimpleGraph (Fin 4)) p ∧ OuterTriangle p 3 1 2 := by
  have draw : Strict45 ((⊤ : SimpleGraph (Fin 4)).comap Fin.castSucc) (parabola : Config 3) := by
    have eq : (⊤ : SimpleGraph (Fin 4)).comap Fin.castSucc = ⊤ := by
      ext i j
      change i.castSucc ≠ j.castSucc ↔ i ≠ j
      exact ⟨fun hne eq => hne (congrArg Fin.castSucc eq), (Fin.castSucc_injective _).ne⟩
    rw [eq]
    exact top_triangle_strict
  have neighbors (i : Fin 3) (_ : (⊤ : SimpleGraph (Fin 4)).Adj (Fin.last 3) i.castSucc) :
      i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  exact ⟨_, exterior_step draw top_triangle_outer neighbors⟩

/-- The complete graph on four labels has a strict drawing with any given
three distinct labels as the outer triangle. -/
theorem top_four_with_outer {a b c : Fin 4} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ p : Config 4, Strict45 (⊤ : SimpleGraph (Fin 4)) p ∧ OuterTriangle p a b c := by
  classical
  have fourth : ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    let corners : Finset (Fin 4) := {a,b,c}
    have card : corners.card = 3 := by
      simp [corners, Finset.card_insert_of_notMem, ab, ac, bc]
    have ex : ∃ d, d ∉ corners := by
      by_contra! all
      have eq : corners = Finset.univ := Finset.eq_univ_of_forall all
      rw [eq, Finset.card_univ, Fintype.card_fin] at card
      omega
    obtain ⟨d, hd⟩ := ex
    exact ⟨d, by simpa [corners] using hd⟩
  obtain ⟨d,da,db,dc⟩ := fourth
  let f : Fin 4 → Fin 4 := ![d,b,c,a]
  have inj : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [f, ab, ab.symm, ac, ac.symm, bc, bc.symm,
      da, da.symm, db, db.symm, dc, dc.symm] at eq ⊢
  let e := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  obtain ⟨p, hdraw, houter⟩ := top_four_one_outer
  let q := p ∘ e.symm
  refine ⟨q, ?_, ?_⟩
  · have good := strict_comap_embedding hdraw e.symm.toEmbedding
    have heq : (⊤ : SimpleGraph (Fin 4)).comap e.symm.toEmbedding = ⊤ := by
      ext i j
      change e.symm i ≠ e.symm j ↔ i ≠ j
      exact ⟨fun hne eq => hne (congrArg e.symm eq), e.symm.injective.ne⟩
    rw [heq] at good
    exact good
  · have ea : e.symm a = 3 := e.symm_apply_eq.mpr rfl
    have eb : e.symm b = 1 := e.symm_apply_eq.mpr rfl
    have ec : e.symm c = 2 := e.symm_apply_eq.mpr rfl
    exact ⟨by simpa [q,ea,eb,ec] using houter.1, fun i ha hb hc => by
      have u := houter.2 (e.symm i)
        (ea ▸ e.symm.injective.ne ha) (eb ▸ e.symm.injective.ne hb) (ec ▸ e.symm.injective.ne hc)
      simpa [q,ea,eb,ec] using u⟩

theorem buildGraph_zero_with_outer (h : FaceHistory 0) {a b c : Fin 4}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ p : Config 4, Strict45 (buildGraph h) p ∧ OuterTriangle p a b c := by
  have eq : buildGraph h = ⊤ := by
    ext i j
    change (earlierAdj h i j ∨ earlierAdj h j i) ↔ i ≠ j
    have hi : i.val < 4 := i.isLt
    have hj : j.val < 4 := j.isLt
    simp only [earlierAdj, hi, hj, true_or, and_true]
    omega
  rw [eq]
  exact top_four_with_outer ab ac bc

end StackedFamily
