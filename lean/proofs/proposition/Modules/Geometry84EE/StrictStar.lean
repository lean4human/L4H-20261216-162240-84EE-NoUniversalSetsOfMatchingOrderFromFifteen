import Geometry84EE.Perturbation

namespace StackedFamily

open GeneralPosition

/-- Extend a strict drawing by one new vertex when its new edges avoid
the previous vertices and nonincident edges. -/
theorem strict_extend_star {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    {p : Fin n → Pt45} {z : Pt45}
    (draw : Strict45 (G.comap Fin.castSucc) p)
    (z_ne : ∀ i, z ≠ p i)
    (avoidOldEdge : ∀ i j : Fin n, G.Adj i.castSucc j.castSucc →
      z ∉ segment ℝ (p i) (p j))
    (ve : ∀ i j : Fin n, G.Adj (Fin.last n) i.castSucc →
      j ≠ i → p j ∉ segment ℝ z (p i))
    (ee : ∀ i j k : Fin n, G.Adj (Fin.last n) i.castSucc →
      G.Adj j.castSucc k.castSucc → i ≠ j → i ≠ k →
      ¬ (segment ℝ z (p i) ∩ segment ℝ (p j) (p k)).Nonempty) :
    Strict45 G (Fin.lastCases z p) := by
  obtain ⟨hi, hv, he⟩ := separated_of_strict draw
  apply strict_of_separated
  refine ⟨?_, ?_, ?_⟩
  · intro i j hne
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    all_goals simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    · exact (hne rfl).elim
    · exact z_ne _
    · exact (z_ne _).symm
    · exact hi _ _ (fun eq => hne (congrArg Fin.castSucc eq))
  · intro i j w adj hwi hwj
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact False.elim (G.irrefl adj)
    · induction w using Fin.lastCases
      · exact False.elim (hwi rfl)
      · simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using
          ve _ _ adj (fun eq => hwj (congrArg Fin.castSucc eq))
    · induction w using Fin.lastCases
      · exact False.elim (hwj rfl)
      · rw [segment_symm]
        simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using
          ve _ _ adj.symm (fun eq => hwi (congrArg Fin.castSucc eq))
    · induction w using Fin.lastCases
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        intro mem
        exact avoidOldEdge _ _ adj mem
      · simp only [Fin.lastCases_castSucc]
        exact hv _ _ _ adj (fun eq => hwi (congrArg Fin.castSucc eq))
          (fun eq => hwj (congrArg Fin.castSucc eq))
  · intro i j k l hij hkl hik hil hjk hjl
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      induction k using Fin.lastCases <;> induction l using Fin.lastCases
    all_goals try first
      | solve | exact False.elim (hik rfl)
      | solve | exact False.elim (hil rfl)
      | solve | exact False.elim (hjk rfl)
      | solve | exact False.elim (hjl rfl)
      | solve | exact False.elim (G.irrefl hij)
      | solve | exact False.elim (G.irrefl hkl)
    all_goals simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    · exact ee _ _ _ hij hkl (fun eq => hjk (congrArg Fin.castSucc eq))
        (fun eq => hjl (congrArg Fin.castSucc eq))
    · rw [segment_symm ℝ _ z]
      exact ee _ _ _ hij.symm hkl (fun eq => hik (congrArg Fin.castSucc eq))
        (fun eq => hil (congrArg Fin.castSucc eq))
    · rw [Set.inter_comm]
      exact ee _ _ _ hkl hij (fun eq => hil (congrArg Fin.castSucc eq.symm))
        (fun eq => hjl (congrArg Fin.castSucc eq.symm))
    · rw [Set.inter_comm, segment_symm ℝ _ z]
      exact ee _ _ _ hkl.symm hij (fun eq => hik (congrArg Fin.castSucc eq.symm))
        (fun eq => hjk (congrArg Fin.castSucc eq.symm))
    · exact he _ _ _ _ hij hkl (fun eq => hik (congrArg Fin.castSucc eq))
        (fun eq => hil (congrArg Fin.castSucc eq)) (fun eq => hjk (congrArg Fin.castSucc eq))
        (fun eq => hjl (congrArg Fin.castSucc eq))

end StackedFamily
