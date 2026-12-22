import Geometry84EE.GraphHistory

open Finset SimpleGraph
open scoped Classical

namespace StackedFamily

private noncomputable def olderNeighbors {m : ℕ} (h : FaceHistory m) (b : Fin (m+4)) :
    Finset (Fin (m+4)) := univ.filter fun a => earlierAdj h a b

private theorem olderNeighbors_card {m : ℕ} (h : FaceHistory m) (b : Fin (m+4)) :
    (olderNeighbors h b).card = if b.val < 4 then b.val else 3 := by
  classical
  by_cases hb : b.val < 4
  · have eq : olderNeighbors h b = Iio b := by
      ext a
      simp only [olderNeighbors, earlierAdj, hb, true_or, and_true, mem_filter, mem_univ,
        true_and, mem_Iio, Fin.lt_def]
    simp [eq, Fin.card_Iio, hb]
  · let i : Fin m := ⟨b.val - 4, by have := b.isLt; omega⟩
    have hib : i.val+4 = b.val := by dsimp [i]; omega
    let e : ↥(insertedNeighbors h i) → Fin (m+4) := fun a =>
      ⟨a.val, (insertedNeighbors_lt h i a.property).trans (by omega)⟩
    have inj : Function.Injective e := fun _ _ he => Subtype.ext (congrArg Fin.val he)
    have eq : olderNeighbors h b = univ.image e := by
      ext a
      constructor
      · intro hm
        obtain ⟨_, small | ⟨j,hj,hjmem⟩⟩ := (mem_filter.mp hm).2
        · exact (hb small).elim
        · have hij : j = i := Fin.ext (by omega)
          subst j
          exact mem_image.mpr ⟨⟨a.val,hjmem⟩,mem_univ _, rfl⟩
      · intro hm
        obtain ⟨a', _, rfl⟩ := mem_image.mp hm
        exact mem_filter.mpr ⟨mem_univ _, insertedNeighbors_lt h i a'.property |>.trans_eq hib,
          Or.inr ⟨i,hib,a'.property⟩⟩
    rw [eq, card_image_of_injective _ inj, card_univ, Fintype.card_coe,
      insertedNeighbors_card, ite_eq_right hb]

private theorem edges_eq_sum {m : ℕ} (h : FaceHistory m) :
    (buildGraph h).edgeFinset.card = ∑ b : Fin (m+4), (olderNeighbors h b).card := by
  classical
  rw [← card_sigma]
  symm
  apply card_bij (fun (i : Sigma fun _ : Fin (m+4) => Fin (m+4)) _ => s(i.2,i.1))
  · intro i hi
    exact mem_edgeFinset.mpr (Or.inl (mem_filter.mp (mem_sigma.mp hi).2).2)
  · intro i hi j hj eq
    obtain ⟨h₁,h₂⟩ := ((Sym2.eq_iff.mp eq).resolve_right fun ⟨h₁,h₂⟩ => by
      have hi' := ((mem_filter.mp (mem_sigma.mp hi).2).2).1
      have hj' := ((mem_filter.mp (mem_sigma.mp hj).2).2).1
      simp only [h₁,h₂] at hi'
      omega)
    cases i
    cases j
    cases h₁
    cases h₂
    rfl
  · intro ed he
    induction ed using Sym2.ind with
    | h a b =>
      rcases mem_edgeFinset.mp he with hab | hba
      · exact ⟨⟨b,a⟩,mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hab⟩⟩,rfl⟩
      · exact ⟨⟨a,b⟩,mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hba⟩⟩,Sym2.eq_swap⟩

/-- Every history on an initial K4 inserts exactly three edges per new vertex. -/
theorem buildGraph_edge_count {m : ℕ} (h : FaceHistory m) :
    (buildGraph h).edgeSet.ncard + 6 = 3 * (m+4) := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, edges_eq_sum]
  simp_rw [olderNeighbors_card]
  have sumFormula (m : ℕ) : (∑ b : Fin (m+4), if b.val < 4 then b.val else 3) = 6 + 3*m := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, show ¬ m + 4 < 4 by omega,
        ite_false, ih]
      omega
  rw [sumFormula]
  omega

end StackedFamily
