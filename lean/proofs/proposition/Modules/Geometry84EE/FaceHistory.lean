import Mathlib

namespace StackedFamily

/-- A choice of a triangular face at each insertion following the initial K4. -/
abbrev FaceHistory (m : ℕ) := ∀ i : Fin m, Fin (2 * i.val + 4)

private theorem face_product (m : ℕ) :
    (∏ i : Fin m, (2 * i.val + 4)) = 2^m * (m+1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at *
    rw [ih, pow_succ]
    rw [show (m + 1 + 1).factorial = (m + 1 + 1) * (m + 1).factorial from Nat.factorial_succ (m+1)]
    ring

theorem faceHistory_card (m : ℕ) :
    Fintype.card (FaceHistory m) = 2^m * (m+1).factorial := by
  simp only [FaceHistory, Fintype.card_pi, Fintype.card_fin]
  exact face_product m

theorem faceHistory_card_order (n : ℕ) (hn : 4 ≤ n) :
    Fintype.card (FaceHistory (n-4)) = 2^(n-4) * (n-3).factorial := by
  rw [faceHistory_card, show n-4+1 = n-3 by omega]

end StackedFamily


namespace StackedFamily

/-- The source construction needs a graph-building map from face histories.
Once injectivity is proved by recovering the chosen face from the labeled graph,
this theorem gives the exact family lower bound. -/
theorem face_family_card_lower {n : ℕ} (hn : 4 ≤ n)
    {α : Type*} [Fintype α]
    (build : FaceHistory (n-4) → α)
    (injective : Function.Injective build) :
    2^(n-4) * (n-3).factorial ≤ Fintype.card α := by
  rw [← faceHistory_card_order n hn]
  exact Fintype.card_le_of_injective build injective

theorem face_family_card_fin15 {α : Type*} [Fintype α]
    (build : FaceHistory 11 → α)
    (injective : Function.Injective build) :
    2^11 * (12 : ℕ).factorial ≤ Fintype.card α := by
  have h := face_family_card_lower (n := 15) (hn := by omega) build injective
  norm_num at h ⊢
  exact h

end StackedFamily
