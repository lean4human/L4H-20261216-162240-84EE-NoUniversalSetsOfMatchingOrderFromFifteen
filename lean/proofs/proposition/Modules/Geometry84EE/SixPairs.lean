import Mathlib

namespace SupportBridge

/-- Expand a sum over the six distinct pairs of four ordered labels.
The bijection to Fin 6 avoids normalizing nested Finset insertions
inside a geometrically defined indicator. -/
theorem sum_six_pairs {V : Type*} [LinearOrder V]
    {a b c d : V} (ab : a < b) (bc : b < c) (cd : c < d) (weight : V × V → ℕ) :
    let _ := Classical.decEq V
    ∑ e ∈ ({(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)} : Finset (V × V)), weight e =
      weight (a,b) + weight (a,c) + weight (a,d) + weight (b,c) + weight (b,d) +
        weight (c,d) := by
  dsimp only
  let _ := Classical.decEq V
  let f : Fin 6 → V × V := ![(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)]
  have ac := ab.trans bc
  have injective : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      simp [f, ab.ne, ab.ne', bc.ne, bc.ne', cd.ne, cd.ne',
        ac.ne, ac.ne', (bc.trans cd).ne, (bc.trans cd).ne'] at eq ⊢
  have image : Finset.univ.image f = ({(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)} : Finset _) := by
    ext e
    simp [f, Fin.exists_fin_succ]
    aesop
  rw [← image, Finset.sum_image (fun _ _ _ _ eq => injective eq), Fin.sum_univ_six]
  simp [f, Nat.add_assoc]

end SupportBridge
