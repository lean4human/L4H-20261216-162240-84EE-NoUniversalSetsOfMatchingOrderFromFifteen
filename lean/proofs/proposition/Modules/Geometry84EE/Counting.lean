import Target
import Mathlib.Tactic

theorem universal45_card_lower {n : ℕ} {P : Finset Pt45} (h : universal45 n P) :
    n ≤ P.card := by
  let p (i : Fin n) : Pt45 := WithLp.toLp 2 (fun _ : Fin 2 => (i.val : ℝ))
  have hp : Function.Injective p := by
    intro x y he
    apply Fin.ext
    exact Nat.cast_injective (congrArg (fun q : Pt45 => q 0) he)
  have planar : planar45 (⊥ : SimpleGraph (Fin n)) := by
    refine ⟨p, ⟨hp, ?_⟩, ?_⟩
    · simp
    · simp
  obtain ⟨q, hq, hmem⟩ := h ⊥ planar
  let f (i : Fin n) : P := ⟨q i, hmem i⟩
  have hfi : Function.Injective f := fun _ _ he => hq.1.1 (congrArg Subtype.val he)
  simpa using Fintype.card_le_of_injective f hfi

private def cubic45 (n : ℕ) : ℕ := (5 * n + 12) * (n - 1) * (n - 2)

private theorem cubic45_step (k : ℕ) : cubic45 (16 + k) < 2 * cubic45 (15 + k) := by
  have h : 2 * cubic45 (15 + k) =
      cubic45 (16 + k) + (5 * k^3 + 207 * k^2 + 2800 * k + 12348) := by
    unfold cubic45
    rw [show 15 + k - 1 = k + 14 by omega, show 15 + k - 2 = k + 13 by omega,
      show 16 + k - 1 = k + 15 by omega, show 16 + k - 2 = k + 14 by omega]
    ring
  omega

theorem counting_obstruction45 (n : ℕ) (hn : 15 ≤ n) :
    (5 * n + 12) * (n - 1) * (n - 2) < 2^(n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  change cubic45 (15 + k) < 2^(15 + k - 1)
  induction k with
  | zero => decide
  | succ k ih =>
    have h₁ : 15 + (k + 1) = 16 + k := by omega
    have h₂ : 16 + k - 1 = (15 + k - 1) + 1 := by omega
    rw [h₁, h₂, pow_succ]
    exact (cubic45_step k).trans (by omega)

theorem target45_of_counting_inequality
    (h : ∀ n, 15 ≤ n → ∀ P : Finset Pt45, universal45 n P → P.card = n →
      2^(n - 1) ≤ (5 * n + 12) * (n - 1) * (n - 2)) :
    (∀ n : ℕ, 15 ≤ n → ∀ P : Finset Pt45, universal45 n P → n < P.card) := by
  intro n hn P hP
  have hcard := universal45_card_lower hP
  by_contra! hnot
  exact (not_le_of_gt (counting_obstruction45 n hn)) (h n hn P hP (Nat.le_antisymm hnot hcard))


theorem no_same_size_of_stacked_graph_counts (n : ℕ) (hn : 15 ≤ n)
    (h : 8 * (2^(n - 4) * (n - 3).factorial) ≤ (5 * n + 12) * (n - 1).factorial) :
    False := by
  have hpow : 2^(n - 1) = 8 * 2^(n - 4) := by
    rw [show n - 1 = 3 + (n - 4) by omega, pow_add]
    rfl
  have hfact : (n - 1).factorial = (n - 1) * (n - 2) * (n - 3).factorial := by
    calc
      (n - 1).factorial = (n - 1) * (n - 2).factorial := by
        rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
      _ = _ := by
        rw [show (n - 2).factorial = (n - 2) * (n - 3).factorial by
          rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ]]
        ring
  rw [hfact, ← mul_assoc 8, ← hpow, ← mul_assoc (5 * n + 12), ← mul_assoc (5 * n + 12)] at h
  have hk : 0 < (n - 3).factorial := Nat.factorial_pos _
  have hh : 2^(n - 1) ≤ (5 * n + 12) * (n - 1) * (n - 2) := by
    exact Nat.le_of_mul_le_mul_right h hk
  exact (not_le_of_gt (counting_obstruction45 n hn)) hh
