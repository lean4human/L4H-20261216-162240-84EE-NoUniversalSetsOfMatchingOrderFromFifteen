import Geometry84EE.Counting
import Mathlib.Data.Fintype.Perm

namespace PlacementCounting

/-- Every successful drawing on exactly as many sites as vertices is a
bijection to the site set. -/
noncomputable def placementEquiv {n : ℕ} {P : Finset Pt45} (size : P.card = n) :
    Fin n ≃ P := Fintype.equivOfCardEq (by simpa using size.symm)

theorem strict_placement_as_permutation {n : ℕ} {P : Finset Pt45} (size : P.card = n)
    {G : SimpleGraph (Fin n)} (universal : universal45 n P) (planar : planar45 G) :
    ∃ perm : Equiv.Perm (Fin n),
      Strict45 G (fun i => (placementEquiv size (perm i)).val) := by
  classical
  obtain ⟨p, draw, mem⟩ := universal G planar
  let intoSites (i : Fin n) : P := ⟨p i, mem i⟩
  have injective : Function.Injective intoSites := fun _ _ eq =>
    draw.1.1 (congrArg Subtype.val eq)
  have surj : Function.Surjective ((placementEquiv size).symm ∘ intoSites) :=
    (Finite.injective_iff_surjective.mp ((placementEquiv size).symm.injective.comp injective))
  let perm := Equiv.ofBijective ((placementEquiv size).symm ∘ intoSites)
    ⟨(placementEquiv size).symm.injective.comp injective, surj⟩
  refine ⟨perm, ?_⟩
  have hp : (fun i => (placementEquiv size (perm i)).val) = p := by
    funext i
    change (placementEquiv size ((placementEquiv size).symm (intoSites i))).val = p i
    rw [Equiv.apply_symm_apply]
  rwa [hp]

/-- The same placement cannot account for two members of a family
satisfying fixed-placement uniqueness. -/
theorem family_card_le_good_placements {n : ℕ} {P : Finset Pt45}
    (size : P.card = n) (universal : universal45 n P)
    (family : Finset (SimpleGraph (Fin n))) (planar : ∀ G ∈ family, planar45 G)
    (good : Finset (Equiv.Perm (Fin n)))
    (allowed : ∀ G ∈ family, ∀ perm,
      Strict45 G (fun i => (placementEquiv size (perm i)).val) → perm ∈ good)
    (unique : ∀ G ∈ family, ∀ H ∈ family, ∀ perm : Equiv.Perm (Fin n),
      Strict45 G (fun i => (placementEquiv size (perm i)).val) →
      Strict45 H (fun i => (placementEquiv size (perm i)).val) → G = H) :
    family.card ≤ good.card := by
  classical
  let witness (G : family) :=
    strict_placement_as_permutation size universal (planar G G.property)
  let choose (G : family) : good :=
    ⟨(witness G).choose, allowed G G.property _ (witness G).choose_spec⟩
  have inj : Function.Injective choose := by
    intro G H eq
    have same : (witness G).choose = (witness H).choose := congrArg Subtype.val eq
    apply Subtype.ext
    exact unique G G.property H H.property _ (witness G).choose_spec
      (same.symm ▸ (witness H).choose_spec)
  simpa using Fintype.card_le_of_injective choose inj

/-- Frozen nonuniversality follows from the three quantitative ingredients
in Cardinal, Hoffmann and Kusters: a large planar family, uniqueness for a
fixed bijection and sufficiently many forbidden permutations. -/
theorem obstruction_from_forbidden_placements {n : ℕ} (hn : 15 ≤ n) {P : Finset Pt45}
    (size : P.card = n) (universal : universal45 n P)
    (family : Finset (SimpleGraph (Fin n)))
    (many : 2^(n - 4) * (n - 3).factorial ≤ family.card)
    (planar : ∀ G ∈ family, planar45 G)
    (forbidden : Finset (Equiv.Perm (Fin n)))
    (manyForbidden : 3 * (n - 4) * (n - 1).factorial ≤ 8 * forbidden.card)
    (excludes : ∀ G ∈ family, ∀ perm ∈ forbidden,
      ¬ Strict45 G (fun i => (placementEquiv size (perm i)).val))
    (unique : ∀ G ∈ family, ∀ H ∈ family, ∀ perm : Equiv.Perm (Fin n),
      Strict45 G (fun i => (placementEquiv size (perm i)).val) →
      Strict45 H (fun i => (placementEquiv size (perm i)).val) → G = H) : False := by
  classical
  let good := (Finset.univ : Finset (Equiv.Perm (Fin n))) \ forbidden
  have bound := family_card_le_good_placements size universal family planar good
    (fun G hG perm draw => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun bad => excludes G hG perm bad draw⟩) unique
  have partition : good.card + forbidden.card = n.factorial := by
    rw [show good.card = Fintype.card (Equiv.Perm (Fin n)) - forbidden.card by simp [good, Finset.card_sdiff]]
    rw [Nat.sub_add_cancel (by simpa using forbidden.card_le_univ)]
    simp [Fintype.card_perm]
  have factorial : n.factorial = n * (n - 1).factorial := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, Nat.factorial_succ]
    congr 1
    omega
  have difference : 8 * n = 3 * (n - 4) + (5 * n + 12) := by omega
  have total : 8 * (good.card + forbidden.card) =
      3 * (n - 4) * (n - 1).factorial + (5 * n + 12) * (n - 1).factorial := by
    rw [partition, factorial, ← mul_assoc, difference, add_mul]
  apply no_same_size_of_stacked_graph_counts n hn
  have goodBound : 8 * good.card ≤ (5 * n + 12) * (n - 1).factorial := by
    rw [mul_add] at total
    omega
  exact (Nat.mul_le_mul_left _ (many.trans bound)).trans goodBound

private theorem exponential_exceeds_factorial_ratio (n : ℕ) (hn : 16 ≤ n) :
    n * (n - 1) * (n - 2) < 2 ^ (n - 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    have grow : (16 + (k + 1)) * (16 + (k + 1) - 1) * (16 + (k + 1) - 2) ≤
        2 * ((16 + k) * (16 + k - 1) * (16 + k - 2)) := by
      rw [show 16 + (k + 1) - 1 = 16 + k by omega,
        show 16 + (k + 1) - 2 = 15 + k by omega,
        show 16 + k - 1 = 15 + k by omega,
        show 16 + k - 2 = 14 + k by omega]
      have h : 16 + (k + 1) ≤ 2 * (14 + k) := by omega
      calc
        _ ≤ (2 * (14 + k)) * (16 + k) * (15 + k) := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ h)
        _ = _ := by ring
    refine grow.trans_lt ?_
    rw [show 16 + (k + 1) - 4 = (16 + k - 4) + 1 by omega, pow_succ, mul_comm _ 2]
    exact Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide)

/-- From order sixteen the full permutation count is already too small.
No estimate for the number of forbidden permutations is needed there. -/
theorem obstruction_from_family_sixteen {n : ℕ} (hn : 16 ≤ n) {P : Finset Pt45}
    (size : P.card = n) (universal : universal45 n P)
    (family : Finset (SimpleGraph (Fin n)))
    (many : 2^(n - 4) * (n - 3).factorial ≤ family.card)
    (planar : ∀ G ∈ family, planar45 G)
    (unique : ∀ G ∈ family, ∀ H ∈ family, ∀ perm : Equiv.Perm (Fin n),
      Strict45 G (fun i => (placementEquiv size (perm i)).val) →
      Strict45 H (fun i => (placementEquiv size (perm i)).val) → G = H) : False := by
  classical
  have card := family_card_le_good_placements size universal family planar Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _) unique
  simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at card
  have factorial : n.factorial = n * (n - 1) * (n - 2) * (n - 3).factorial := by
    have step (j : ℕ) (hj : 0 < j) : j.factorial = j * (j - 1).factorial := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.factorial_succ]
      congr 1
      omega
    calc
      n.factorial = n * (n - 1).factorial := step n (by omega)
      _ = n * ((n - 1) * (n - 1 - 1).factorial) := by rw [step (n - 1) (by omega)]
      _ = n * ((n - 1) * ((n - 2) * (n - 3).factorial)) := by
        rw [show n - 1 - 1 = n - 2 by omega, step (n - 2) (by omega),
          show n - 2 - 1 = n - 3 by omega]
      _ = _ := by ring
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (exponential_exceeds_factorial_ratio n hn)
    (Nat.factorial_pos _))) (factorial ▸ (many.trans card))

/-- At order fifteen, excluding one quarter of all permutations suffices. -/
theorem obstruction_at_fifteen_from_quarter {P : Finset Pt45}
    (size : P.card = 15) (universal : universal45 15 P)
    (family : Finset (SimpleGraph (Fin 15))) (many : 2^11 * (12 : ℕ).factorial ≤ family.card)
    (planar : ∀ G ∈ family, planar45 G)
    (forbidden : Finset (Equiv.Perm (Fin 15)))
    (quarter : (15 : ℕ).factorial ≤ 4 * forbidden.card)
    (excludes : ∀ G ∈ family, ∀ p ∈ forbidden,
      ¬ Strict45 G (fun i => (placementEquiv size (p i)).val))
    (unique : ∀ G ∈ family, ∀ H ∈ family, ∀ p : Equiv.Perm (Fin 15),
      Strict45 G (fun i => (placementEquiv size (p i)).val) →
      Strict45 H (fun i => (placementEquiv size (p i)).val) → G = H) : False := by
  classical
  have hF : family.card ≤ (15 : ℕ).factorial - forbidden.card := by
    have card := family_card_le_good_placements size universal family planar
      ((Finset.univ : Finset (Equiv.Perm (Fin 15))) \ forbidden)
      (fun G hG p draw => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun bad => excludes G hG p bad draw⟩) unique
    simpa [Finset.card_sdiff, Fintype.card_perm] using card
  norm_num at quarter many hF
  omega

end PlacementCounting
