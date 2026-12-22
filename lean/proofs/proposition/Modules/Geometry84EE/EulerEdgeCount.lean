import Geometry84EE.EulerStrictBridge
import Geometry84EE.PrefixUniqueness

namespace StackedFamily

open SimpleGraph Equiv.Perm

/-- If a finite permutation has no cycles of length one or two, there are at
least three elements for each of its orbits. -/
theorem three_mul_orbitCount_le {α : Type*} [Finite α] (f : Equiv.Perm α)
    (h₁ : ∀ a, f a ≠ a) (h₂ : ∀ a, f (f a) ≠ a) :
    3 * permOrbitCount f ≤ Nat.card α := by
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let darts (a : α) : Fin 3 → α := ![a, f a, f (f a)]
  have dinj (a : α) : Function.Injective (darts a) := by
    intro i j he
    have h₁' := h₁ a
    have h₁'' := h₁ (f a)
    have h₂' := h₂ a
    fin_cases i <;> fin_cases j <;>
      simp [darts, h₁', h₁'.symm, h₁'', h₁''.symm, h₂', h₂'.symm] at he ⊢
  let lift : Q × Fin 3 → α := fun p => darts p.1.out p.2
  have orbit (q : Q) (i : Fin 3) : (Quotient.mk _ (darts q.out i) : Q) = q := by
    refine Eq.trans (Quotient.sound ?_) (Quotient.out_eq' q)
    change f.SameCycle (darts q.out i) q.out
    apply Equiv.Perm.SameCycle.symm
    fin_cases i
    · exact ⟨0, by simp [darts]⟩
    · exact ⟨1, by simp [darts]⟩
    · exact ⟨2, by simp [darts, zpow_ofNat, pow_succ', Equiv.Perm.mul_apply]⟩
  have inj : Function.Injective lift := by
    rintro ⟨q,i⟩ ⟨r,j⟩ e
    have hq : q = r := by
      change darts q.out i = darts r.out j at e
      rw [← orbit q i, ← orbit r j, e]
    subst r
    exact Prod.ext rfl (dinj _ e)
  have h := Nat.card_le_card_of_injective lift inj
  rw [Nat.card_prod, Nat.card_fin] at h
  simpa [Q, permOrbitCount, Nat.mul_comm] using h

private theorem face_next_ne {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : R.facePerm d ≠ d := by
  intro eq
  have h := R.fst_facePerm d
  rw [eq] at h
  exact d.fst_ne_snd h

private theorem face_next_next_ne {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme)
    (neighbors : ∀ v : V, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b)
    (d : G.Dart) : R.facePerm (R.facePerm d) ≠ d := by
  intro eq
  have hfst := R.fst_facePerm d
  have hsnd := R.fst_facePerm (R.facePerm d)
  rw [eq] at hsnd
  have he : R.facePerm d = d.symm := by
    apply Dart.ext
    exact Prod.ext hfst hsnd.symm
  have hfix : R.rot d.symm = d.symm := he
  obtain ⟨a,b,ha,hb,hab⟩ := neighbors d.snd
  have hg (w : V) (hw : G.Adj d.snd w) : w = d.fst := by
    let v : G.Dart := ⟨(d.snd,w),hw⟩
    obtain ⟨k,hk⟩ := R.sameCycle_of_fst_eq (d₁ := d.symm) (d₂ := v) rfl
    rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hk
    exact congrArg (fun d : G.Dart => d.snd) hk.symm
  exact hab ((hg a ha).trans (hg b hb).symm)

private theorem dart_card_for_fin {n : ℕ} (G : SimpleGraph (Fin n)) :
    Nat.card G.Dart = 2 * Nat.card G.edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges, G.edgeFinset_card,
    Nat.card_eq_fintype_card]

/-- The Euler bound for a strict drawing whose vertices have at least two
different neighbors. Cycle counts are taken from the ported rotation system. -/
theorem strict_edge_bound_two_neighbors {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (p : Fin n → Pt45) (draw : Strict45 G p)
    (neighbors : ∀ v : Fin n, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b) :
    G.edgeSet.ncard + 6 ≤ 3 * n := by
  classical
  obtain ⟨R,hR⟩ := CanonicalSourceBridge.planar45_has_euler_rotation ⟨p,draw⟩
  have hFaces := three_mul_orbitCount_le R.facePerm (face_next_ne R) (face_next_next_ne R neighbors)
  rw [dart_card_for_fin G] at hFaces
  have hIso : isoCount G = 0 := by
    unfold isoCount
    let : IsEmpty {v : Fin n // ∀ w, ¬ G.Adj v w} := ⟨fun v => by
      obtain ⟨a, _, ha, _, _⟩ := neighbors v.val
      exact v.property a ha⟩
    exact Nat.card_of_isEmpty
  have hComp : 0 < compCount G := by
    unfold compCount
    let : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0,hn⟩⟩
    exact Nat.card_pos
  rw [isPlanarMap_iff, RotationScheme.eulerChar, RotationScheme.faceCount, hIso, add_zero,
    Nat.card_fin] at hR
  change Nat.card G.edgeSet + 6 ≤ 3 * n
  omega

end StackedFamily
