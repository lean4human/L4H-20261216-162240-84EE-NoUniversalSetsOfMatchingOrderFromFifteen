import Geometry84EE.Perturbation

namespace StackedFamily

open GeneralPosition

/-- All other placed vertices lie strictly on the interior side of each
edge of the triangle. The order of its three labels can be arbitrary. -/
def OuterTriangle {n : ℕ} (p : Config n) (a b c : Fin n) : Prop :=
  determinant (p a) (p b) (p c) ≠ 0 ∧
  ∀ x : Fin n, x ≠ a → x ≠ b → x ≠ c →
    0 < determinant (p a) (p b) (p c) * determinant (p a) (p b) (p x) ∧
    0 < determinant (p b) (p c) (p a) * determinant (p b) (p c) (p x) ∧
    0 < determinant (p c) (p a) (p b) * determinant (p c) (p a) (p x)

private theorem continuous_determinant {n : ℕ} (a b c : Fin n) :
    Continuous (fun p : Config n => determinant (p a) (p b) (p c)) := by
  unfold determinant
  fun_prop

theorem outerTriangle_open {n : ℕ} (a b c : Fin n) :
    IsOpen {p : Config n | OuterTriangle p a b c} := by
  classical
  let o (a b c : Fin n) : Config n → ℝ := fun p => determinant (p a) (p b) (p c)
  have cont (a b c : Fin n) : Continuous (o a b c) := continuous_determinant a b c
  have hprod (a b c x : Fin n) : IsOpen {p : Config n | 0 < o a b c p * o a b x p} :=
    isOpen_lt continuous_const ((cont a b c).mul (cont a b x))
  have eq : {p : Config n | OuterTriangle p a b c} =
      {p | o a b c p ≠ 0} ∩ ⋂ x : Fin n, ⋂ (_ : x ≠ a), ⋂ (_ : x ≠ b), ⋂ (_ : x ≠ c),
        ({p | 0 < o a b c p * o a b x p} ∩ {p | 0 < o b c a p * o b c x p} ∩
          {p | 0 < o c a b p * o c a x p}) := by
    ext p
    simp [OuterTriangle, o, and_assoc]
  rw [eq]
  apply IsOpen.inter ((isClosed_eq (cont a b c) continuous_const).isOpen_compl)
  repeat' (apply isOpen_iInter_of_finite; intro)
  exact ((hprod a b c _).inter (hprod b c a _)).inter (hprod c a b _)

/-- A strict drawing with a prescribed outer triangle can be put in general
position while retaining the same outer triangle labels. -/
theorem strict_noThree_with_outerTriangle {n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Config n} {a b c : Fin n} (draw : Strict45 G p) (outer : OuterTriangle p a b c) :
    ∃ q : Config n, Strict45 G q ∧ noThree q ∧ OuterTriangle q a b c := by
  let U := {q : Config n | Strict45 G q} ∩ {q | OuterTriangle q a b c}
  have op : IsOpen U := (strict_drawings_open G).inter (outerTriangle_open a b c)
  obtain ⟨q, hq, gen⟩ := (dense_noThree n).inter_open_nonempty U op ⟨p, draw, outer⟩
  exact ⟨q, hq.1, gen, hq.2⟩

/-- An injective affine change of coordinates preserves the strict drawing. -/
theorem strict_affine_transport {n : ℕ} {G : SimpleGraph (Fin n)} {p : Config n}
    (draw : Strict45 G p) (f : Pt45 →ᵃ[ℝ] Pt45) (hf : Function.Injective f) :
    Strict45 G (f ∘ p) := by
  obtain ⟨hi,hv,he⟩ := separated_of_strict draw
  apply strict_of_separated
  refine ⟨fun i j hne => hf.ne (hi i j hne), ?_, ?_⟩
  · intro i j k hij hki hkj hk
    change f (p k) ∈ segment ℝ (f (p i)) (f (p j)) at hk
    rw [← image_segment] at hk
    obtain ⟨x,hx,hxk⟩ := hk
    exact hv i j k hij hki hkj (hf hxk ▸ hx)
  · intro i j k l hij hkl hik hil hjk hjl ⟨x,hx,hy⟩
    change x ∈ segment ℝ (f (p i)) (f (p j)) at hx
    change x ∈ segment ℝ (f (p k)) (f (p l)) at hy
    rw [← image_segment] at hx hy
    obtain ⟨a,ha,heq⟩ := hx
    obtain ⟨b,hb,heq'⟩ := hy
    exact he i j k l hij hkl hik hil hjk hjl ⟨a,ha,hf (heq.trans heq'.symm) ▸ hb⟩

end StackedFamily
