import Geometry84EE.BoundedFaceTransfer
import Geometry84EE.OuterHistory
import Geometry84EE.GraphHistory

namespace StackedFamily

open QuartetGeometry GeneralPosition

/-- A presentation of an unordered face by three distinct vertex labels. -/
structure FaceCorners (n : ℕ) (f : Finset ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  labels : f = {a.val,b.val,c.val}

theorem faceCorners_nonempty {m : ℕ} (state : FaceState m) {f : Finset ℕ}
    (hf : f ∈ state.faces) : Nonempty (FaceCorners (m+4) f) := by
  classical
  obtain ⟨card,bound⟩ := state.valid f hf
  obtain ⟨a,b,c,hab,hac,hbc,eq⟩ := Finset.card_eq_three.mp card
  have bv (x : ℕ) (hx : x = a ∨ x = b ∨ x = c) : x < m+4 := by
    apply bound
    rwa [eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨⟨⟨a,bv a (Or.inl rfl)⟩, ⟨b,bv b (Or.inr (Or.inl rfl))⟩,
    ⟨c,bv c (Or.inr (Or.inr rfl))⟩,
    fun e => hab (congrArg Fin.val e), fun e => hac (congrArg Fin.val e),
    fun e => hbc (congrArg Fin.val e), eq⟩⟩

def FaceCorners.castSucc {n : ℕ} {f : Finset ℕ} (r : FaceCorners n f) :
    FaceCorners (n+1) f :=
  ⟨r.a.castSucc,r.b.castSucc,r.c.castSucc,Fin.castSucc_injective n |>.ne r.ab,
    Fin.castSucc_injective n |>.ne r.ac,Fin.castSucc_injective n |>.ne r.bc,r.labels⟩

private theorem FaceCorners.mem_labels {n : ℕ} {f : Finset ℕ} (r : FaceCorners n f)
    {x : Fin n} (h : x.val ∈ f) : x = r.a ∨ x = r.b ∨ x = r.c := by
  rw [r.labels, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
  exact h.imp Fin.ext (Or.imp Fin.ext Fin.ext)

theorem FaceCorners.same_permutation {n : ℕ} {f : Finset ℕ} (s t : FaceCorners n f) :
    (t.a = s.a ∧ t.b = s.b ∧ t.c = s.c) ∨
    (t.a = s.a ∧ t.b = s.c ∧ t.c = s.b) ∨
    (t.a = s.b ∧ t.b = s.a ∧ t.c = s.c) ∨
    (t.a = s.b ∧ t.b = s.c ∧ t.c = s.a) ∨
    (t.a = s.c ∧ t.b = s.a ∧ t.c = s.b) ∨
    (t.a = s.c ∧ t.b = s.b ∧ t.c = s.a) := by
  have ha := s.mem_labels (x := t.a) (by simp [t.labels])
  have hb := s.mem_labels (x := t.b) (by simp [t.labels])
  have hc := s.mem_labels (x := t.c) (by simp [t.labels])
  have ab := t.ab
  have ac := t.ac
  have bc := t.bc
  grind

def FaceCorners.region {n : ℕ} {f : Finset ℕ} (r : FaceCorners n f) (p : Config n) :
    Set Pt45 := triangleInterior (p r.a) (p r.b) (p r.c)

theorem FaceCorners.region_eq {n : ℕ} {f : Finset ℕ} (s t : FaceCorners n f) (p : Config n) :
    t.region p = s.region p := by
  rcases s.same_permutation t with h | h | h | h | h | h <;>
    obtain ⟨ha,hb,hc⟩ := h <;> simp only [FaceCorners.region, ha,hb,hc]
  · exact (triangleInterior_swap (p s.c) (p s.a) (p s.b)).trans
      ((triangleInterior_cycle (p s.b) (p s.c) (p s.a)).trans (triangleInterior_cycle _ _ _))
  · exact triangleInterior_swap _ _ _
  · exact triangleInterior_cycle _ _ _
  · exact (triangleInterior_cycle _ _ _).trans (triangleInterior_cycle _ _ _)
  · rw [triangleInterior_swap, triangleInterior_cycle]

theorem FaceCorners.triple_nondegenerate {n : ℕ} {f : Finset ℕ} (r : FaceCorners n f)
    (p : Config n) : (r.region p).Nonempty ↔ orient (p r.a) (p r.b) (p r.c) ≠ 0 := by
  constructor
  · rintro ⟨x, h⟩
    exact (mul_ne_zero_iff.mp h.1.ne').1
  · intro h
    exact ⟨_, triangleCenter_mem h⟩

theorem FaceCorners.outer_iff {n : ℕ} {f : Finset ℕ} (r : FaceCorners n f) (p : Config n) :
    OuterTriangle p r.a r.b r.c ↔ (r.region p).Nonempty ∧
      ∀ i : Fin n, i.val ∉ f → p i ∈ r.region p := by
  have ok (i : Fin n) (ha : i ≠ r.a) (hb : i ≠ r.b) (hc : i ≠ r.c) :
      i.val ∉ f := fun h => (r.mem_labels h).elim ha (fun h => h.elim hb hc)
  have outside (i : Fin n) (hi : i.val ∉ f) : i ≠ r.a ∧ i ≠ r.b ∧ i ≠ r.c := by
    constructor
    · rintro rfl
      exact hi (by simp [r.labels])
    constructor
    · rintro rfl
      exact hi (by simp [r.labels])
    · rintro rfl
      exact hi (by simp [r.labels])
  have hrot₁ := orient_rotate (p r.a) (p r.b) (p r.c)
  have hrot₂ := (orient_rotate (p r.b) (p r.c) (p r.a)).trans hrot₁
  constructor
  · intro h
    refine ⟨(r.triple_nondegenerate p).mpr h.1, fun i hi => ?_⟩
    obtain ⟨ha,hb,hc⟩ := outside i hi
    have hh := h.2 i ha hb hc
    change 0 < orient (p r.a) (p r.b) (p r.c) * orient (p r.a) (p r.b) (p i) ∧
      0 < orient (p r.b) (p r.c) (p r.a) * orient (p r.b) (p r.c) (p i) ∧
      0 < orient (p r.c) (p r.a) (p r.b) * orient (p r.c) (p r.a) (p i) at hh
    rwa [hrot₁,hrot₂] at hh
  · intro h
    refine ⟨(r.triple_nondegenerate p).mp h.1, fun i ha hb hc => ?_⟩
    change 0 < orient (p r.a) (p r.b) (p r.c) * orient (p r.a) (p r.b) (p i) ∧
      0 < orient (p r.b) (p r.c) (p r.a) * orient (p r.b) (p r.c) (p i) ∧
      0 < orient (p r.c) (p r.a) (p r.b) * orient (p r.c) (p r.a) (p i)
    rw [hrot₁,hrot₂]
    exact h.2 i (ok i ha hb hc)

theorem FaceCorners.outer_transport {n : ℕ} {f : Finset ℕ} (s t : FaceCorners n f) {p : Config n}
    (h : OuterTriangle p s.a s.b s.c) : OuterTriangle p t.a t.b t.c := by
  rw [t.outer_iff, s.region_eq t]
  exact (s.outer_iff p).mp h

def FaceCorners.cycle {n : ℕ} {f : Finset ℕ} (r : FaceCorners n f) : FaceCorners n f :=
  ⟨r.b,r.c,r.a,r.bc,r.ab.symm,r.ac.symm,by
    apply r.labels.trans
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto⟩

/-- The child along the side joining the first two corners. -/
def FaceCorners.childAB {n : ℕ} {f : Finset ℕ} (r : FaceCorners n f) :
    FaceCorners (n+1) (child n f r.c.val) := by
  refine ⟨r.a.castSucc,r.b.castSucc,Fin.last n,(Fin.castSucc_injective n).ne r.ab,
    ?_,?_,?_⟩
  · exact Fin.castSucc_ne_last _
  · exact Fin.castSucc_ne_last _
  · ext x
    have ha : r.a.val ≠ r.c.val := fun he => r.ac (Fin.ext he)
    have hb : r.b.val ≠ r.c.val := fun he => r.bc (Fin.ext he)
    simp only [child, r.labels, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      Fin.val_castSucc, Fin.val_last]
    grind

theorem FaceCorners.region_cast {n : ℕ} {f g : Finset ℕ} (r : FaceCorners n f)
    (h : f = g) (p : Config n) :
    (show FaceCorners n g from h ▸ r).region p = r.region p := by
  subst g
  rfl

end StackedFamily
