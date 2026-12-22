import Geometry84EE.QuartetIdentity
import Geometry84EE.SixPairs

namespace SupportBridge
open QuartetGeometry
open scoped Classical
noncomputable local instance (priority := 2000) classicalEq (V : Type*) : DecidableEq V := Classical.decEq V

def quartetCrossing {V : Type*} (p : V → Pt45) (s : Finset V) : Prop := by
  classical
  exact ∃ a b c d, s = {a,b,c,d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
    b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ((segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d)).Nonempty ∨
      (segment ℝ (p a) (p c) ∩ segment ℝ (p b) (p d)).Nonempty ∨
      (segment ℝ (p a) (p d) ∩ segment ℝ (p b) (p c)).Nonempty)

private def matchingCrosses {V : Type*} (p : V → Pt45) (a b c d : V) : Prop :=
  (segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d)).Nonempty ∨
  (segment ℝ (p a) (p c) ∩ segment ℝ (p b) (p d)).Nonempty ∨
  (segment ℝ (p a) (p d) ∩ segment ℝ (p b) (p c)).Nonempty

private theorem matchingCrosses_same_first {V : Type*} (p : V → Pt45)
    {a b c d y z w : V}
    (hy : y = b ∨ y = c ∨ y = d)
    (hz : z = b ∨ z = c ∨ z = d)
    (hw : w = b ∨ w = c ∨ w = d)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (cross : matchingCrosses p a y z w) : matchingCrosses p a b c d := by
  rcases hy with hy | hy | hy <;> subst y
  all_goals
    rcases hz with hz | hz | hz <;> subst z
  all_goals try exact False.elim (hyz rfl)
  all_goals
    rcases hw with hw | hw | hw <;> subst w
  all_goals first
    | exact False.elim (hyw rfl)
    | exact False.elim (hzw rfl)
    | simpa only [matchingCrosses, segment_symm, Set.inter_comm, or_left_comm, or_assoc,
        or_comm] using cross

private theorem quartetCrossing_iff {V : Type*} (p : V → Pt45)
    {a b c d : V} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    quartetCrossing p {a,b,c,d} ↔ matchingCrosses p a b c d := by
  classical
  constructor
  · rintro ⟨x,y,z,w,eq,hxy,hxz,hxw,hyz,hyw,hzw,h⟩
    have mem (i : V) (hi : i ∈ ({x,y,z,w} : Finset V)) :
        i = a ∨ i = b ∨ i = c ∨ i = d := by
      have hm := (Iff.of_eq (congrArg (fun t : Finset V => i ∈ t) eq)).mpr hi
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have ey := mem y (by simp)
    have ez := mem z (by simp)
    have ew := mem w (by simp)
    have cross : matchingCrosses p x y z w := h
    rcases mem x (by simp) with ex | ex | ex | ex <;> subst x
    · exact matchingCrosses_same_first p (ey.resolve_left hxy.symm)
        (ez.resolve_left hxz.symm) (ew.resolve_left hxw.symm) hyz hyw hzw cross
    · have drop {j : V} (hne : b ≠ j) (hm : j = a ∨ j = b ∨ j = c ∨ j = d) :
          j = a ∨ j = c ∨ j = d :=
        hm.imp id (fun rest => rest.resolve_left hne.symm)
      have hc := matchingCrosses_same_first p (drop hxy ey) (drop hxz ez) (drop hxw ew)
        hyz hyw hzw cross
      simpa only [matchingCrosses, segment_symm, Set.inter_comm, or_left_comm, or_assoc,
        or_comm] using hc
    · have drop {j : V} (hne : c ≠ j) (hm : j = a ∨ j = b ∨ j = c ∨ j = d) :
          j = a ∨ j = b ∨ j = d :=
        hm.imp id (fun rest => rest.imp id (fun tail => tail.resolve_left hne.symm))
      have hc := matchingCrosses_same_first p (drop hxy ey) (drop hxz ez) (drop hxw ew)
        hyz hyw hzw cross
      simpa only [matchingCrosses, segment_symm, Set.inter_comm, or_left_comm, or_assoc,
        or_comm] using hc
    · have drop {j : V} (hne : d ≠ j) (hm : j = a ∨ j = b ∨ j = c ∨ j = d) :
          j = a ∨ j = b ∨ j = c :=
        hm.imp id (fun rest => rest.imp id (fun tail => tail.resolve_right hne.symm))
      have hc := matchingCrosses_same_first p (drop hxy ey) (drop hxz ez) (drop hxw ew)
        hyz hyw hzw cross
      simpa only [matchingCrosses, segment_symm, Set.inter_comm, or_left_comm, or_assoc,
        or_comm] using hc
  · intro h
    exact ⟨a,b,c,d,rfl,ab,ac,ad,bc,bd,cd,h⟩

theorem quartet_crossing_indicator {V : Type*} [LinearOrder V]
    (p : V → Pt45) {a b c d : V}
    (ab : a < b) (bc : b < c) (cd : c < d)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      orient (p i) (p j) (p k) ≠ 0) :
    let s : Finset V := {a,b,c,d}
    (if quartetCrossing p s then 1 else 0) +
      (if separates (p a) (p b) (p c) (p d) then 1 else 0) +
      (if separates (p a) (p c) (p b) (p d) then 1 else 0) +
      (if separates (p a) (p d) (p b) (p c) then 1 else 0) +
      (if separates (p b) (p c) (p a) (p d) then 1 else 0) +
      (if separates (p b) (p d) (p a) (p c) then 1 else 0) +
      (if separates (p c) (p d) (p a) (p b) then 1 else 0) = 3 := by
  classical
  dsimp only
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ac.trans cd
  have all : ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k →
      orient (p i) (p j) (p k) ≠ 0 := general
  have hcounts := separates_count_add_crossing (p a) (p b) (p c) (p d)
    (all a b c ab.ne ac.ne bc.ne) (all a b d ab.ne ad.ne bd.ne)
    (all a c d ac.ne ad.ne cd.ne) (all b c d bc.ne bd.ne cd.ne)
  simp only [quartetCrossing_iff p ab.ne ac.ne ad.ne bc.ne bd.ne cd.ne, matchingCrosses]
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcounts

private theorem incidence_of_quartet_eq {V : Type*} [LinearOrder V]
    (p : V → Pt45) (s : Finset V) (u v x y : V)
    (uv : u ≠ v) (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
    (hs : s = {u,v,x,y}) :
    SeparatingIncidence p (u,v) s ↔ separates (p u) (p v) (p x) (p y) := by
  subst s
  exact incidence_iff p uv ux uy vx vy xy

private theorem incidences_add_crossing_of_ordered {V : Type*} [Fintype V] [LinearOrder V]
    (p : V → Pt45) {a b c d : V} (ab : a < b) (bc : b < c) (cd : c < d)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0) :
    let s : Finset V := {a,b,c,d}
    ((increasingPairs V).filter fun e => SeparatingIncidence p e s).card +
      (if quartetCrossing p s then 1 else 0) = 3 := by
  classical
  dsimp only
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ac.trans cd
  rw [pair_filter_explicit p ab bc cd, Finset.card_filter]
  let weight : V × V → ℕ := fun e => if SeparatingIncidence p e {a,b,c,d} then 1 else 0
  have hsum := sum_six_pairs ab bc cd weight
  have hexpand : (∑ e ∈ ({(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)} : Finset (V × V)),
      weight e) = weight (a,b) + weight (a,c) + weight (a,d) + weight (b,c) +
        weight (b,d) + weight (c,d) := by
    refine (Finset.sum_congr ?_ fun _ _ => rfl).trans hsum
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
  change (_ + (if quartetCrossing p {a,b,c,d} then 1 else 0)) = 3
  rw [hexpand]
  let s : Finset V := {a,b,c,d}
  have h₁ := incidence_of_quartet_eq p s a b c d ab.ne ac.ne ad.ne bc.ne bd.ne cd.ne rfl
  have h₂ := incidence_of_quartet_eq p s a c b d ac.ne ab.ne ad.ne bc.ne' cd.ne bd.ne (by
    apply Finset.ext
    intro z
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h)
      exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))]
    · rintro (h | h | h | h)
      exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))])
  have h₃ := incidence_of_quartet_eq p s a d b c ad.ne ab.ne ac.ne bd.ne' cd.ne' bc.ne (by
    apply Finset.ext
    intro z
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h)
      exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inl h)]
    · rintro (h | h | h | h)
      exacts [Or.inl h, Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))])
  have h₄ := incidence_of_quartet_eq p s b c a d bc.ne ab.ne' bd.ne ac.ne' cd.ne ad.ne (by
    apply Finset.ext
    intro z
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h)
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))]
    · rintro (h | h | h | h)
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inl h, Or.inr (Or.inr (Or.inr h))])
  have h₅ := incidence_of_quartet_eq p s b d a c bd.ne ab.ne' bc.ne ad.ne' cd.ne' ac.ne (by
    apply Finset.ext
    intro z
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h)
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inl h, Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inl h)]
    · rintro (h | h | h | h)
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h)), Or.inl h, Or.inr (Or.inr (Or.inl h))])
  have h₆ := incidence_of_quartet_eq p s c d a b cd.ne ac.ne' bc.ne' ad.ne' bd.ne' ab.ne (by
    apply Finset.ext
    intro z
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h)
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)), Or.inl h, Or.inr (Or.inl h)]
    · rintro (h | h | h | h)
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)), Or.inl h, Or.inr (Or.inl h)])
  change (weight (a,b) + weight (a,c) + weight (a,d) + weight (b,c) +
    weight (b,d) + weight (c,d)) + (if quartetCrossing p s then 1 else 0) = 3
  have sameWeight (e : V × V) : weight e = (if SeparatingIncidence p e s then 1 else 0) := rfl
  rw [sameWeight (a,b), sameWeight (a,c), sameWeight (a,d),
    sameWeight (b,c), sameWeight (b,d), sameWeight (c,d)]
  simp only [h₁, h₂, h₃, h₄, h₅, h₆]
  simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    quartet_crossing_indicator p ab bc cd general

/-- Each four-set contributes three in total to the two counts. -/
theorem incidences_add_crossing {V : Type*} [Fintype V] [LinearOrder V]
    (p : V → Pt45) (s : Finset V) (hs : s.card = 4)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0) :
    ((increasingPairs V).filter fun e => SeparatingIncidence p e s).card +
      (if quartetCrossing p s then 1 else 0) = 3 := by
  let f := s.orderEmbOfFin hs
  have hset : s = {f 0, f 1, f 2, f 3} := by
    ext x
    have hr : x ∈ Set.range f ↔ x ∈ s := by rw [Finset.range_orderEmbOfFin]; rfl
    rw [← hr]
    simp only [Set.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> tauto
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hab : f 0 < f 1 := f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hbc : f 1 < f 2 := f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hcd : f 2 < f 3 := f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  simpa only [hset] using incidences_add_crossing_of_ordered p hab hbc hcd general

/-- Sum the per-quartet identity over the four-subsets. -/
theorem sum_incidences_add_crossing {V : Type*} [Fintype V] [LinearOrder V]
    (p : V → Pt45)
    (general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0) :
    let quartets := (Finset.univ : Finset V).powersetCard 4
    (∑ s ∈ quartets, ((increasingPairs V).filter fun e => SeparatingIncidence p e s).card) +
      (quartets.filter (quartetCrossing p)).card = quartets.card * 3 := by
  dsimp only
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_const_nat (fun s hs =>
    incidences_add_crossing p s (Finset.mem_powersetCard.mp hs).2 general)]

end SupportBridge
