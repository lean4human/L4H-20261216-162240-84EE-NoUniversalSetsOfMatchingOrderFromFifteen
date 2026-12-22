import Target
import Mathlib

namespace GeneralPosition

abbrev Config (n : ℕ) := Fin n → Pt45
abbrev Parameter := Set.Icc (0 : ℝ) 1

def interpolate (a b : Pt45) (t : Parameter) : Pt45 :=
  (1 - (t : ℝ)) • a + (t : ℝ) • b

theorem interpolate_continuous {n : ℕ} (i j : Fin n) :
    Continuous (fun x : Config n × Parameter => interpolate (x.1 i) (x.1 j) x.2) := by
  unfold interpolate
  fun_prop

theorem bad_edge_vertex_closed {n : ℕ} (i j k : Fin n) :
    IsClosed {p : Config n | p k ∈ segment ℝ (p i) (p j)} := by
  let S : Set (Config n × Parameter) :=
    {x | interpolate (x.1 i) (x.1 j) x.2 = x.1 k}
  have hclosed : IsClosed S := isClosed_eq (interpolate_continuous i j) (by fun_prop)
  have heq : Prod.fst '' S = {p : Config n | p k ∈ segment ℝ (p i) (p j)} := by
    ext p
    constructor
    · rintro ⟨⟨q,t⟩, hq, rfl⟩
      change interpolate (q i) (q j) t = q k at hq
      rw [Set.mem_ofPred_eq, segment_eq_image]
      exact ⟨t.val, t.property, hq⟩
    · intro hp
      change p k ∈ segment ℝ (p i) (p j) at hp
      rw [segment_eq_image] at hp
      obtain ⟨t, ht, h⟩ := hp
      exact ⟨(p, ⟨t,ht⟩), h, rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace _ hclosed

theorem bad_disjoint_edges_closed {n : ℕ} (i j k l : Fin n) :
    IsClosed {p : Config n | (segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l)).Nonempty} := by
  let S : Set (Config n × (Parameter × Parameter)) :=
    {x | interpolate (x.1 i) (x.1 j) x.2.1 = interpolate (x.1 k) (x.1 l) x.2.2}
  have hc₁ : Continuous (fun x : Config n × (Parameter × Parameter) => interpolate (x.1 i) (x.1 j) x.2.1) := by
    unfold interpolate
    fun_prop
  have hc₂ : Continuous (fun x : Config n × (Parameter × Parameter) => interpolate (x.1 k) (x.1 l) x.2.2) := by
    unfold interpolate
    fun_prop
  have hclosed : IsClosed S := isClosed_eq hc₁ hc₂
  have heq : Prod.fst '' S =
      {p : Config n | (segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l)).Nonempty} := by
    ext p
    constructor
    · rintro ⟨⟨q,u,v⟩, hq, rfl⟩
      change interpolate (q i) (q j) u = interpolate (q k) (q l) v at hq
      refine ⟨interpolate (q i) (q j) u, ?_, ?_⟩
      · rw [segment_eq_image]
        exact ⟨u.val,u.property,rfl⟩
      · rw [hq,segment_eq_image]
        exact ⟨v.val,v.property,rfl⟩
    · intro hp
      obtain ⟨z,hz,hw⟩ := hp
      rw [segment_eq_image] at hz hw
      obtain ⟨u,hu,he⟩ := hz
      obtain ⟨v,hv,hf⟩ := hw
      exact ⟨(p,⟨u,hu⟩,⟨v,hv⟩), he.trans hf.symm,rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace _ hclosed

theorem common_endpoint_only {a b c z : Pt45}
    (hb : b ∉ segment ℝ a c) (hc : c ∉ segment ℝ a b)
    (hz : z ∈ segment ℝ a b) (hw : z ∈ segment ℝ a c) : z = a := by
  rw [segment_eq_image'] at hz hw
  obtain ⟨t, ht, et⟩ := hz
  obtain ⟨u, hu, eu⟩ := hw
  by_cases hza : z = a
  · exact hza
  have ht0 : 0 < t := by
    have hn : t ≠ 0 := fun h => hza (by simpa [h] using et.symm)
    exact lt_of_le_of_ne ht.1 hn.symm
  have hu0 : 0 < u := by
    have hn : u ≠ 0 := fun h => hza (by simpa [h] using eu.symm)
    exact lt_of_le_of_ne hu.1 hn.symm
  have eq : t • (b-a) = u • (c-a) := add_left_cancel (et.trans eu.symm)
  have belongs {b c : Pt45} {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (hle : u ≤ t)
      (h : t • (b-a) = u • (c-a)) : b ∈ segment ℝ a c := by
    rw [segment_eq_image']
    refine ⟨u/t, ⟨div_nonneg hu.le ht.le, (div_le_one ht).2 hle⟩, ?_⟩
    have hh := congrArg (fun x : Pt45 => t⁻¹ • x) h
    simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hh
    change a + (u / t) • (c - a) = b
    rw [div_eq_mul_inv, mul_comm u, ← hh]
    abel
  rcases le_total u t with h | h
  · exact (hb (belongs ht0 hu0 h eq)).elim
  · exact (hc (belongs hu0 ht0 h eq.symm)).elim

def separated {n : ℕ} (G : SimpleGraph (Fin n)) (p : Config n) : Prop :=
  (∀ i j, i ≠ j → p i ≠ p j) ∧
  (∀ i j k, G.Adj i j → k ≠ i → k ≠ j → p k ∉ segment ℝ (p i) (p j)) ∧
  ∀ i j k l, G.Adj i j → G.Adj k l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    ¬(segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l)).Nonempty

theorem strict_of_separated {n : ℕ} {G : SimpleGraph (Fin n)} {p : Config n}
    (h : separated G p) : Strict45 G p := by
  refine ⟨⟨fun i j hij => by by_contra hne; exact h.1 i j hne hij, ?_⟩, ?_⟩
  · intro i j k l hij hkl hne z hz
    have shared (a b c : Fin n) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c)
        (h1 : z ∈ segment ℝ (p a) (p b)) (h2 : z ∈ segment ℝ (p a) (p c)) :
        z = p a :=
      common_endpoint_only (h.2.1 a c b hac hab.ne.symm hbc) (h.2.1 a b c hab hac.ne.symm hbc.symm) h1 h2
    by_cases hik : i = k
    · subst k
      have hjl : j ≠ l := by intro e; exact hne (by rw [e])
      exact ⟨i, ⟨by simp, by simp⟩, (shared i j l hij hkl hjl hz.1 hz.2).symm⟩
    by_cases hil : i = l
    · subst l
      have hjk : j ≠ k := by intro e; subst k; exact hne Sym2.eq_swap
      have h2 := hz.2
      rw [segment_symm] at h2
      exact ⟨i, ⟨by simp, by simp⟩, (shared i j k hij hkl.symm hjk hz.1 h2).symm⟩
    by_cases hjk : j = k
    · subst k
      have h1 := hz.1
      rw [segment_symm] at h1
      exact ⟨j, ⟨by simp, by simp⟩, (shared j i l hij.symm hkl hil h1 hz.2).symm⟩
    by_cases hjl : j = l
    · subst l
      have h1 := hz.1
      have h2 := hz.2
      rw [segment_symm] at h1 h2
      exact ⟨j, ⟨by simp, by simp⟩, (shared j i k hij.symm hkl.symm hik h1 h2).symm⟩
    exact (h.2.2 i j k l hij hkl hik hil hjk hjl ⟨z,hz⟩).elim
  · intro i j hij w hw
    by_contra! hn
    exact h.2.1 i j w hij hn.1 hn.2 hw

theorem separated_of_strict {n : ℕ} {G : SimpleGraph (Fin n)} {p : Config n}
    (h : Strict45 G p) : separated G p := by
  refine ⟨fun _ _ hne he => hne (h.1.1 he), ?_, ?_⟩
  · intro i j k hij hki hkj hm
    exact (h.2 i j hij k hm).elim hki hkj
  · intro i j k l hij hkl hik hil hjk hjl ⟨z,hz⟩
    have hdiff : s(i,j) ≠ s(k,l) := by
      intro he
      have hi : i ∈ s(k,l) := he ▸ (Sym2.mem_iff.mpr (Or.inl rfl))
      exact (Sym2.mem_iff.mp hi).elim hik hil
    obtain ⟨v,hv,_⟩ := h.1.2 i j k l hij hkl hdiff hz
    have e1 : v = i ∨ v = j := by simpa using hv.1
    have e2 : v = k ∨ v = l := by simpa using hv.2
    rcases e1 with rfl | rfl
    · exact e2.elim hik hil
    · exact e2.elim hjk hjl

theorem strict_drawings_open {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsOpen {p : Config n | Strict45 G p} := by
  have eq : {p : Config n | Strict45 G p} =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {p | p i ≠ p j}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ k : Fin n, ⋂ (_ : G.Adj i j), ⋂ (_ : k ≠ i), ⋂ (_ : k ≠ j),
        {p | p k ∈ segment ℝ (p i) (p j)}ᶜ) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ k : Fin n, ⋂ l : Fin n, ⋂ (_ : G.Adj i j), ⋂ (_ : G.Adj k l),
        ⋂ (_ : i ≠ k), ⋂ (_ : i ≠ l), ⋂ (_ : j ≠ k), ⋂ (_ : j ≠ l),
        {p | (segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l)).Nonempty}ᶜ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun h => ⟨⟨(separated_of_strict h).1, (separated_of_strict h).2.1⟩, (separated_of_strict h).2.2⟩,
      fun h => strict_of_separated ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [eq]
  refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _
    have hc : IsClosed {p : Config n | p i = p j} := isClosed_eq (by fun_prop) (by fun_prop)
    exact hc.isOpen_compl
  · repeat' (apply isOpen_iInter_of_finite; intro)
    exact (bad_edge_vertex_closed _ _ _).isOpen_compl
  · repeat' (apply isOpen_iInter_of_finite; intro)
    exact (bad_disjoint_edges_closed _ _ _ _).isOpen_compl

end GeneralPosition




namespace GeneralPosition

theorem finite_strict_open {n : ℕ} (graphs : Finset (SimpleGraph (Fin n))) :
    IsOpen {p : Fin n → Pt45 | ∀ G ∈ graphs, Strict45 G p} := by
  have heq : {p : Fin n → Pt45 | ∀ G ∈ graphs, Strict45 G p} =
      ⋂ G ∈ graphs, {p : Fin n → Pt45 | Strict45 G p} := by
    ext p
    simp
  rw [heq]
  apply isOpen_biInter_finset
  intro G hG
  exact strict_drawings_open G

theorem finite_strict_intersection {n : ℕ} (graphs : Finset (SimpleGraph (Fin n)))
    {p : Fin n → Pt45} (hp : ∀ G ∈ graphs, Strict45 G p) :
    p ∈ {q : Fin n → Pt45 | ∀ G ∈ graphs, Strict45 G q} := hp

end GeneralPosition


namespace GeneralPosition

def determinant (a b c : Pt45) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

def noThree {n : ℕ} (p : Config n) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → determinant (p i) (p j) (p k) ≠ 0

def parabola {n : ℕ} (i : Fin n) : Pt45 :=
  WithLp.toLp 2 ![(i.val : ℝ), (i.val : ℝ)^2]

theorem parabola_noThree {n : ℕ} : noThree (@parabola n) := by
  intro i j k hij hik hjk
  change ((j.val : ℝ) - i.val)*((k.val : ℝ)^2 - (i.val : ℝ)^2) -
    ((j.val : ℝ)^2 - (i.val : ℝ)^2)*((k.val : ℝ) - i.val) ≠ 0
  rw [show ∀ a b c : ℝ, (b-a)*(c^2-a^2)-(b^2-a^2)*(c-a) = (b-a)*(c-a)*(c-b) by
    intros; ring]
  exact mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (fun h => hij.symm (Fin.ext (Nat.cast_injective h))))
    (sub_ne_zero.mpr (fun h => hik.symm (Fin.ext (Nat.cast_injective h)))))
    (sub_ne_zero.mpr (fun h => hjk.symm (Fin.ext (Nat.cast_injective h))))

noncomputable def determinantPolynomial {n : ℕ} (p : Config n) (i j k : Fin n) :
    Polynomial ℝ :=
  let dx := parabola j 0 - parabola i 0
  let dy := parabola j 1 - parabola i 1
  let ex := parabola k 0 - parabola i 0
  let ey := parabola k 1 - parabola i 1
  Polynomial.C (determinant (p i) (p j) (p k)) +
    Polynomial.C ((p j 0 - p i 0)*ey + dx*(p k 1 - p i 1) -
      (p j 1 - p i 1)*ex - dy*(p k 0 - p i 0)) * Polynomial.X +
    Polynomial.C (determinant (parabola i) (parabola j) (parabola k)) * Polynomial.X^2

theorem eval_determinantPolynomial {n : ℕ} (p : Config n) (i j k : Fin n) (t : ℝ) :
    (determinantPolynomial p i j k).eval t =
      determinant (p i + t • parabola i) (p j + t • parabola j) (p k + t • parabola k) := by
  simp [determinantPolynomial, determinant, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem coeff_determinantPolynomial {n : ℕ} (p : Config n) (i j k : Fin n) :
    (determinantPolynomial p i j k).coeff 2 = determinant (parabola i) (parabola j) (parabola k) := by
  simp only [determinantPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  norm_num [Polynomial.coeff_X]

theorem dense_noThree (n : ℕ) : Dense {p : Config n | noThree p} := by
  classical
  refine dense_iff_inter_open.mpr fun U ho ⟨p,hp⟩ => ?_
  let path (t : ℝ) : Config n := fun i => p i + t • parabola i
  have hcont : Continuous path := by unfold path; fun_prop
  have horig : path 0 ∈ U := by simpa [path] using hp
  let bad : Finset ℝ := (Finset.univ : Finset (Fin n × Fin n × Fin n)).biUnion
    fun x => (determinantPolynomial p x.1 x.2.1 x.2.2).roots.toFinset
  have hoop := ho.preimage hcont
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hoop 0 horig
  have hs : Set.Ioo (-ε) ε ⊆ Metric.ball (0 : ℝ) ε := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hy
  obtain ⟨t,ht,havoid⟩ := (Set.Ioo_infinite (show -ε < ε by linarith)).exists_notMem_finset bad
  have ht' : path t ∈ U := hball (hs ht)
  refine ⟨path t, ht', ?_⟩
  intro i j k hij hik hjk hz
  have hpol : determinantPolynomial p i j k ≠ 0 := by
    intro hzero
    have hc := coeff_determinantPolynomial p i j k
    rw [hzero, Polynomial.coeff_zero] at hc
    exact parabola_noThree i j k hij hik hjk hc.symm
  apply havoid
  apply Finset.mem_biUnion.mpr
  refine ⟨(i,j,k), Finset.mem_univ _, Multiset.mem_toFinset.mpr ?_⟩
  apply (Polynomial.mem_roots hpol).mpr
  rw [Polynomial.IsRoot, eval_determinantPolynomial]
  exact hz

end GeneralPosition

namespace GeneralPosition

/-- Retain every successful graph and placement on the original indexed set. -/
theorem perturb_all {n m : ℕ} (p : Fin m → Pt45) (inj : Function.Injective p)
    (U : Set (Config m)) (openU : IsOpen U) (memU : p ∈ U) :
    ∃ q ∈ U, noThree q ∧ Function.Injective q ∧
      ∀ (G : SimpleGraph (Fin n)) (label : Fin n → Fin m),
        Strict45 G (p ∘ label) → Strict45 G (q ∘ label) := by
  let good : Set (Config m) := U ∩
    ((⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i ≠ j), {r | r i = r j}ᶜ) ∩
    (⋂ G : SimpleGraph (Fin n), ⋂ label : (Fin n → Fin m),
      ⋂ (_ : Strict45 G (p ∘ label)), {r | Strict45 G (r ∘ label)}))
  have hgood : IsOpen good := by
    refine openU.inter (IsOpen.inter ?_ ?_)
    · repeat' (apply isOpen_iInter_of_finite; intro)
      exact (isClosed_eq (by fun_prop) (by fun_prop)).isOpen_compl
    · repeat' (apply isOpen_iInter_of_finite; intro)
      rename_i G label _
      exact (strict_drawings_open G).preimage
        (by apply continuous_pi; intro i; exact continuous_apply (label i))
  have hp : p ∈ good := by
    simp only [good, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact ⟨memU, fun _ _ hne he => hne (inj he), fun _ _ hs => hs⟩
  obtain ⟨q, hq, hg⟩ := (dense_noThree m).inter_open_nonempty _ hgood ⟨p,hp⟩
  simp only [good, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq] at hq
  exact ⟨q, hq.1, hg, fun _ _ he => by by_contra hn; exact hq.2.1 _ _ hn he, hq.2.2⟩

theorem universal45_general_position {n : ℕ} {P : Finset Pt45}
    (hu : universal45 n P) :
    ∃ Q : Finset Pt45, Q.card = P.card ∧ universal45 n Q ∧
      ∃ q : Fin P.card → Pt45, Function.Injective q ∧ noThree q ∧ Q = Finset.univ.image q := by
  classical
  let label : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (by simp)).symm
  let p : Fin P.card → Pt45 := fun i => (label i).val
  have hp : Function.Injective p := fun _ _ he => label.injective (Subtype.ext he)
  obtain ⟨q, _, hg, hi, keep⟩ := perturb_all (n := n) p hp Set.univ isOpen_univ (Set.mem_univ _)
  refine ⟨Finset.univ.image q, by simp [Finset.card_image_of_injective _ hi], ?_, q, hi, hg, rfl⟩
  intro G hG
  obtain ⟨f,hf,hmem⟩ := hu G hG
  let idx (i : Fin n) : Fin P.card := label.symm ⟨f i,hmem i⟩
  have heq : p ∘ idx = f := by funext i; simp [p, idx]
  exact ⟨q ∘ idx, keep G idx (heq.symm ▸ hf),
    fun i => Finset.mem_image.mpr ⟨idx i, Finset.mem_univ _, rfl⟩⟩

end GeneralPosition
