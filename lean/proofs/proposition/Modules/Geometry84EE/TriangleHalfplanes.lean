import Geometry84EE.ExteriorSubdivision

namespace StackedFamily

open QuartetGeometry

/-- Determinant coordinates of a point satisfying the three strict side tests. -/
theorem triangleInterior_coordinates {a b c x : Pt45} (hx : x ∈ triangleInterior a b c) :
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
      x = u • a + v • b + w • c := by
  let s := orient a b c
  have ha : 0 < s * orient b c x := hx.2.1
  have hb : 0 < s * orient c a x := hx.2.2
  have hc : 0 < s * orient a b x := hx.1
  have hs : s ≠ 0 := (mul_ne_zero_iff.mp ha.ne').1
  let u := orient b c x / s
  let v := orient c a x / s
  let w := orient a b x / s
  have positive (d : ℝ) (hd : 0 < s*d) : 0 < d / s :=
    div_pos_iff.mpr ((mul_pos_iff.mp hd).elim (fun h => Or.inl ⟨h.2,h.1⟩)
      (fun h => Or.inr ⟨h.2,h.1⟩))
  refine ⟨u,v,w,positive _ ha,positive _ hb,positive _ hc,?_,?_⟩
  · dsimp [u,v,w]
    rw [← add_div, ← add_div]
    apply (div_eq_iff hs).mpr
    unfold s orient
    ring
  · ext i
    change x i = u*a i + v*b i + w*c i
    have coords := affine_coeff_coord a b c x i
    rw [show coeffB a c x = orient c a x from (orient_swap a c x).symm] at coords
    change orient b c x * a i + orient c a x * b i + orient a b x * c i +
      (-s) * x i = 0 at coords
    dsimp only [u,v,w]
    field_simp
    linear_combination -coords

/-- The strict interior of a triangle stays in every closed half-plane
containing its corners. -/
theorem triangleInterior_subset_halfplane {a b c x u v : Pt45} {sign : ℝ}
    (hx : x ∈ triangleInterior a b c)
    (ha : 0 ≤ sign * orient u v a) (hb : 0 ≤ sign * orient u v b)
    (hc : 0 ≤ sign * orient u v c) :
    0 ≤ sign * orient u v x := by
  obtain ⟨r,s,t,hr,hs,ht,hst,rfl⟩ := triangleInterior_coordinates hx
  have identity : orient u v (r • a + s • b + t • c) =
      r * orient u v a + s * orient u v b + t * orient u v c := by
    unfold orient
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    linear_combination (hst) * ((v 0 - u 0) * u 1 - (v 1 - u 1) * u 0)
  rw [identity]
  nlinarith [mul_nonneg hr.le ha, mul_nonneg hs.le hb, mul_nonneg ht.le hc]

/-- Any surviving region lying in both old outer support half-planes
stays empty after the exterior apex insertion. -/
theorem emptyRegion_survives_exterior_step {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    {p : Fin n → Pt45} {a b c : Fin n} {region : Set Pt45}
    (empty : EmptyRegion (G.comap Fin.castSucc) p region)
    (nondegenerate : orient (p a) (p b) (p c) ≠ 0)
    (sides : ∀ x ∈ region, 0 ≤ orient (p a) (p b) (p c) * orient (p a) (p b) x ∧
      0 ≤ orient (p a) (p b) (p c) * orient (p c) (p a) x)
    (neighbors : ∀ i : Fin n, G.Adj (Fin.last n) i.castSucc → i = a ∨ i = b ∨ i = c) :
    EmptyRegion G (Fin.lastCases (newApex (p a) (p b) (p c)) p) region := by
  let A := p a
  let B := p b
  let C := p c
  let S := orient A B C
  let v := newApex A B C
  have hp : 0 < S*S := mul_self_pos.mpr nondegenerate
  have outAB : S * orient A B v < 0 := by
    rw [(newApex_orientations A B C A).2.2.1]
    change S * (-(1/2) * S) < 0
    nlinarith
  have outCA : S * orient C A v < 0 := by
    rw [(newApex_orientations A B C A).2.2.2.1]
    change S * (-(1/2) * S) < 0
    nlinarith
  have avoid (u w q : Pt45) {i : Fin n} (out : S * orient u w v < 0)
      (on : orient u w (p i) = 0) (hx : q ∈ segment ℝ v (p i)) (hq : q ∈ region)
      (side : 0 ≤ S * orient u w q) : False := by
    have eq := external_segment_meets_only_endpoint S out on side side hx (left_mem_segment ℝ q q)
    exact empty.noVertex i (eq ▸ hq)
  apply emptyRegion_extend empty
  · exact fun hr => (not_lt_of_ge (sides v hr).1) outAB
  · intro i hi
    apply Set.disjoint_left.mpr
    intro x hx hr
    obtain ⟨sideAB,sideCA⟩ := sides x hr
    rcases neighbors i hi with rfl | rfl | rfl
    · exact avoid A B x outAB (by unfold orient; ring) hx hr sideAB
    · exact avoid A B x outAB (by unfold orient; ring) hx hr sideAB
    · exact avoid C A x outCA (by unfold orient; ring) hx hr sideCA

end StackedFamily
