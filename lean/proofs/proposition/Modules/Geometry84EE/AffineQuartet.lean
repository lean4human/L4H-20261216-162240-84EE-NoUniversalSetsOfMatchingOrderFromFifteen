import Target
import Mathlib

namespace QuartetGeometry

def orient (a b c : Pt45) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem orient_swap (a b c : Pt45) : orient b a c = -orient a b c := by
  unfold orient
  ring

theorem orient_rotate (a b c : Pt45) : orient b c a = orient a b c := by
  unfold orient
  ring

theorem orient_interpolate (a b c d : Pt45) (t : ℝ) :
    orient a b ((1-t) • c + t • d) =
      (1-t) * orient a b c + t * orient a b d := by
  unfold orient
  change (b 0 - a 0) * ((1-t)*c 1+t*d 1-a 1) -
      (b 1-a 1)*((1-t)*c 0+t*d 0-a 0) = _
  ring

theorem orient_segment_zero {a b z : Pt45} (hz : z ∈ segment ℝ a b) :
    orient a b z = 0 := by
  rw [segment_eq_image] at hz
  obtain ⟨t, _, rfl⟩ := hz
  rw [orient_interpolate]
  unfold orient
  ring

theorem intersection_implies_separating {a b c d : Pt45}
    (hac : orient a b c ≠ 0) (had : orient a b d ≠ 0)
    (h : (segment ℝ a b ∩ segment ℝ c d).Nonempty) :
    orient a b c * orient a b d < 0 := by
  obtain ⟨z, hz, hw⟩ := h
  have hz0 := orient_segment_zero hz
  rw [segment_eq_image] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  rw [orient_interpolate] at hz0
  rcases lt_or_gt_of_ne hac with hc | hc <;>
    rcases lt_or_gt_of_ne had with hd | hd
  · exfalso
    have hneg₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hc.le
    have hneg₂ := mul_nonpos_of_nonneg_of_nonpos ht.1 hd.le
    rcases eq_or_lt_of_le ht.1 with hzero | hpos
    · rw [← hzero] at hz0
      simpa using hac (by linear_combination hz0)
    · have hneg := mul_neg_of_pos_of_neg hpos hd
      linarith
  · exact mul_neg_of_neg_of_pos hc hd
  · exact mul_neg_of_pos_of_neg hc hd
  · exfalso
    have hpos₁ := mul_nonneg (sub_nonneg.mpr ht.2) hc.le
    rcases eq_or_lt_of_le ht.1 with hzero | hpos
    · rw [← hzero] at hz0
      exact hac (by linear_combination hz0)
    · have hpos' := mul_pos hpos hd
      linarith

def coeffA (b c d : Pt45) : ℝ := orient b c d
def coeffB (a c d : Pt45) : ℝ := -orient a c d
def coeffC (a b d : Pt45) : ℝ := orient a b d
def coeffD (a b c : Pt45) : ℝ := -orient a b c

theorem affine_coeff_sum (a b c d : Pt45) :
    coeffA b c d + coeffB a c d + coeffC a b d + coeffD a b c = 0 := by
  unfold coeffA coeffB coeffC coeffD orient
  ring

theorem affine_coeff_coord (a b c d : Pt45) (i : Fin 2) :
    coeffA b c d * a i + coeffB a c d * b i +
      coeffC a b d * c i + coeffD a b c * d i = 0 := by
  fin_cases i
  · change coeffA b c d * a 0 + coeffB a c d * b 0 +
      coeffC a b d * c 0 + coeffD a b c * d 0 = 0
    unfold coeffA coeffB coeffC coeffD orient
    ring
  · change coeffA b c d * a 1 + coeffB a c d * b 1 +
      coeffC a b d * c 1 + coeffD a b c * d 1 = 0
    unfold coeffA coeffB coeffC coeffD orient
    ring

private theorem ratio_bounds {u v : ℝ} (h : 0 < u*v) :
    u+v ≠ 0 ∧ v / (u+v) ∈ Set.Icc (0 : ℝ) 1 := by
  rcases mul_pos_iff.mp h with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · have hs : 0 < u+v := by linarith
    exact ⟨hs.ne', div_nonneg hv.le hs.le, (div_le_one hs).mpr (by linarith)⟩
  · have hs : u+v < 0 := by linarith
    exact ⟨hs.ne, (div_nonneg_iff.mpr (Or.inr ⟨hv.le,hs.le⟩)),
      (div_le_iff_of_neg hs).mpr (by linarith)⟩

theorem separating_implies_intersection {a b c d : Pt45}
    (h₁ : orient a b c * orient a b d < 0)
    (h₂ : orient c d a * orient c d b < 0) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
  let A := coeffA b c d
  let B := coeffB a c d
  let C := coeffC a b d
  let D := coeffD a b c
  have hAB : 0 < A*B := by
    dsimp [A,B,coeffA,coeffB]
    rw [orient_rotate a c d, orient_rotate b c d] at h₂
    nlinarith
  have hCD : 0 < C*D := by
    dsimp [C,D,coeffC,coeffD]
    nlinarith
  obtain ⟨hABn,ht⟩ := ratio_bounds hAB
  obtain ⟨_,hu⟩ := ratio_bounds hCD
  let t := B/(A+B)
  let u := D/(C+D)
  refine ⟨(1-t) • a + t • b, ?_, ?_⟩
  · rw [segment_eq_image]
    exact ⟨t,ht,rfl⟩
  · rw [segment_eq_image]
    refine ⟨u,hu,?_⟩
    apply PiLp.ext
    intro i
    change (1-u)*c i + u*d i = (1-t)*a i + t*b i
    have hs : A+B+C+D=0 := affine_coeff_sum a b c d
    have hsum : C+D = -(A+B) := by linarith
    have hc : A*a i+B*b i+C*c i+D*d i=0 := affine_coeff_coord a b c d i
    dsimp [t,u]
    rw [hsum]
    field_simp [hABn]
    linear_combination -hc + hs * c i

theorem intersection_iff_separating {a b c d : Pt45}
    (h₁ : orient a b c ≠ 0) (h₂ : orient a b d ≠ 0)
    (h₃ : orient c d a ≠ 0) (h₄ : orient c d b ≠ 0) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty ↔
      orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0 := by
  constructor
  · intro h
    exact ⟨intersection_implies_separating h₁ h₂ h,
      intersection_implies_separating h₃ h₄ (by simpa [Set.inter_comm] using h)⟩
  · rintro ⟨h,h'⟩
    exact separating_implies_intersection h h'


theorem orient_swap_last (a b c : Pt45) : orient a c b = -orient a b c := by
  unfold orient
  ring

/-- A separating pair has the other two points on opposite sides of its line. -/
def separates (a b c d : Pt45) : Prop :=
  orient a b c * orient a b d < 0

private theorem sign_count (x y z w : ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hs : w-z+y-x=0) :
    (if x*y<0 then 1 else 0 : ℕ) +
    (if -x*z<0 then 1 else 0) +
    (if y*z<0 then 1 else 0) +
    (if x*w<0 then 1 else 0) +
    (if -y*w<0 then 1 else 0) +
    (if z*w<0 then 1 else 0) +
    (if (x*y<0 ∧ z*w<0) ∨ (-x*z<0 ∧ -y*w<0) ∨
        (y*z<0 ∧ x*w<0) then 1 else 0) = 3 := by
  rcases lt_or_gt_of_ne hx with hx | hx <;>
    rcases lt_or_gt_of_ne hy with hy | hy <;>
    rcases lt_or_gt_of_ne hz with hz | hz <;>
    rcases lt_or_gt_of_ne hw with hw | hw <;>
    simp [mul_neg_iff, mul_pos_iff, hx,hy,hz,hw,
      not_lt_of_ge hx.le, not_lt_of_ge hy.le,not_lt_of_ge hz.le,not_lt_of_ge hw.le] <;>
    linarith




open scoped Classical

/-- Each general-position quartet has either two separating pairs and a
crossing, or three separating pairs and no crossing. -/
theorem separates_count_add_crossing (a b c d : Pt45)
    (habc : orient a b c ≠ 0) (habd : orient a b d ≠ 0)
    (hacd : orient a c d ≠ 0) (hbcd : orient b c d ≠ 0) :
    (if separates a b c d then 1 else 0 : ℕ) +
    (if separates a c b d then 1 else 0) +
    (if separates a d b c then 1 else 0) +
    (if separates b c a d then 1 else 0) +
    (if separates b d a c then 1 else 0) +
    (if separates c d a b then 1 else 0) +
    (if (segment ℝ a b ∩ segment ℝ c d).Nonempty ∨
        (segment ℝ a c ∩ segment ℝ b d).Nonempty ∨
        (segment ℝ a d ∩ segment ℝ b c).Nonempty then 1 else 0) = 3 := by
  have h₁ := orient_swap_last a b c
  have h₂ := orient_swap_last a b d
  have h₃ := orient_swap_last a c d
  have h₄ := orient_rotate a b c
  have h₅ := orient_rotate a b d
  have h₆ := orient_swap_last b c d
  have h₇ := orient_rotate a c d
  have h₈ := orient_rotate b c d
  rw [intersection_iff_separating habc habd (by rwa [h₇]) (by rwa [h₈]),
    intersection_iff_separating (by simpa [h₁] using habc) hacd
      (by rwa [h₅]) (by simpa [h₆] using hbcd),
    intersection_iff_separating (by simpa [h₂] using habd) (by simpa [h₃] using hacd)
      (by rwa [h₄]) hbcd]
  unfold separates
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  simp only [mul_neg, ← neg_mul, neg_neg]
  have hs : orient b c d - orient a c d + orient a b d - orient a b c = 0 := by
    unfold orient
    ring
  exact sign_count _ _ _ _ habc habd hacd hbcd hs

end QuartetGeometry
