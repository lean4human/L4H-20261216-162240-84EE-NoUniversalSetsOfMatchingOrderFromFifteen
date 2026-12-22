import Target
import Mathlib

/- This definition is an independent transcription of
   google-deepmind/formal-papers, 73c76b4ba5589d4214cc55baeacc7d3984d29c86,
   PaperLib/Topology/JordanCurve/PlanarGraph/Basic.lean, IsPlanarDrawing.
   It is checked here without requiring the newer toolchain. -/

namespace CanonicalSourceBridge

open Set
open scoped unitInterval

def SourceDrawing {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)) : Prop :=
  Function.Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Function.Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') →
        Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1)

def SourceTopologicallyPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)), SourceDrawing G ν γ

def toComplex (v : Pt45) : ℂ := ⟨v 0, v 1⟩

theorem toComplex_injective : Function.Injective toComplex := by
  intro a b h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem toComplex_interpolate (a b : Pt45) (t : ℝ) :
    toComplex ((1-t) • a + t • b) =
      (1-t) • toComplex a + t • toComplex b := by
  apply Complex.ext <;> simp [toComplex, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem complex_path_point (a b : Pt45) (t : unitInterval) :
    Path.segment (toComplex a) (toComplex b) t = toComplex (Path.segment a b t) := by
  simp [Path.segment_apply, AffineMap.lineMap_apply_module, toComplex_interpolate]

theorem strict45_to_source_drawing {n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin n → Pt45} (hs : Strict45 G p) :
    SourceDrawing G (toComplex ∘ p)
      (fun u v _ => Path.segment (toComplex (p u)) (toComplex (p v))) := by
  let inj := hs.1.1
  refine ⟨toComplex_injective.comp inj, ?_, ?_, ?_, ?_⟩
  · intro u v edge
    exact Path.segment_injective_of_ne ((toComplex_injective.comp inj).ne edge.ne)
  · intro u v edge
    simp [segment_symm]
  · intro u v edge w
    rintro ⟨t,ht,he⟩
    change Path.segment (toComplex (p u)) (toComplex (p v)) t = toComplex (p w) at he
    rw [complex_path_point] at he
    have hp := toComplex_injective he
    have hm : p w ∈ segment ℝ (p u) (p v) := by
      rw [← Path.range_segment]
      exact ⟨t, hp⟩
    have hpInj := Path.segment_injective_of_ne (inj.ne edge.ne)
    rcases hs.2 u v edge w hm with hwu | hwv
    · have heq : Path.segment (p u) (p v) t = Path.segment (p u) (p v) 0 := by simpa [hwu] using hp
      exact (ne_of_gt ht.1) (hpInj heq)
    · have heq : Path.segment (p u) (p v) t = Path.segment (p u) (p v) 1 := by simpa [hwv] using hp
      exact (ne_of_lt ht.2) (hpInj heq)
  · intro u v u' v' edge edge' ne
    apply Set.disjoint_left.mpr
    rintro z ⟨t,ht,he⟩ ⟨t',ht',he'⟩
    change Path.segment (toComplex (p u)) (toComplex (p v)) t = z at he
    change Path.segment (toComplex (p u')) (toComplex (p v')) t' = z at he'
    rw [complex_path_point] at he he'
    have hEq := toComplex_injective (he.trans he'.symm)
    have hi : Path.segment (p u) (p v) t ∈
        segment ℝ (p u) (p v) ∩ segment ℝ (p u') (p v') := by
      rw [← Path.range_segment, ← Path.range_segment]
      exact ⟨⟨t,rfl⟩,⟨t',hEq.symm⟩⟩
    obtain ⟨w,hw,hew⟩ := hs.1.2 u v u' v' edge edge' ne hi
    have hcases : w = u ∨ w = v := by simpa using hw.1
    have hpInj := Path.segment_injective_of_ne (inj.ne edge.ne)
    rcases hcases with hwu | hwv
    · have heq : Path.segment (p u) (p v) t = Path.segment (p u) (p v) 0 := by simpa [hwu] using hew.symm
      exact (ne_of_gt ht.1) (hpInj heq)
    · have heq : Path.segment (p u) (p v) t = Path.segment (p u) (p v) 1 := by simpa [hwv] using hew.symm
      exact (ne_of_lt ht.2) (hpInj heq)

theorem planar45_to_source_topologicallyPlanar {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : planar45 G) : SourceTopologicallyPlanar G := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, _, strict45_to_source_drawing hp⟩

end CanonicalSourceBridge
