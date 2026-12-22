import Geometry84EE.StraightLineEuler
import Geometry84EE.EulerTopologicalBridge

namespace CanonicalSourceBridge

open scoped unitInterval

private theorem pathInterior (a b : ℂ) :
    Path.segment a b '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  rw [openSegment_eq_image_lineMap]
  ext z
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨(t : ℝ), ⟨ht.1,ht.2⟩, h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨⟨t,ht.1.le,ht.2.le⟩, ⟨ht.1,ht.2⟩,h⟩

theorem strict_to_straight {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (hs : Strict45 G p) : G.IsStraightLinePlanarDrawing (toComplex ∘ p) := by
  have h := strict45_to_source_drawing hs
  refine ⟨h.1, ?_, ?_⟩
  · intro u v huv w
    rw [← pathInterior]
    exact h.2.2.2.1 huv w
  · intro u v x y huv hxy hne
    rw [← pathInterior, ← pathInterior]
    exact h.2.2.2.2 huv hxy hne

theorem planar45_has_euler_rotation {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : planar45 G) : ∃ R : G.RotationScheme, SimpleGraph.IsPlanarMap R := by
  obtain ⟨p,hp⟩ := h
  have hp' := strict_to_straight hp
  exact ⟨_, SimpleGraph.isPlanarMap_geomCCWRotationScheme G _ hp'⟩

end CanonicalSourceBridge
