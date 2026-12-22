import Geometry84EE.FaceHistory

namespace StackedFamily

structure FaceState (m : ℕ) where
  faces : Finset (Finset ℕ)
  count : faces.card = 2*m+4
  valid : ∀ f ∈ faces, f.card = 3 ∧ ∀ x ∈ f, x < m+4

def initialFaces : FaceState 0 where
  faces := {{0,1,2},{0,1,3},{0,2,3},{1,2,3}}
  count := by decide
  valid := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      simp +decide

def child (v : ℕ) (f : Finset ℕ) (x : ℕ) : Finset ℕ := insert v (f.erase x)

theorem child_injective {v : ℕ} {f : Finset ℕ} (hv : v ∉ f) :
    Set.InjOn (child v f) f := by
  intro x hx y _ h
  by_contra hxy
  have hx' : x ∈ child v f y :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxy,hx⟩)
  rw [← h] at hx'
  exact (Finset.mem_insert.mp hx').elim (fun e => hv (e ▸ hx))
    (fun e => (Finset.mem_erase.mp e).1 rfl)

/-- Replace the selected triangle by the three triangles containing the new vertex. -/
def splitFace {m : ℕ} (s : FaceState m) (f : s.faces) : FaceState (m+1) := by
  let v := m+4
  let children := f.val.image (child v f.val)
  have hv : v ∉ f.val := fun h => (Nat.lt_irrefl v) ((s.valid f.val f.property).2 v h)
  have hdis : Disjoint (s.faces.erase f.val) children := by
    apply Finset.disjoint_left.mpr
    intro t ht hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact (Nat.lt_irrefl v) ((s.valid _ (Finset.mem_erase.mp ht).2).2 v
      (Finset.mem_insert_self _ _))
  refine ⟨s.faces.erase f.val ∪ children, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis,
      Finset.card_erase_of_mem f.property, s.count,
      Finset.card_image_of_injOn (child_injective hv), (s.valid _ f.property).1]
    omega
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨htc, hlt⟩ := s.valid t (Finset.mem_erase.mp ht).2
      exact ⟨htc, fun x hx => by have := hlt x hx; omega⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
      refine ⟨?_, ?_⟩
      · unfold child
        rw [Finset.card_insert_of_notMem (fun h => hv (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hy, (s.valid _ f.property).1]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · dsimp [v]
          omega
        · have := (s.valid _ f.property).2 x (Finset.mem_of_mem_erase hx)
          omega

end StackedFamily
