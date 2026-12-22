import Target
import Geometry84EE.InitialFaceState
import Geometry84EE.EulerEdgeCount
import Geometry84EE.LowDegreeDeletion

/-- Formalizes Cardinal–Hoffmann–Kusters, Theorem 1 and Section 3. -/
theorem wishpool_solution : wishpool_target_prop :=
  StackedFamily.frozen_target_of_edge_bound (fun hn G p hdraw =>
    StackedFamily.strict_edge_bound_of_two_neighbors
      (fun _ hn G p h => StackedFamily.strict_edge_bound_two_neighbors hn G p h)
      _ (Nat.le_trans (by decide : 3 ≤ 4) hn) G p hdraw)
