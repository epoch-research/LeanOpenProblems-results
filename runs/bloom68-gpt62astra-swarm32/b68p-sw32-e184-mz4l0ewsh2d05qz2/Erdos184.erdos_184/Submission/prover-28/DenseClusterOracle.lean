import Submission.DenseHubs
import Submission.DenseReservoir
import Submission.ClusterOut
import Submission.DenseArith

/-! # Existence of a dense cluster setup -/

namespace Erdos184Aux
open scoped Classical

/-- A sufficiently large eligible set in a graph of high minimum degree admits a dense setup. -/
theorem exists_dense_setup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (q : ℕ) (hs : DenseScale (Fintype.card V) q)
    (hm : ∀ v, q ^ 99 ≤ G.degree v) (hA : Fintype.card V ≤ 10 * A.card) :
    Nonempty (DenseSetup G A q) := by
  obtain ⟨k, hk, f, H, hHA, hH, hhi, hcut⟩ := dense_hubs G A q hs hm hA
  -- The two lemmas use different decision procedures to filter each fiber of `f`.
  obtain ⟨U, hU, hr⟩ := dense_reservoir G f H q hs (fun v hv ↦ by convert! hhi v hv)
    (fun i ↦ by
      have h := hcut i
      unfold Erdos184Prep.RobustBlock at h
      convert! h)
  refine denseSetup_of_pruned_ports (f := f) hk hHA hH
    ((Nat.mul_le_mul_left 132 hU).trans hs.reservoir_small) ?_
  convert! hr

end Erdos184Aux
