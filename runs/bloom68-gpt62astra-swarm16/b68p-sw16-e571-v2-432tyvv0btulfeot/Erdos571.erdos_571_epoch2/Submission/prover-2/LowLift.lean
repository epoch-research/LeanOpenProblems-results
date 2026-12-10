import Submission.WindowBound
import Submission.StepMonotone

/-! # The low-moment branch of the coned subdivision step -/

open Fintype Finset Function SimpleGraph

namespace Erdos571.Window

variable {X Y V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {a b : V}

omit [Fintype V] [DecidableRel G.Adj] in
/-- A compatible nonempty family realizes the transformed graph of its ports. -/
theorem realize_ports (S : Finset (Path G ((k+1)+2) a b)) (hn : S.Nonempty) (hc : Compatible S) :
    Step.graph (pairRel S) k ⊑ G := by
  let t : Terminal S ↪ V := ⟨terminal S, terminal_inj S hn hc⟩
  exact Step.contained_of_routes t (route S) (terminal_adj S) (middle_inj S hc)
    (no_middle_terminal S hn hc)

/-- The total size of a fixed two-apex window of injective light walks is at
most a constant times the old extremal number on its ports. -/
theorem low_window_bound (R : X → Y → Prop) (hconn : (incidenceGraph R).Connected)
    (hfree : (Step.graph R k).Free G) (T : Finset (Path G ((k+1)+2) a b))
    (L : ℕ) (hinj : ∀ p ∈ T, Injective p.val) (hlight : ∀ p ∈ T, Light L p) :
    ∃ m ≤ G.degree a + G.degree b,
      T.card ≤ loss (k+1) L * extremalNumber m (incidenceGraph R) := by
  refine bound_of_free_ports _ T L hinj hlight ?_
  intro S _ hn hc hcopy
  exact hfree <| (Step.mono_contained hconn hcopy k).trans (realize_ports S hn hc)

end Erdos571.Window
