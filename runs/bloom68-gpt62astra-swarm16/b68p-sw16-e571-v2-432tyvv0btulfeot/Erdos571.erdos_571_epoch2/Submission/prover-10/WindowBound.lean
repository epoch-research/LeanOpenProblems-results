import Submission.WindowRoutes
import Submission.Incidence

/-! # Bounding a light two-apex window by the extremal number on the ports -/

open Fintype Finset Function SimpleGraph
namespace Erdos571.Window

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {k : ℕ}

open Classical in
/-- Count a light family by applying an old extremal bound to selected ports.
It suffices that every nonempty compatible subfamily has `H`-free port graph.
The auxiliary graph uses only neighbors of the two anchors. -/
theorem bound_of_free_ports (H : SimpleGraph W) (T : Finset (Path G ((k+1)+2) a b))
    (L : ℕ) (hinj : ∀ p ∈ T, Injective p.val) (hlight : ∀ p ∈ T, Light L p)
    (hfree : ∀ S ⊆ T, S.Nonempty → Compatible S → H.Free (incidenceGraph (pairRel S))) :
    ∃ m ≤ G.degree a + G.degree b, T.card ≤ loss (k+1) L * extremalNumber m H := by
  classical
  obtain ⟨S, hST, hc, hbound⟩ := extract (Nat.succ_pos _) T L hinj hlight
  let m := (leftSide S).card + (rightSide S).card
  refine ⟨m, Nat.add_le_add (card_leftSide_le S) (card_rightSide_le S), hbound.trans ?_⟩
  apply Nat.mul_le_mul_left
  rcases S.eq_empty_or_nonempty with he|hne
  · simp [he]
  · have he := card_edgeFinset_le_extremalNumber (hfree S hST hne hc)
    rw [incidenceGraph.card_edges, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at he
    calc
      _ = Fintype.card (PairEdge S) := (card_pairEdge S hc).symm
      _ ≤ _ := he

end Erdos571.Window
