import Submission.WindOrient
import Submission.WindMatch

/-! Using the sorted orientation and FIFO rematching together. The main orientation module
is independent of WindMatch; this small client only uses the public APIs of both. -/

namespace Erdos184.WindInitial

open WindOrient Equiv
open scoped BigOperators

variable {V K : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (h : ∀ v, Even (G.degree v))
include h

/-- Low-winding successor: total number of nonincreasing two-step transitions is at most
`|V|`. The external rank does not require a linear order instance on the vertices. -/
theorem exists_initial [LinearOrder K] (rank : V ↪ K) :
    ∃ (O : Orientation G) (σ : Perm O.DirectedEdge), O.IsEulerian ∧
      (∀ e, (σ e).val.fst = e.val.snd) ∧
      (∑ e, if rank (σ e).val.snd ≤ rank e.val.fst then 1 else 0 : ℕ) ≤ Fintype.card V := by
  let q (v : V) : Fin (G.degree v / 2) × Fin 2 ≃ Star G v :=
    WindMatch.sortedPairsBy (G.neighborFinset v) (Nat.two_mul_div_two_of_even (h v)).symm rank
  obtain ⟨O, hO⟩ := exists_orientation_respecting G (pairingOfRows G q)
  have hs (v : V) : WindMatch.Splits (q v) (O.Incoming v) := split_rows G hO v
  let M (v : V) : O.InAt v ≃ O.OutAt v := WindMatch.splitFifo _ _ (hs v)
  refine ⟨O, O.successor M, hO.eulerian, O.successor_fst M, ?_⟩
  calc (∑ e : O.DirectedEdge, if rank (O.successor M e).val.snd ≤ rank e.val.fst then 1 else 0 : ℕ) =
         ∑ v, ∑ w : O.InAt v, if rank (M v w).val.val ≤ rank w.val.val then 1 else 0 :=
           O.sum_successor M (fun a _ b ↦ if rank b ≤ rank a then 1 else 0 : V → V → V → ℕ)
       _ ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ ↦
         WindMatch.sum_nonincrease_sortedPairsBy_le_one (G.neighborFinset v) _ rank _ (hs v)
       _ = _ := by simp

/-- Sum-of-endpoint-ranks version: directly the initial cost for bipartite winding.
Take `tail e = e.val.fst`, `head e = e.val.snd`, and `edges = O.edgeEquiv`. -/
theorem exists_initial_keySum (rank : V ↪ ℕ) :
    ∃ (O : Orientation G) (σ : Perm O.DirectedEdge), O.IsEulerian ∧
      (∀ e, (σ e).val.fst = e.val.snd) ∧
      (∑ e, if rank (σ e).val.fst + rank (σ e).val.snd ≤ rank e.val.fst + rank e.val.snd
        then 1 else 0 : ℕ) ≤ Fintype.card V := by
  obtain ⟨O, σ, hO, hσ, hw⟩ := exists_initial G h rank
  refine ⟨O, σ, hO, hσ, ?_⟩
  convert hw using 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [hσ e, Nat.add_comm (rank e.val.fst) (rank e.val.snd), Nat.add_le_add_iff_left]

end Erdos184.WindInitial
