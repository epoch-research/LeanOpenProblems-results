import Submission.Proof.LedgerLocal

/-! Exact global row Fubini and the actual local-nine B-pair charge. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext MixedCoverage
open scoped BigOperators Classical
namespace ActualLedger
noncomputable section
variable {V : Type*} [Fintype V]

lemma Wstar_eq_ordered (T G B : SimpleGraph V) :
    Wstar T G B = ∑ A : V, ∑ z : V, if A ≠ z then rstar T G B A z else 0 := by
  rw [Wstar_eq_sum_rstar]
  apply sum_congr rfl
  intro A _
  have he : (univ.erase A : Finset V) = univ.filter (fun z => A ≠ z) := by
    ext z
    simp [ne_comm]
  rw [he,sum_filter]

lemma ordered_reverse_rows (T G B : SimpleGraph V) :
    (∑ A : V, ∑ z : V, if A ≠ z then rstar T G B z A else 0) = Wstar T G B := by
  rw [sum_comm,Wstar_eq_ordered]
  simp only [ne_comm]

/-- All B-root pairs, without suppressing zero-load or other physical roots,
cost at most eighteen actual edges under local B-degree nine. -/
theorem orderedBCharge_le [DecidableEq V] (G B : SimpleGraph V)
    (h9 : SquareCore.LocalNine G B) :
    orderedHCharge G B ≤ 18 * G.edgeFinset.card := by
  have hx (x : V) : 2 * localHEdges G B x ≤ 9 * G.degree x := by
    rw [two_mul_localHEdges]
    calc
      _ ≤ ∑ _u ∈ G.neighborFinset x, 9 := by
        apply sum_le_sum
        intro u hu
        have hb := h9 x u ((G.mem_neighborFinset x u).mp hu)
        simpa only [card_eq_sum_ones,sum_filter] using hb
      _ = _ := by simp [mul_comm]
  rw [orderedHCharge_double_count]
  calc
    _ ≤ ∑ x : V, 9 * G.degree x := sum_le_sum (fun x _ => hx x)
    _ = _ := by rw [← mul_sum,G.sum_degrees_eq_twice_card_edges]; ring

end
end ActualLedger
