import Submission.EG184.Cost
import Submission.EG184.Separator
import Submission.EG184.InductionBudget

/-!
# Peeling long cycles and splitting the sparse remainder

Edge-count induction for peeling keeps the entire vertex type fixed. Only after the
circumference is bounded do we pass to the two smaller vertex types of a separation.
-/

namespace EG184.Induction

open SimpleGraph

variable {V : Type*} [Fintype V]

open Classical in
private theorem delete_cycle {G : SimpleGraph V} {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeFinset.card + p.length = G.edgeFinset.card ∧
      q G ≤ q H + 1 := by
  classical
  let E := hp.isCircuit.isTrail.edgesFinset
  let H := G.deleteEdges (E : Set (Sym2 V))
  have hsub : E ⊆ G.edgeFinset := fun _ he ↦ mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have hsum : H.edgeFinset.val + E.val = G.edgeFinset.val := by
    dsimp only [H]
    rw [edgeFinset_deleteEdges, Finset.sdiff_val, tsub_add_cancel_of_le (Finset.val_le_iff.mpr hsub)]
  have hE : E.card = p.length := (Multiset.coe_card p.edges).trans p.length_edges
  refine ⟨H, G.deleteEdges_le _, ?_, ?_⟩
  · simpa only [Multiset.card_add, Finset.card_val, hE, edgeFinset_card, Set.fintypeCard_eq_ncard]
      using congrArg Multiset.card hsum
  · rw [q_eq_cost_edgeFinset G, q_eq_cost_edgeFinset H, ← hsum]
    exact (cost_add_le _ _).trans (Nat.add_le_add_left (cost_cycle_le_one hp) _)

open Classical in
/-- The `r` peeled cycles cost at most `r` and remove at least `r * (t+1)` edges.
Every cycle of the spanning remainder has length at most `t`. -/
theorem peel_long_cycles (G : SimpleGraph V) (t : ℕ) :
    ∃ (H : SimpleGraph V) (r : ℕ), H ≤ G ∧
      (∀ (x : V) (p : H.Walk x x), p.IsCycle → p.length ≤ t) ∧
      q G ≤ q H + r ∧ r * (t + 1) + H.edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  by_cases hlong : ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ t < p.length
  · obtain ⟨x, p, hp, hlen⟩ := hlong
    obtain ⟨H, hHG, hedge, hq⟩ := delete_cycle hp
    have hlt : H.edgeFinset.card < G.edgeFinset.card := by omega
    obtain ⟨R, r, hRH, hc, hrq, hre⟩ := peel_long_cycles H t
    refine ⟨R, r + 1, hRH.trans hHG, hc, by omega, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · refine ⟨G, 0, le_rfl, ?_, by simp, by simp⟩
    intro x p hp
    exact le_of_not_gt fun h ↦ hlong ⟨x, p, hp, h⟩
termination_by G.edgeFinset.card
decreasing_by exact hlt

open Classical in
/-- The sparse recurrence: the children and the peeling charge fit inside the parent
potential, and each child has strictly smaller order. -/
theorem sparse_split (G : SimpleGraph V) (h : Large (Fintype.card V))
    (hs : G.edgeFinset.card * (Real.log (Fintype.card V))^8 < (Fintype.card V : ℝ)^2) :
    ∃ (A B : Finset V) (G₁ : SimpleGraph A) (G₂ : SimpleGraph B) (r : ℕ),
      Fintype.card A < Fintype.card V ∧ Fintype.card B < Fintype.card V ∧
      q G ≤ q G₁ + q G₂ + r ∧
      potential (Fintype.card A) + potential (Fintype.card B) + r ≤ potential (Fintype.card V) := by
  classical
  let t := threshold (Fintype.card V)
  obtain ⟨H, r, _, hc, hq, he⟩ := peel_long_cycles G t
  have hr := h.peeling_cost (show r * (t + 1) ≤ G.edgeFinset.card by omega) hs
  obtain ⟨A, B, hcover, ha, hb, hab, hsep⟩ := balanced_separator H t h.separator_size hc
  have hn := h.four
  refine ⟨A, B, shoreLeft H A, shoreRight H A B, r, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]; omega
  · rw [Fintype.card_coe]; omega
  · exact hq.trans (Nat.add_le_add_right (q_le_shores H A B hcover hsep) r)
  · have hmargin : 0 ≤ (Fintype.card V : ℝ) / (8*(Real.log (Fintype.card V))^2) := by positivity
    simpa only [Fintype.card_coe] using (h.sparse_budget ha hb hab hr).trans (sub_le_self _ hmargin)

end EG184.Induction
