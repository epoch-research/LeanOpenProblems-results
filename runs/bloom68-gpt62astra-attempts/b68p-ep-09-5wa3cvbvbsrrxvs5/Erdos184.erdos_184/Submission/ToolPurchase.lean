import Submission.ToolPieces

/-! Purchase arbitrary edge-disjoint graph blocks at their actual costs, with
or without a remaining graph. A block may have many connected components. -/
namespace EG
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype V]

@[simp] theorem q_bot : q (⊥ : SimpleGraph V) = 0 := by
  simpa only [edgeFinset_card,Set.fintypeCard_eq_ncard,edgeSet_bot,Set.ncard_empty,Nat.le_zero] using q_le_edges (⊥ : SimpleGraph V)

/-- Sum the costs of graph blocks that do not share edges (vertices may repeat). -/
theorem q_sup_le_sum (s : Finset I) (K : I → SimpleGraph V)
    (sep : (s : Set I).PairwiseDisjoint K) : q (s.sup K) ≤ ∑ i ∈ s, q (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sup_insert, sum_insert hi]
    apply (q_add (K := K i) (L := s.sup K) ?_).trans
    · exact Nat.add_le_add_left (ih (sep.subset (by simp))) _
    · rw [Finset.disjoint_sup_right]; intro j hj
      exact sep (mem_insert_self ..) (mem_insert_of_mem hj) (fun e ↦ hi (e ▸ hj))

/-- Buy an arbitrary finite list of disjoint graph blocks, leaving all and
only the unpurchased edges. No monotonicity of `q` is assumed. -/
theorem q_purchase_blocks (G : SimpleGraph V) (s : Finset I) (K : I → SimpleGraph V)
    (sub : ∀ i ∈ s, K i ≤ G) (sep : (s : Set I).PairwiseDisjoint K) :
    q G ≤ (∑ i ∈ s, q (K i)) + q (G \ s.sup K) :=
  (q_split (Finset.sup_le sub)).trans (Nat.add_le_add_right (q_sup_le_sum s K sep) _)

end
end EG
