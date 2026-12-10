import Submission.PosaFront
import Submission.PosaClose

/-! # A small closed neighborhood supported on a cycle -/

namespace Erdos184Prep
open SimpleGraph Posa

/-- In a nonempty graph, there is a nonempty subset with closed neighborhood
of order at most three times its own. If the subset has more than one vertex,
a single simple cycle contains all of it. -/
theorem posa_block {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ (S B : Finset V), S.Nonempty ∧ S ⊆ B ∧ B.card ≤ 3 * S.card ∧
      (∀ v ∈ S, ∀ u, G.Adj v u → u ∈ B) ∧
      (S.card ≤ 1 ∨ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ S ⊆ p.support.toFinset) := by
  obtain ⟨P, hn, hd, hc, hm⟩ := exists_longest G
  refine ⟨ends G P, block G P, ⟨P.head hn, Reach.base.head_mem hn⟩,
    ends_subset_block, card_block, fun _ hx _ ha => adj_mem_block_of_longest hd hc hm hx ha,
    endpoints_in_cycle hd hc⟩

end Erdos184Prep
