import Submission.SepDefs

/-! # The prefix bound for a DFS path leaving a connected set -/

namespace EG184.Sep

open SimpleGraph

/-- A vertex on the path with a neighbor in `C` occurs among its first `L + 2` vertices. -/
theorem neighbor_mem_prefix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {L : ℕ} (hL : ShortCycles G L) {C : Finset V} (hc : ConnIn G C) {u b z y : V}
    (hu : u ∈ C) (p : G.Walk u b) (hp : p.IsPath) (hout : ∀ a ∈ p.support.tail, a ∉ C)
    (hz : z ∈ p.support) (hy : y ∈ C) (hzy : G.Adj z y) : z ∈ p.support.take (L + 2) := by
  let s := p.takeUntil z hz
  rw [List.mem_take_iff_idxOf_lt hz, ← p.length_takeUntil hz]
  change s.length < L + 2
  -- This covers the empty prefix and the possible repetition of its single edge.
  by_cases hshort : s.length ≤ 1
  · omega
  have hs : s.IsPath := hp.takeUntil hz
  have hsout : ∀ a ∈ s.support.tail, a ∉ C := by
    intro a ha
    apply hout
    rw [← p.take_spec hz, Walk.tail_support_append]
    exact List.mem_append_left _ ha
  have hzout : z ∉ C := hsout z (Walk.end_mem_tail_support
    (Walk.not_nil_iff_lt_length.mpr (by omega)))
  -- Return from z through y along a simple path inside C.
  obtain ⟨w, hw⟩ := hc y hy u hu
  have hin : ∀ a ∈ w.bypass.support, a ∈ C :=
    fun a ha => hw a (w.support_bypass_subset_support ha)
  let q : G.Walk z u := Walk.cons hzy w.bypass
  have hq : q.IsPath := w.bypass_isPath.cons (fun ha => hzout (hin z ha))
  have hd : s.support.tail.Disjoint q.support.tail := by
    intro a ha hqmem
    exact hsout a ha (hin a hqmem)
  have hlen := hL u (s.append q) (hs.isCycle_append hq hd (Or.inl (by omega)))
  rw [Walk.length_append] at hlen
  omega

end EG184.Sep
