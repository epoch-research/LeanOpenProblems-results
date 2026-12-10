import Submission.RoutingDefs

/-! # Joining disjoint links with the physical matching edges -/

open SimpleGraph

namespace EGSolve.Pool.CloseMatching

variable {V : Type*} {G : SimpleGraph V}

private lemma iSup_first {α : Type*} [CompleteLattice α] {n : ℕ} (f : Fin (n+1) → α) :
    (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin n, f i.succ := by
  apply le_antisymm
  · apply iSup_le
    exact Fin.cases le_sup_left (fun j => le_sup_of_le_right (le_iSup (fun i : Fin n => f i.succ) j))
  · exact sup_le (le_iSup f 0) (iSup_le fun j : Fin n => le_iSup f j.succ)

private lemma spanning_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.cons h p).toSubgraph.spanningCoe = edge u v ⊔ p.toSubgraph.spanningCoe := by
  rw [Walk.toSubgraph, Subgraph.sup_spanningCoe, Subgraph.spanningCoe_subgraphOfAdj]
  rfl

/-- Open chain of `n+1` nontrivial, vertex-disjoint paths. Single bridging
edges just concatenate their vertex lists, without inserting any vertex. -/
private lemma link_chain {n : ℕ} {a b : Fin (n+1) → V}
    (p : (i : Fin (n+1)) → G.Walk (a i) (b i)) (simple : ∀ i, (p i).IsPath)
    (hne : ∀ i, a i ≠ b i) (sep : Pairwise fun i j => (p i).support.Disjoint (p j).support)
    (bridge : ∀ i : Fin n, G.Adj (b i.castSucc) (a i.succ)) :
    ∃ w : G.Walk (a 0) (b (Fin.last n)), w.IsPath ∧ n < w.length ∧
      (∀ v ∈ w.support, ∃ i, v ∈ (p i).support) ∧
      w.toSubgraph.spanningCoe = (⨆ i, (p i).toSubgraph.spanningCoe) ⊔
        ⨆ i : Fin n, edge (b i.castSucc) (a i.succ) := by
  induction n with
  | zero =>
    refine ⟨p 0, simple 0, Walk.not_nil_iff_lt_length.mp (fun h => hne 0 h.eq),
      fun v hv => ⟨0, hv⟩, ?_⟩
    rw [iSup_first (fun i => (p i).toSubgraph.spanningCoe)]
    simp
  | succ n ih =>
    obtain ⟨tail, ht, hlen, hsupport, hgraph⟩ :=
      ih (a := fun i => a i.succ) (b := fun i => b i.succ) (fun i => p i.succ)
        (fun i => simple i.succ) (fun i => hne i.succ)
        (fun i j hij => sep (fun he => hij (Fin.succ_injective _ he))) (fun i => bridge i.succ)
    let h : G.Adj (b 0) (a (0 : Fin (n+1)).succ) := bridge 0
    let w := (p 0).append (.cons h tail)
    have vertices : w.support = (p 0).support ++ tail.support := by
      simp only [w, Walk.support_append, Walk.support_cons, List.tail_cons]
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · rw [Walk.isPath_def, vertices, List.nodup_append']
      refine ⟨(simple 0).support_nodup, ht.support_nodup, ?_⟩
      intro v hzero htail
      obtain ⟨i, hi⟩ := hsupport v htail
      exact sep i.succ_ne_zero.symm hzero hi
    · simp only [w, Walk.length_append, Walk.length_cons]
      omega
    · intro v hv
      rw [vertices, List.mem_append] at hv
      rcases hv with hzero | htail
      · exact ⟨0, hzero⟩
      · obtain ⟨i, hi⟩ := hsupport v htail
        exact ⟨i.succ, hi⟩
    · simp only [w, Walk.toSubgraph_append, Subgraph.sup_spanningCoe, spanning_cons, hgraph]
      rw [iSup_first (fun i => (p i).toSubgraph.spanningCoe),
        iSup_first (fun i : Fin (n+1) => edge (b i.castSucc) (a i.succ))]
      ac_rfl

/-- Open the ring at physical edge zero, then close it with that edge. The
open chain has length greater than one, so as a simple path it cannot already
use the edge joining its two ends. The spanning graph equality records exact
coverage, not just that all the physical edges lie on some cycle. -/
lemma closed_ring [Fintype V] {F : SimpleGraph V} {R : Finset V} {n : ℕ} (hn : 0 < n)
    {s t : Fin (n+1) → V} (phys : ∀ i, G.Adj (s i) (t i))
    (hne : ∀ i, t i ≠ s (finRotate _ i)) (links : Links G F R t (fun i => s (finRotate _ i))) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.toSubgraph.spanningCoe =
      (⨆ i, edge (s i) (t i)) ⊔ ⨆ i, (links.p i).toSubgraph.spanningCoe := by
  have rot (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  have bridge (i : Fin n) : G.Adj (s (finRotate _ i.castSucc)) (t i.succ) := by
    rw [rot]; exact phys i.succ
  obtain ⟨w, path, hlen, _, hgraph⟩ := link_chain links.p links.simple hne links.separate bridge
  have last : G.Adj (s (finRotate (n+1) (Fin.last n))) (t 0) := by
    rw [finRotate_last]; exact phys 0
  refine ⟨_, Walk.cons last w, (Walk.cons_isCycle_iff ..).mpr ⟨path, ?_⟩, ?_⟩
  · intro he
    have := path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
    omega
  · rw [spanning_cons, hgraph]
    simp only [finRotate_last, rot]
    rw [iSup_first (fun i => edge (s i) (t i))]
    ac_rfl

end EGSolve.Pool.CloseMatching
