import Submission.HNTop.Interface

namespace HNTop

/-- Sum weights along the unique path from a chosen root in each component.
For adjacent vertices, the common part of the two root paths cancels modulo two. -/
theorem forest_weight {I : Type*} [Finite I] (G : SimpleGraph I) (hG : G.IsAcyclic)
    (r : I → Fin 3) : ∃ B : I → ZMod 2, ∀ a b, G.Adj a b → weight (r a) (r b) = B a + B b := by
  classical
  let cost {u v : I} (p : G.Walk u v) : ZMod 2 :=
    (p.darts.map fun d ↦ weight (r d.fst) (r d.snd)).sum
  have cost_concat {u v w : I} (p : G.Walk u v) (h : G.Adj v w) :
      cost (p.concat h) = cost p + weight (r v) (r w) := by
    simp [cost, List.concat_eq_append]
  have step {s t a b : I} (hst : s = t) (p : G.Path s a) (q : G.Path t b) (h : G.Adj a b) :
      weight (r a) (r b) = cost p.val + cost q.val := by
    subst t
    by_cases ha : a ∈ q.val.support
    · rw [hG.path_concat p.isPath q.isPath h ha, cost_concat, CharTwo.add_cancel_left]
    · have hb := hG.mem_support_of_ne_mem_support_of_adj_of_isPath p.isPath q.isPath h ha
      rw [add_comm (cost p.val), hG.path_concat q.isPath p.isPath h.symm hb, cost_concat,
        CharTwo.add_cancel_left]
      exact (by decide : ∀ i j : Fin 3, weight i j = weight j i) _ _
  let root (c : G.ConnectedComponent) : I := c.nonempty_supp.some
  have reach (v : I) : G.Reachable (root (G.connectedComponentMk v)) v :=
    SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).nonempty_supp.some_mem
  let path (v : I) := (reach v).some.toPath
  exact ⟨fun v ↦ cost (path v).val, fun a b hab ↦
    step (congrArg root (SimpleGraph.ConnectedComponent.sound hab.reachable)) (path a) (path b) hab⟩

end HNTop
