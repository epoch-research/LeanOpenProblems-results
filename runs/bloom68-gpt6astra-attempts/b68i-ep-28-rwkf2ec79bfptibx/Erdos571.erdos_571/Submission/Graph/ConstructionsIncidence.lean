import Submission.Graph.ConstructionsPathBalance

/-! Reindexing-invariant incidence counts, with explicit edge names. -/
namespace Erdos571Proof

open Function SimpleGraph Finset
attribute [local instance] Classical.propDecidable

namespace FiniteCounting

 theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : α ⊕ β → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter (fun a => p (.inl a))).card +
      (univ.filter (fun b => p (.inr b))).card := by
  simp only [Finset.card_filter]
  exact Fintype.sum_sum_type _

 theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ a, (univ.filter (fun b => p (a, b))).card := by
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

 theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : α → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter (fun b => p (e.symm b))).card := by
  apply Finset.card_bijective e e.bijective
  intro a
  simp

 theorem card_sum_selection {α β : Type*} [Fintype α] [Fintype β]
    (s : Finset (α ⊕ β)) :
    s.card = (univ.filter (fun a => Sum.inl a ∈ s)).card +
      (univ.filter (fun b => Sum.inr b ∈ s)).card := by
  classical
  simpa using card_filter_sum (fun x => x ∈ s)

end FiniteCounting

namespace RootedGraph

 def nonrootSelected (F : RootedGraph) (s : Finset (Fin F.nonroots)) : F.Vertex → Prop
  | .inl _ => False
  | .inr u => u ∈ s

 theorem nonrootSelected_iff (F : RootedGraph) (s : Finset (Fin F.nonroots)) (v : F.Vertex) :
    F.nonrootSelected s v ↔ ∃ u ∈ s, Sum.inr u = v := by
  cases v <;> simp [nonrootSelected]

/-- Incidence counts are independent of an edge presentation. -/
theorem incidentEdges_card_model (F : RootedGraph) {E : Type*} [Fintype E]
    (M : EdgeModel F.Vertex E) (hM : M.graph = F.graph) (s : Finset (Fin F.nonroots)) :
    (F.incidentEdges s).card =
      (univ.filter (fun e => F.nonrootSelected s (M.left e) ∨
        F.nonrootSelected s (M.right e))).card := by
  classical
  have hfin : F.graph.edgeFinset = M.graph.edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    rw [hM]
  unfold incidentEdges
  rw [hfin, M.card_filter_edges]
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and, EdgeModel.pair, Sym2.mem_iff,
    nonrootSelected_iff]
  aesop

 theorem incidentEdges_card_colored (F : RootedGraph) (s : Finset (Fin F.nonroots)) :
    (F.incidentEdges s).card =
      (univ.filter (fun e : F.AEdge => F.nonrootSelected s e.1.1 ∨
        F.nonrootSelected s e.1.2)).card :=
  F.incidentEdges_card_model (ColoredEdge.model F.graph F.coloring)
    (ColoredEdge.graph_eq F.graph F.coloring) s

/-- The edge model for `AInternal`, after its finite relabelling. -/
noncomputable def AModel (F : RootedGraph) (m : ℕ) :
    EdgeModel (F.AInternal m).Vertex (TwoHub.Edge F.graph F.coloring m F.isNonroot) :=
  (TwoHub.model F.graph F.coloring m F.isNonroot).relabel (F.AEquiv m)

 theorem AModel_graph (F : RootedGraph) (m : ℕ) :
    (F.AModel m).graph = (F.AInternal m).graph :=
  EdgeModel.relabel_graph _ _

/-- Membership in a set of raw nonroots, viewed as a predicate on all vertices. -/
def ASelected (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m)) :
    TwoHub.Vertex F.graph F.coloring m → Prop
  | .inl _ => False
  | .inr (.inl (.inl _)) => False
  | .inr (.inl (.inr u)) => Sum.inl u ∈ s
  | .inr (.inr p) => Sum.inr p ∈ s

@[simp] theorem ASelected_raw_root (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m))
    (r : F.ARoot) : ¬ F.ASelected m s (F.ArawEquiv m (.inl r)) := by
  cases r <;> exact id

@[simp] theorem ASelected_raw_nonroot (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m))
    (u : F.ANonroot m) : F.ASelected m s (F.ArawEquiv m (.inr u)) ↔ u ∈ s := by
  cases u <;> rfl

noncomputable def ASelectedSet (F : RootedGraph) (m : ℕ)
    (s : Finset (Fin (F.AInternal m).nonroots)) : Finset (F.ANonroot m) :=
  s.image (F.ANonrootIndex m)

@[simp] theorem card_ASelectedSet (F : RootedGraph) (m : ℕ)
    (s : Finset (Fin (F.AInternal m).nonroots)) : (F.ASelectedSet m s).card = s.card :=
  Finset.card_image_of_injective _ (F.ANonrootIndex m).injective

 theorem nonrootSelected_AEquiv (F : RootedGraph) (m : ℕ)
    (s : Finset (Fin (F.AInternal m).nonroots)) (v : (F.AInternal m).Vertex) :
    (F.AInternal m).nonrootSelected s v ↔
      F.ASelected m (F.ASelectedSet m s) (F.AEquiv m v) := by
  cases v with
  | inl r =>
    change False ↔ F.ASelected m (F.ASelectedSet m s) (F.ArawEquiv m (.inl (F.ARootIndex r)))
    simp
  | inr u =>
    change u ∈ s ↔ F.ASelected m (F.ASelectedSet m s)
      (F.ArawEquiv m (.inr (F.ANonrootIndex m u)))
    rw [ASelected_raw_nonroot]
    constructor
    · exact fun hu => Finset.mem_image_of_mem _ hu
    · intro hu
      obtain ⟨u', hu', he⟩ := Finset.mem_image.mp hu
      exact (F.ANonrootIndex m).injective he ▸ hu' 

 theorem nonrootSelected_AEquiv_symm (F : RootedGraph) (m : ℕ)
    (s : Finset (Fin (F.AInternal m).nonroots)) (v : TwoHub.Vertex F.graph F.coloring m) :
    (F.AInternal m).nonrootSelected s ((F.AEquiv m).symm v) ↔
      F.ASelected m (F.ASelectedSet m s) v := by
  exact (F.nonrootSelected_AEquiv m s ((F.AEquiv m).symm v)).trans (by
    rw [Equiv.apply_symm_apply])

noncomputable def AIncidentSet (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m)) :
    Finset (TwoHub.Edge F.graph F.coloring m F.isNonroot) :=
  univ.filter (fun e => F.ASelected m s (TwoHub.left F.graph F.coloring m F.isNonroot e) ∨
    F.ASelected m s (TwoHub.right F.graph F.coloring m F.isNonroot e))

 theorem AInternal_incidentEdges_card (F : RootedGraph) (m : ℕ)
    (s : Finset (Fin (F.AInternal m).nonroots)) :
    ((F.AInternal m).incidentEdges s).card = (F.AIncidentSet m (F.ASelectedSet m s)).card := by
  rw [(F.AInternal m).incidentEdges_card_model (F.AModel m) (F.AModel_graph m)]
  change (univ.filter (fun e => (F.AInternal m).nonrootSelected s
    ((F.AEquiv m).symm (TwoHub.left F.graph F.coloring m F.isNonroot e)) ∨
    (F.AInternal m).nonrootSelected s
    ((F.AEquiv m).symm (TwoHub.right F.graph F.coloring m F.isNonroot e)))).card = _
  congr 1
  apply Finset.filter_congr
  intro e _
  exact or_congr (F.nonrootSelected_AEquiv_symm m s _) (F.nonrootSelected_AEquiv_symm m s _)

end RootedGraph
end Erdos571Proof
