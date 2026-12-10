import Submission.Graph.ConstructionsRooted

/-! A length-two path rooted at an endpoint. In particular both colors occur
among the nonroots, so neither hub is isolated in the first construction. -/
namespace Erdos571Proof
namespace RootedGraph

open SimpleGraph
attribute [local instance] Classical.propDecidable

private def seedGraph : SimpleGraph (Fin 1 ⊕ Fin 2) where
  Adj x y := (x = .inr 0 ∧ y ≠ .inr 0) ∨ (y = .inr 0 ∧ x ≠ .inr 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)⟩

/-- The path root--middle--endpoint, with the root at one endpoint. -/
abbrev seed : RootedGraph where
  roots := 1
  nonroots := 2
  graph := seedGraph
  coloring := .mk (fun x => if x = .inr 0 then 1 else 0) (by
    intro x y h
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · simp [hx, hy]
    · simp [hx, hy])
  independent := by intro i j; simp [seedGraph]

@[simp] theorem seed_roots : seed.roots = 1 := rfl
@[simp] theorem seed_nonroots : seed.nonroots = 2 := rfl

private theorem seed_edgeFinset : seedGraph.edgeFinset =
    {s(Sum.inl 0, Sum.inr 0), s(Sum.inr 0, Sum.inr 1)} := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset]
    fin_cases x <;> fin_cases y <;> simp [SimpleGraph.mem_edgeSet, seedGraph]

@[simp] theorem seed_edges : seed.edges = 2 := by
  classical
  rw [edges, seed_edgeFinset]
  simp

 theorem seed_bothColors : seed.BothColors := by
  intro d
  fin_cases d
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

 theorem seed_connected : seed.graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨.inr 0, ?_⟩
  intro v
  by_cases hv : v = .inr 0
  · subst v; exact .rfl
  · exact (show seed.graph.Adj (.inr 0) v from Or.inl ⟨rfl, hv⟩).reachable

 theorem seed_balanced : seed.Balanced := by
  classical
  intro s
  rw [seed_edges]
  change 2 * s.card ≤ 2 * (seed.incidentEdges s).card
  change Finset (Fin 2) at s
  fin_cases s <;> simp [incidentEdges, seed_edgeFinset, Finset.filter_insert, Finset.filter_singleton, Sym2.mem_iff]

 theorem seed_power_connected {t : ℕ} (ht : 0 < t) : (seed.power t).Connected :=
  seed.power_connected seed_connected (by decide) ht

end RootedGraph
end Erdos571Proof
