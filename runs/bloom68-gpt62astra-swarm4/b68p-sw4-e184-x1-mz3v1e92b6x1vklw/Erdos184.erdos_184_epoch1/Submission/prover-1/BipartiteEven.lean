import Submission.FormalRethread
import Submission.FormalOrbitGraph

/-! # The bipartite cycle bound in the even-degree case

Consecutive neighbor pairs, coherently oriented and shifted, give at most one
rank descent per centre. Splitting the resulting threads on their two vertex
classes in order charges every final cycle to these descents.
-/

namespace EG
open SimpleGraph FormalOrbitGraph

open scoped Classical in
theorem bipartite_even_decomposition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (colour : V → Bool) (hc : ∀ u v, G.Adj u v → colour u ≠ colour v)
    (even : ∀ v, Even (G.degree v)) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      G.IsDecomposition D ∧ D.card ≤ Fintype.card V := by
  let r := FormalRethread.finiteRank V
  obtain ⟨I⟩ := FormalRethread.exists_threading G even r r.injective
  let X := I.edges colour (fun {_ _} h => hc _ _ h)
  obtain ⟨τ, ht, _, hs, hb⟩ := X.exists_simple_of_budgets r I.σ I.follows le_rfl le_rfl
  obtain ⟨D, hD, hdec, hd⟩ := exists_decomposition_of_formalSplit G τ X I.edge_eq ht hs
  have hsum := I.sum_budgets colour (fun {_ _} h => hc _ _ h)
  change (X.descents r false I.σ).card + (X.descents r true I.σ).card ≤ Nat.card V at hsum
  have he := Nat.card_eq_fintype_card (α := V)
  exact ⟨D, hD, hdec, by omega⟩

end EG
