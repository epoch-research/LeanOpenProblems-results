import Submission.MakeReady
import Submission.MakeCopies
import Submission.MakeRouted
import Submission.InteriorExists
import Submission.PackCycles

/-! # Absorb every internal edge on a positive fraction of a confined neighborhood -/

namespace Erdos184Aux
open SimpleGraph

open scoped Classical in
/-- In a confined neighborhood with sufficiently many dense vertices, choose a large
set whose internal edges are consumed by a small packing. The connecting paths use
other vertices, so the unconsumed edges incident with the set form a bipartite graph. -/
theorem local_absorb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S U : Finset V) (q : ℕ) (hq : 201 ≤ q) (hSU : S ⊆ U)
    (hN : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ U) (hm₀ : q ^ 100 ≤ U.card) (hm₁ : U.card ≤ q ^ 101)
    (hhigh : U.card ≤ 6 * (S.filter (fun x ↦ q ^ 99 ≤ G.degree x)).card) :
    ∃ (A : Finset V) (D : Finset G.Subgraph), A ⊆ S ∧ U.card ≤ 100000000 * A.card ∧
      (∀ H ∈ D, Allowed H) ∧ Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
      (∀ e ∈ G.edgeSet, e ∈ A.sym2 → ∃ H ∈ D, e ∈ H.edgeSet) ∧ D.card ≤ 5 * U.card := by
  classical
  obtain ⟨D⟩ := exists_ready G S U hq hSU hN hm₀ hm₁ hhigh
  let bad := coarseSmallEdges G q D.C D.F D.A
  obtain ⟨P⟩ := exists_interiorPaths G D.A bad
  obtain ⟨B⟩ := exists_copyChains D P
  obtain ⟨R⟩ := exists_routed D hSU (by omega) hm₀ hm₁ P B
  obtain ⟨out,hg,hd,hcover,hcard⟩ := pack_cycles D hSU P B R
  exact ⟨D.A,out,D.subset_S,D.many,hg,hd,hcover,hcard⟩

end Erdos184Aux
