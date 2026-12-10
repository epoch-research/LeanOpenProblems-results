import Submission.InitTour
import Submission.SplitTour
import Submission.EvenResidue

/-! A uniform linear bound for finite bipartite graphs. -/

open SimpleGraph

namespace Erdos184.Core
variable {V : Type*} [Fintype V]

open scoped Classical in
/-- An even-degree finite bipartite graph partitions into at most n simple cycles. -/
theorem bipartite_even_bound (G : SimpleGraph V) (χ : V → Bool)
    (hbip : ∀ ⦃u v⦄, G.Adj u v → χ u ≠ χ v) (heven : ∀ v, Even (G.degree v)) :
    Bound G (Fintype.card V) := by
  classical
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨t, h, p, edge, comp, hs⟩ := Ordered.init_tour G heven
  exact (Ordered.split_tour G χ hbip t h p edge comp).mono hs

open scoped Classical in
/-- A finite bipartite graph partitions into at most 2n simple cycles and individual edges. -/
theorem bipartite_bound (G : SimpleGraph V) (χ : V → Bool)
    (hbip : ∀ ⦃u v⦄, G.Adj u v → χ u ≠ χ v) : Bound G (2 * Fintype.card V) := by
  rw [two_mul]
  exact bound_of_even_subgraphs G (fun H hH heven ↦ bipartite_even_bound H χ (fun {_ _} he ↦ hbip (hH he)) heven)

open scoped Classical in
theorem bipartite_decomposition (G : SimpleGraph V) (χ : V → Bool)
    (hbip : ∀ ⦃u v⦄, G.Adj u v → χ u ≠ χ v) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Shape H) ∧ IsDecomposition G D ∧ D.card ≤ 2 * Fintype.card V := by
  obtain ⟨T, ht, hd, hu, hn⟩ := bipartite_bound G χ hbip
  obtain ⟨D, hd1, hd2, hd3⟩ := build T ht hd hu
  exact ⟨D, hd1, hd2, hd3.trans hn⟩

end Erdos184.Core
