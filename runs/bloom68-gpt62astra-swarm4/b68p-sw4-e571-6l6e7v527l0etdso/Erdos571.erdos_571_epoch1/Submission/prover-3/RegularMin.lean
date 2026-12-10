import FormalConjecturesUtil

/-!
# Finding an induced subgraph of large minimum degree

Interedges count ordered pairs. Erasing a vertex of restricted degree `d` removes `2 * d`
interedges, so deleting vertices of degree below `D / 2` preserves the strict edge bound.
-/

open scoped BigOperators Finset

namespace Erdos571.Regular

variable {V : Type}

/-- Count ordered interedges by their first endpoint. -/
theorem sum_filter_adj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, (B.filter (G.Adj x)).card = #(G.interedges A B) := by
  simp only [SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product]

/-- The neighbors of a vertex in the induced graph are its original neighbors in `T`. -/
theorem induce_degree [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (x : T) :
    (G.induce (T : Set V)).degree x = (T.filter (G.Adj x)).card := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  change (T.attach.filter (fun y : T ↦ G.Adj x y)).card = _
  rw [Finset.filter_attach (G.Adj x), Finset.card_map, Finset.card_attach]

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Erasing `x` removes one ordered interedge in each direction for each neighbor of `x`. -/
private theorem card_interedges_erase (S : Finset V) {x : V} (hx : x ∈ S) :
    #(G.interedges (S.erase x) (S.erase x)) + 2 * (S.filter (G.Adj x)).card =
      #(G.interedges S S) := by
  have row (B : Finset V) :
      #(G.interedges (S.erase x) B) + (B.filter (G.Adj x)).card = #(G.interedges S B) := by
    simpa only [← sum_filter_adj] using S.sum_erase_add (fun y ↦ (B.filter (G.Adj y)).card) hx
  have swap : #(G.interedges S (S.erase x)) = #(G.interedges (S.erase x) S) := by
    have := G.symm
    exact Rel.card_interedges_comm (r := G.Adj) S (S.erase x)
  have col := row (S.erase x)
  rw [swap, Finset.filter_erase,
    Finset.erase_eq_of_notMem (show x ∉ S.filter (G.Adj x) by simp)] at col
  rw [two_mul, ← add_assoc, col, row S]

/-- Peel off vertices of degree less than `D / 2` while preserving the strict edge bound. -/
theorem choose_min_degree (S : Finset V) (D : ℝ)
    (h : D * S.card < (#(G.interedges S S) : ℝ)) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ x ∈ T, D / 2 ≤ ((T.filter (G.Adj x)).card : ℝ) := by
  induction S using Finset.eraseInduction with
  | _ S ih =>
    by_cases hall : ∀ x ∈ S, D / 2 ≤ ((S.filter (G.Adj x)).card : ℝ)
    · refine ⟨S, Finset.Subset.rfl, Finset.nonempty_iff_ne_empty.mpr ?_, hall⟩
      rintro rfl
      simp at h
    · push Not at hall
      obtain ⟨x, hx, hd⟩ := hall
      have h' : D * (S.erase x).card < (#(G.interedges (S.erase x) (S.erase x)) : ℝ) := by
        rw [← card_interedges_erase G S hx] at h
        push_cast at h
        rw [Finset.cast_card_erase_of_mem hx, mul_sub, mul_one]
        linarith
      obtain ⟨T, hT, hne, hdeg⟩ := ih x hx h'
      exact ⟨T, hT.trans (Finset.erase_subset x S), hne, hdeg⟩

/-- Across the whole graph the ordered interedge count is twice the undirected edge count. -/
theorem univ_interedges_card_eq [Fintype V] :
    #(G.interedges Finset.univ Finset.univ) = 2 * G.edgeFinset.card := by
  simpa only [← sum_filter_adj, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using
    G.sum_degrees_eq_twice_card_edges

end Erdos571.Regular
