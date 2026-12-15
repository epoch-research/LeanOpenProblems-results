import Submission.FourteenFinal

/-!
# Odd-order deletion for the exact sparse-half problem

Deleting any vertex from an odd-order graph preserves the floor-half size.
A sparse half of the induced graph transports back with the same number of
edges, and even satisfies the stronger bound for the smaller graph.  This
file does not import the problem specification.
-/

namespace Erdos128OddReduction

variable {V : Type} [Fintype V]

/-- The exact floor-half witness, including the original order-dependent bound. -/
def SparseFloorHalf (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
    50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

/-- The sparse-half assertion for every triangle-free graph of a fixed order. -/
def SparseFloorHalfAtOrder (n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    Fintype.card W = n → H.CliqueFree 3 → SparseFloorHalf H

omit [Fintype V] in
/-- Taking an induced graph commutes, at the level of edge counts, with
transport along an injective vertex map. -/
theorem induced_edge_ncard_image {W : Type} [Fintype W]
    (G : SimpleGraph V) (f : W ↪ V) (T : Set W) :
    (G.induce (f '' T)).edgeSet.ncard = ((G.comap f).induce T).edgeSet.ncard := by
  classical
  let t : Finset W := T.toFinset
  have h := Erdos128Fourteen.twiceEdges_map G f t
  rw [LargeIndependence.twiceEdges_eq_two_mul_induced,
    LargeIndependence.twiceEdges_eq_two_mul_induced] at h
  have himage : ((t.map f : Finset V) : Set V) = f '' T := by
    rw [Finset.coe_map, Set.coe_toFinset]
  have ht : (t : Set W) = T := Set.coe_toFinset T
  rw [himage, ht] at h
  omega

/-- Delete an arbitrary vertex of an odd-order triangle-free graph and
transport a sparse witness back.  The witness avoids the deleted vertex,
has the original floor-half cardinality, and retains the stronger bound
`(n - 1)^2 / 50` from the smaller graph. -/
theorem sparse_half_avoiding_vertex_of_odd (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hodd : Odd (Fintype.card V)) (v : V)
    (hprev : SparseFloorHalfAtOrder (Fintype.card V - 1)) :
    ∃ S : Set V, v ∉ S ∧ S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ (Fintype.card V - 1) ^ 2 := by
  classical
  let W : Set V := {v}ᶜ
  let J : SimpleGraph W := G.induce W
  have hW : Fintype.card W = Fintype.card V - 1 := by
    dsimp [W]
    rw [Fintype.card_compl_set]
    simp
  have hJ : J.CliqueFree 3 := by
    exact (G.cliqueFree_induce_iff W 3).mpr hfree.cliqueFreeOn
  obtain ⟨T, hTcard, hTedge⟩ := hprev W J hW hJ
  let f : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨f '' T, ?_, ?_, ?_⟩
  · rintro ⟨x, _, hxv⟩
    have hx : (x : V) ≠ v := x.property
    exact hx hxv
  · rw [Set.ncard_image_of_injective T f.injective, hTcard, hW]
    have hmod := Nat.odd_iff.mp hodd
    omega
  · have heq := induced_edge_ncard_image G f T
    change (G.induce (f '' T)).edgeSet.ncard = (J.induce T).edgeSet.ncard at heq
    rw [heq, ← hW]
    exact hTedge

/-- Odd order is automatically positive; therefore one can choose a vertex,
delete it, and weaken the smaller bound to `n^2 / 50`. -/
theorem exists_sparse_floor_half_of_odd_card (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hodd : Odd (Fintype.card V))
    (hprev : SparseFloorHalfAtOrder (Fintype.card V - 1)) :
    SparseFloorHalf G := by
  classical
  have hpos : 0 < Fintype.card V := by
    have hmod := Nat.odd_iff.mp hodd
    omega
  let v : V := Classical.choice (Fintype.card_pos_iff.mp hpos)
  obtain ⟨S, _, hS, he⟩ := sparse_half_avoiding_vertex_of_odd G hfree hodd v hprev
  exact ⟨S, hS, he.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)⟩

/-- At every odd order, the all-graphs sparse-half assertion follows from
its predecessor, including the case of order one. -/
theorem sparse_floor_half_at_odd_order (n : ℕ) (hodd : Odd n)
    (hprev : SparseFloorHalfAtOrder (n - 1)) : SparseFloorHalfAtOrder n := by
  intro W _ H hW hfree
  apply exists_sparse_floor_half_of_odd_card H hfree
  · simpa [hW] using hodd
  · simpa [hW] using hprev

/-- The established fourteen-vertex theorem, in fixed-order form. -/
theorem sparse_floor_half_at_fourteen : SparseFloorHalfAtOrder 14 := by
  intro W _ H hW hfree
  exact Erdos128FourteenFinal.exists_sparse_floor_half_of_card_eq_fourteen H hfree hW

/-- At order fifteen, seven vertices avoiding any prescribed vertex span at
most three edges.  This is stronger than the order-fifteen bound of four. -/
theorem fifteen_vertices_seven_set_at_most_three_edges_avoiding (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 15) (v : V) :
    ∃ S : Set V, v ∉ S ∧ S.ncard = 7 ∧ (G.induce S).edgeSet.ncard ≤ 3 := by
  have hodd : Odd (Fintype.card V) := by rw [hV]; norm_num
  have hprev : SparseFloorHalfAtOrder (Fintype.card V - 1) := by
    simpa [hV] using sparse_floor_half_at_fourteen
  obtain ⟨S, hv, hS, he⟩ := sparse_half_avoiding_vertex_of_odd G hfree hodd v hprev
  refine ⟨S, hv, ?_, ?_⟩
  · simpa [hV] using hS
  · rw [hV] at he
    norm_num at he
    omega

/-- Every triangle-free graph on fifteen vertices has a seven-vertex
induced subgraph with at most three edges. -/
theorem fifteen_vertices_seven_set_at_most_three_edges (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 15) :
    ∃ S : Set V, S.ncard = 7 ∧ (G.induce S).edgeSet.ncard ≤ 3 := by
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨S, _, hS, he⟩ :=
    fifteen_vertices_seven_set_at_most_three_edges_avoiding G hfree hV v
  exact ⟨S, hS, he⟩

/-- Every triangle-free graph on at most fifteen vertices has an exact
floor-half witness satisfying the original `n^2 / 50` edge bound. -/
theorem exists_sparse_floor_half_of_card_le_fifteen (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V ≤ 15) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_cases hsmall : Fintype.card V ≤ 14
  · exact Erdos128FourteenFinal.exists_sparse_floor_half_of_card_le_fourteen G hfree hsmall
  · have hcard : Fintype.card V = 15 := by omega
    apply exists_sparse_floor_half_of_odd_card G hfree
    · rw [hcard]; norm_num
    · simpa [hcard] using sparse_floor_half_at_fourteen

/-- The exact floor-half statement holds for all graphs of order at most
fifteen: the density hypothesis forces a triangle. -/
theorem statement_for_card_le_fifteen (G : SimpleGraph V) (hV : Fintype.card V ≤ 15) :
    (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro hdense hfree
  obtain ⟨S, hS, he⟩ := exists_sparse_floor_half_of_card_le_fifteen G hfree hV
  have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
  have h := hdense S hsize
  omega

/-- In a finite graph, a sparse exact floor half is equivalent to failure of
the original dense-floor-half hypothesis. -/
theorem sparse_floor_half_iff_not_dense (G : SimpleGraph V) :
    SparseFloorHalf G ↔
      ¬ (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) := by
  constructor
  · rintro ⟨S, hS, he⟩ hdense
    have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
    have h := hdense S hsize
    omega
  · exact Erdos128SmallGraphs.sparse_floor_half_of_not_dense G

/-- The sparse-half reformulation agrees pointwise with the exact
floor-half density implication. -/
theorem sparse_floor_half_for_triangle_free_iff_statement (G : SimpleGraph V) :
    (G.CliqueFree 3 → SparseFloorHalf G) ↔
      ((∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3) := by
  constructor
  · intro hsparse hdense hfree
    exact (sparse_floor_half_iff_not_dense G).mp (hsparse hfree) hdense
  · intro hstatement hfree
    apply (sparse_floor_half_iff_not_dense G).mpr
    intro hdense
    exact hstatement hdense hfree

/-- The fixed-order sparse-half assertions for all orders are equivalent
to those for the even orders alone.  Order zero is included. -/
theorem sparse_floor_half_all_orders_iff_even :
    (∀ n : ℕ, SparseFloorHalfAtOrder n) ↔
      (∀ n : ℕ, Even n → SparseFloorHalfAtOrder n) := by
  constructor
  · intro hall n _
    exact hall n
  · intro heven n
    by_cases hn : Even n
    · exact heven n hn
    · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
      apply sparse_floor_half_at_odd_order n hodd
      apply heven (n - 1)
      apply Nat.even_iff.mpr
      have hmod := Nat.odd_iff.mp hodd
      omega

/-- Universally, it suffices to establish the exact sparse-half witness
for triangle-free graphs of even order. -/
theorem universal_sparse_floor_half_iff_even :
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      H.CliqueFree 3 → SparseFloorHalf H) ↔
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Even (Fintype.card W) → H.CliqueFree 3 → SparseFloorHalf H) := by
  constructor
  · intro hall W _ H _ hfree
    exact hall W H hfree
  · intro heven W _ H hfree
    have hevenOrders : ∀ n : ℕ, Even n → SparseFloorHalfAtOrder n := by
      intro n hn U _ K hU hK
      apply heven U K ?_ hK
      simpa [hU] using hn
    have hallOrders := sparse_floor_half_all_orders_iff_even.mpr hevenOrders
    exact hallOrders (Fintype.card W) W H rfl hfree

/-- The full original universal implication is equivalent to its restriction
to even-order graphs.  This is an equivalence, not a proof of the unrestricted
conjecture. -/
theorem universal_statement_iff_even :
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      (∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
        50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2) → ¬ H.CliqueFree 3) ↔
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W), Even (Fintype.card W) →
      (∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
        50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2) → ¬ H.CliqueFree 3) := by
  constructor
  · intro hall W _ H _
    exact hall W H
  · intro heven
    have hevenSparse : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
        Even (Fintype.card W) → H.CliqueFree 3 → SparseFloorHalf H := by
      intro W _ H hW
      exact (sparse_floor_half_for_triangle_free_iff_statement H).mpr (heven W H hW)
    have hallSparse := universal_sparse_floor_half_iff_even.mpr hevenSparse
    intro W _ H
    exact (sparse_floor_half_for_triangle_free_iff_statement H).mp (hallSparse W H)

end Erdos128OddReduction

#print axioms Erdos128OddReduction.induced_edge_ncard_image
#print axioms Erdos128OddReduction.sparse_half_avoiding_vertex_of_odd
#print axioms Erdos128OddReduction.exists_sparse_floor_half_of_odd_card
#print axioms Erdos128OddReduction.sparse_floor_half_at_odd_order
#print axioms Erdos128OddReduction.sparse_floor_half_at_fourteen
#print axioms Erdos128OddReduction.fifteen_vertices_seven_set_at_most_three_edges_avoiding
#print axioms Erdos128OddReduction.fifteen_vertices_seven_set_at_most_three_edges
#print axioms Erdos128OddReduction.exists_sparse_floor_half_of_card_le_fifteen
#print axioms Erdos128OddReduction.statement_for_card_le_fifteen
#print axioms Erdos128OddReduction.sparse_floor_half_iff_not_dense
#print axioms Erdos128OddReduction.sparse_floor_half_for_triangle_free_iff_statement
#print axioms Erdos128OddReduction.sparse_floor_half_all_orders_iff_even
#print axioms Erdos128OddReduction.universal_sparse_floor_half_iff_even
#print axioms Erdos128OddReduction.universal_statement_iff_even
