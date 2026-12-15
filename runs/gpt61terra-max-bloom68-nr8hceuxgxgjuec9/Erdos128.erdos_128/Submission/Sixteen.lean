import Submission.OddReduction

/-!
# Structural analysis at order sixteen

At order sixteen, failure of the exact sparse-half assertion means that every
8-set spans at least six edges.  The proof works with that integral hypothesis.

* Every 7-set has at least three edges: otherwise its nine outside vertices
  have at least four neighbors apiece in it, and hence form an independent
  set.  The fourteen-vertex theorem gives a 7-set with exactly three edges.
  Its complement has at least eight edges, by eight-subset averaging, and
  its cross-degree is at least 27; thus the whole graph has at least 38 edges.
* Independence is at most six by `LargeIndependence`, hence so is every
  degree.  At a degree-six root, the nine strict nonneighbors split into
  independent sets of sizes four and five.  Density forces every vertex of
  the four-set to have three neighbors in the five-set; their traces on the
  root neighborhood then all coincide, giving an independent seven-set.
* Thus degrees are at most five, and the edge lower bound supplies a
  degree-five root.  Counting low and high traces on its independent
  five-neighborhood forces eight low vertices, three high vertices and two
  thin vertices.  The thin vertices have distinct unique trace points; each
  point supports at most two low vertices.  This caps low incidences at 13,
  contradicting the previously forced lower bound of 14.

The order-sixteen theorem and odd-order deletion yield the same assertion up
to order seventeen.  These are finite-order results only; no problem
specification is imported.
-/

namespace Erdos128Sixteen

open Finset
open scoped BigOperators
open LargeIndependence

variable {V : Type} [Fintype V]

/-- The exact integral negation of a sparse half at order sixteen. -/
def EightDense (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.card = 8 → 6 ≤ (G.induce (S : Set V)).edgeSet.ncard

/-- The original dense-half hypothesis implies the integral eight-set form. -/
theorem eightDense_of_floor_dense (G : SimpleGraph V) (hV : Fintype.card V = 16)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) : EightDense G := by
  intro S hS
  have h := hdense (S : Set V) (by rw [Set.ncard_coe_finset, hS, hV]; norm_num)
  rw [hV] at h
  norm_num at h
  omega

/-- Conversely, at order sixteen the integral hypothesis is exactly the
original dense-half condition, including sets larger than eight. -/
theorem floor_dense_of_eightDense (G : SimpleGraph V) (hV : Fintype.card V = 16)
    (hd : EightDense G) :
    ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2 := by
  classical
  intro S hs
  let T : Finset V := S.toFinset
  have hcard : 8 ≤ T.card := by
    have ht : T.card = S.ncard := by
      rw [← Set.ncard_coe_finset, show (T : Set V) = S from Set.coe_toFinset S]
    omega
  obtain ⟨U, hUT, hU⟩ := Finset.exists_subset_card_eq hcard
  have he := hd U hU
  have hm := Erdos128SmallGraphs.induced_edge_count_mono G U T hUT
  have hTS : (T : Set V) = S := Set.coe_toFinset S
  rw [hTS] at hm
  rw [hV]
  norm_num
  omega

/-- Every independent set in a putative sixteen-vertex counterexample has at
most six vertices. -/
theorem independent_card_le_six (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) : I.card ≤ 6 := by
  have h := Erdos128SmallGraphs.independent_set_bound_of_dense_triangle_free G hfree
    (floor_dense_of_eightDense G hV hd) I hi
  rw [hV] at h
  omega

open Classical in
/-- All degrees are at most six. -/
theorem degree_le_six (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G) (v : V) : G.degree v ≤ 6 := by
  have h := Erdos128SmallGraphs.degree_bound_of_dense_triangle_free G hfree
    (floor_dense_of_eightDense G hV hd) v
  rw [hV] at h
  omega

open Classical in
omit [Fintype V] in
/-- Inserting a vertex into a seven-set must create at least six edges. -/
theorem seven_insert_lower (G : SimpleGraph V) (hd : EightDense G)
    (S : Finset V) (hS : S.card = 7) (x : V) (hx : x ∉ S) :
    6 ≤ (G.induce (S : Set V)).edgeSet.ncard + degreeIn G S x := by
  have hc : (insert x S).card = 8 := by rw [Finset.card_insert_of_notMem hx, hS]
  have hd8 := hd (insert x S) hc
  have he := twiceEdges_insert G S x hx
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced] at he
  omega

/-- Every seven-set spans at least three edges.  If one had at most two, its
nine outside vertices would all have at least four neighbors in it; they
would be independent by triangle-freeness, contradicting eight-density. -/
theorem seven_edges_at_least_three (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G)
    (S : Finset V) (hS : S.card = 7) :
    3 ≤ (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  by_contra hn
  let B : Finset V := Sᶜ
  have hB : B.card = 9 := by simp [B, Finset.card_compl, hV, hS]
  have hdeg (x : V) (hx : x ∈ B) : 4 ≤ degreeIn G S x := by
    have hxs : x ∉ S := by simpa [B] using hx
    have h := seven_insert_lower G hd S hS x hxs
    omega
  have hi : G.IsIndepSet (B : Set V) := by
    intro x hx y hy hxy hadj
    have h := degreeIn_add_le_of_adj G hfree S hadj
    have hx' := hdeg x hx
    have hy' := hdeg y hy
    omega
  obtain ⟨T, hTB, hT⟩ := Finset.exists_subset_card_eq (show 8 ≤ B.card by omega)
  have hiT : G.IsIndepSet (T : Set V) := Set.Pairwise.mono (by simpa using hTB) hi
  have hz := twiceEdges_eq_zero_of_indep G T hiT
  rw [twiceEdges_eq_two_mul_induced] at hz
  have h := hd T hT
  omega

omit [Fintype V] in
/-- At every order, density of all eight-sets implies the exact average bound
for the edges in any chosen induced subgraph of at least eight vertices. -/
theorem induced_eight_average_lower (G : SimpleGraph V) (hd : EightDense G)
    (W : Finset V) (hW : 8 ≤ W.card) :
    6 * W.card.choose 2 ≤ 28 * (G.induce (W : Set V)).edgeSet.ncard := by
  classical
  let J := G.induce (W : Set V)
  have hWtype : Fintype.card (W : Set V) = W.card := by simp
  obtain ⟨s, hs, havg⟩ := Erdos128LowDensity.exists_induced_edges_le_average J
    (k := 8) (by omega)
  let f : (W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let T := s.map f
  have hT : T.card = 8 := by simp [T, hs]
  have hEq : (G.induce (T : Set V)).edgeSet.ncard =
      (J.induce (s : Set (W : Set V))).edgeSet.ncard := by
    have h := Erdos128Fourteen.twiceEdges_map G f s
    change twiceEdges G T = twiceEdges J s at h
    rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced] at h
    omega
  have h := hd T hT
  rw [hEq] at h
  rw [hWtype] at havg
  norm_num [Nat.choose] at havg
  have hm := Nat.mul_le_mul_left (W.card.choose 2) h
  nlinarith

omit [Fintype V] in
/-- Every nine-set in an eight-dense graph has at least eight edges. -/
theorem nine_edges_at_least_eight (G : SimpleGraph V) (hd : EightDense G)
    (W : Finset V) (hW : W.card = 9) :
    8 ≤ (G.induce (W : Set V)).edgeSet.ncard := by
  have h := induced_eight_average_lower G hd W (by omega)
  rw [hW] at h
  norm_num [Nat.choose] at h
  omega

omit [Fintype V] in
/-- The fourteen-vertex result provides a seven-set with at most three edges
inside every fourteen-vertex induced subgraph. -/
theorem seven_at_most_three_inside_fourteen (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (W : Finset V) (hW : W.card = 14) :
    ∃ S : Finset V, S ⊆ W ∧ S.card = 7 ∧
      (G.induce (S : Set V)).edgeSet.ncard ≤ 3 := by
  classical
  let J := G.induce (W : Set V)
  have hJfree : J.CliqueFree 3 := by
    exact (G.cliqueFree_induce_iff (W : Set V) 3).mpr hfree.cliqueFreeOn
  have hJcard : Fintype.card (W : Set V) = 14 := by simpa using hW
  obtain ⟨T, hT, hE⟩ :=
    Erdos128FourteenFinal.fourteen_vertices_seven_set_at_most_three_edges J hJfree hJcard
  let t : Finset (W : Set V) := T.toFinset
  let f : (W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset V := t.map f
  have hSc : S.card = 7 := by
    rw [show S.card = t.card by simp [S], ← Set.ncard_coe_finset,
      show (t : Set (W : Set V)) = T from Set.coe_toFinset T, hT]
  have hSW : S ⊆ W := by
    intro x hx
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hx
    exact x.property
  have heq : (G.induce (S : Set V)).edgeSet.ncard = (J.induce T).edgeSet.ncard := by
    have h := Erdos128Fourteen.twiceEdges_map G f t
    change twiceEdges G S = twiceEdges J t at h
    rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced] at h
    have ht : (t : Set (W : Set V)) = T := Set.coe_toFinset T
    rw [ht] at h
    omega
  exact ⟨S, hSW, hSc, by rw [heq]; exact hE⟩

/-- In a hypothetical counterexample a seven-set of exactly three edges exists,
and can be chosen inside any specified fourteen-set. -/
theorem seven_exactly_three_inside_fourteen (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 16) (hd : EightDense G)
    (W : Finset V) (hW : W.card = 14) :
    ∃ S : Finset V, S ⊆ W ∧ S.card = 7 ∧
      (G.induce (S : Set V)).edgeSet.ncard = 3 := by
  obtain ⟨S, hSW, hS, he⟩ := seven_at_most_three_inside_fourteen G hfree W hW
  have hlo := seven_edges_at_least_three G hfree hV hd S hS
  exact ⟨S, hSW, hS, by omega⟩

/-- The sparse-seven/complement decomposition forces at least 38 edges,
considerably stronger than the global eight-subset average. -/
theorem edges_at_least_thirty_eight (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 16) (hd : EightDense G) :
    38 ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨W, _, hW⟩ := Finset.exists_subset_card_eq
    (show 14 ≤ (Finset.univ : Finset V).card by simp [hV])
  obtain ⟨S, _, hS, hE⟩ := seven_exactly_three_inside_fourteen G hfree hV hd W hW
  let B : Finset V := Sᶜ
  have hB : B.card = 9 := by simp [B, Finset.card_compl, hV, hS]
  have hdis : Disjoint S B := by
    simpa [B] using (disjoint_compl_right : Disjoint S Sᶜ)
  have hu : S ∪ B = Finset.univ := by simp [B]
  have hdeg (x : V) (hx : x ∈ B) : 3 ≤ degreeIn G S x := by
    have hxS : x ∉ S := by simpa [B] using hx
    have h := seven_insert_lower G hd S hS x hxS
    omega
  have hcross : 27 ≤ pairCount G B S := by
    unfold pairCount
    have hsum := Finset.sum_le_sum hdeg
    simpa [hB] using hsum
  have hBe := nine_edges_at_least_eight G hd B hB
  have he := twiceEdges_union G S B hdis
  rw [hu, Erdos128Fourteen.twiceEdges_univ,
    twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced,
    pairCount_comm G S B] at he
  omega

/-- Thus every putative counterexample has between 38 and 48 edges. -/
theorem edge_interval (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G) :
    38 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 48 := by
  have hl := edges_at_least_thirty_eight G hfree hV hd
  have hu := Erdos128SmallGraphs.edge_upper_bound_of_dense_triangle_free G hfree
    (floor_dense_of_eightDense G hV hd)
  rw [hV] at hu
  norm_num at hu
  omega


open Classical in
/-- An independent set of size six forces every outside vertex to have at
least three neighbors in it. -/
theorem independent_six_outside_degree (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 16) (hd : EightDense G)
    (A : Finset V) (hA : A.card = 6) (hi : G.IsIndepSet (A : Set V))
    (x : V) (hx : x ∉ A) : 3 ≤ degreeIn G A x := by
  have hc : (insert x A).card = 7 := by rw [Finset.card_insert_of_notMem hx, hA]
  have h7 := seven_edges_at_least_three G hfree hV hd (insert x A) hc
  have he := twiceEdges_insert G A x hx
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_zero_of_indep G A hi] at he
  omega

omit [Fintype V] in
/-- When an edge's two traces fill a vertex set, the traces are complementary.
This works for an arbitrary trace set, not just an independent one. -/
theorem complementary_traces_of_adj (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (A : Finset V) {x y : V} (hxy : G.Adj x y)
    (hsum : degreeIn G A x + degreeIn G A y = A.card) :
    ∀ a ∈ A, (G.Adj x a ↔ ¬ G.Adj y a) := by
  classical
  let P := A.filter (G.Adj x)
  let Q := A.filter (G.Adj y)
  have hdis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro a haP haQ
    have hxa : G.Adj x a := (Finset.mem_filter.mp haP).2
    have hya : G.Adj y a := (Finset.mem_filter.mp haQ).2
    exact (G.isIndepSet_neighborSet_of_triangleFree hfree a)
      hxa.symm hya.symm hxy.ne hxy
  have hsub : P ∪ Q ⊆ A := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc : (P ∪ Q).card = A.card := by
    rw [Finset.card_union_of_disjoint hdis]
    exact hsum
  have heq : P ∪ Q = A := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro a ha
  have haunion : a ∈ P ∪ Q := by rw [heq]; exact ha
  simp only [Finset.mem_union, P, Q, Finset.mem_filter, ha, true_and] at haunion
  constructor
  · intro hxa hya
    exact (G.isIndepSet_neighborSet_of_triangleFree hfree a)
      hxa.symm hya.symm hxy.ne hxy
  · intro hnot
    rcases haunion with hxa | hya
    · exact hxa
    · exact (hnot hya).elim

open Classical in
omit [Fintype V] in
/-- If a vertex has no neighbors in a seven-set, that seven-set has at least
six edges. -/
theorem seven_non_neighbors_at_least_six (G : SimpleGraph V) (hd : EightDense G)
    (S : Finset V) (hS : S.card = 7) (v : V) (hv : v ∉ S)
    (hno : ∀ x ∈ S, ¬ G.Adj v x) :
    6 ≤ (G.induce (S : Set V)).edgeSet.ncard := by
  have hdg : degreeIn G S v = 0 := by
    unfold degreeIn
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx h
    exact hno x hx h
  have h := seven_insert_lower G hd S hS v hv
  omega

open Classical in
omit [Fintype V] in
/-- The two sides of an independent bipartition have the stated edge
count after adding two vertices from the first side to the second. -/
theorem bipartite_seven_edges (G : SimpleGraph V) (P Q : Finset V)
    (hPQ : Disjoint P Q) (hP : G.IsIndepSet (P : Set V))
    (hQ : G.IsIndepSet (Q : Set V))
    {x y : V} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    (G.induce ((insert x (insert y Q) : Finset V) : Set V)).edgeSet.ncard =
      degreeIn G Q x + degreeIn G Q y := by
  have hxQ : x ∉ Q := fun h => Finset.disjoint_left.mp hPQ hx h
  have hyQ : y ∉ Q := fun h => Finset.disjoint_left.mp hPQ hy h
  have hxy0 : ¬ G.Adj x y := hP hx hy hxy
  have hxins : x ∉ insert y Q := by simp [hxy, hxQ]
  have he1 := twiceEdges_insert G Q y hyQ
  have he2 := twiceEdges_insert G (insert y Q) x hxins
  rw [twiceEdges_eq_zero_of_indep G Q hQ, twiceEdges_eq_two_mul_induced] at he1
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced] at he2
  rw [degreeIn_insert G Q y x hyQ, if_neg hxy0] at he2
  omega


open Classical in
/-- The key six-neighborhood obstruction.  A four-versus-five independent
bipartition of strict nonneighbors would force all four vertices on the
smaller side to have the same three-trace on the six-set.  Those four and
the three vertices missed by that trace are independent. -/
theorem four_five_remainder_impossible (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G)
    (A W P Q : Finset V) (hA : A.card = 6) (hAi : G.IsIndepSet (A : Set V))
    (hAW : Disjoint A W) (hPW : P ⊆ W) (hQW : Q ⊆ W)
    (hP : P.card = 4) (hQ : Q.card = 5) (hPQ : Disjoint P Q)
    (hPi : G.IsIndepSet (P : Set V)) (hQi : G.IsIndepSet (Q : Set V))
    (hdeg : ∀ x, G.degree x ≤ 6)
    (hseven : ∀ S : Finset V, S ⊆ W → S.card = 7 →
      6 ≤ (G.induce (S : Set V)).edgeSet.ncard) : False := by
  classical
  have hlow (x : V) (hx : x ∈ W) : 3 ≤ degreeIn G A x := by
    have hxA : x ∉ A := fun h => Finset.disjoint_left.mp hAW h hx
    exact independent_six_outside_degree G hfree hV hd A hA hAi x hxA
  have hWdeg (x : V) (hx : x ∈ W) : degreeIn G W x ≤ 3 := by
    have hs := degreeIn_union G A W x hAW
    have hu := Erdos128SmallGraphs.degreeIn_le_degree G (A ∪ W) x
    have h := hlow x hx
    have hg := hdeg x
    omega
  have hQle (x : V) (hx : x ∈ P) : degreeIn G Q x ≤ 3 := by
    have hsub : Q.filter (G.Adj x) ⊆ W.filter (G.Adj x) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨hQW (Finset.mem_filter.mp hy).1,
        (Finset.mem_filter.mp hy).2⟩
    have h := Finset.card_le_card hsub
    have hw := hWdeg x (hPW hx)
    change degreeIn G Q x ≤ degreeIn G W x at h
    omega
  have hQexact (x : V) (hx : x ∈ P) : degreeIn G Q x = 3 := by
    have herase : 0 < (P.erase x).card := by
      rw [Finset.card_erase_of_mem hx, hP]
      norm_num
    obtain ⟨y, hy'⟩ := Finset.card_pos.mp herase
    have hy : y ∈ P := (Finset.mem_erase.mp hy').2
    have hxy : x ≠ y := fun he => (Finset.mem_erase.mp hy').1 he.symm
    have hxQ : x ∉ Q := fun h => Finset.disjoint_left.mp hPQ hx h
    have hyQ : y ∉ Q := fun h => Finset.disjoint_left.mp hPQ hy h
    have hxins : x ∉ insert y Q := by simp [hxy, hxQ]
    let S := insert x (insert y Q)
    have hS : S.card = 7 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem hxins, Finset.card_insert_of_notMem hyQ, hQ]
    have hSW : S ⊆ W := by
      intro z hz
      simp only [S, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact hPW hx
      · exact hPW hy
      · exact hQW hz
    have he := hseven S hSW hS
    rw [bipartite_seven_edges G P Q hPQ hPi hQi hx hy hxy] at he
    have hxle := hQle x hx
    have hyle := hQle y hy
    omega
  have hsame (x y : V) (hx : x ∈ P) (hy : y ∈ P) :
      ∀ a ∈ A, (G.Adj x a ↔ G.Adj y a) := by
    let Nx := Q.filter (G.Adj x)
    let Ny := Q.filter (G.Adj y)
    have hNx : Nx.card = 3 := hQexact x hx
    have hNy : Ny.card = 3 := hQexact y hy
    have hinter : ¬ Disjoint Nx Ny := by
      intro hdj
      have hsub : Nx ∪ Ny ⊆ Q := Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdj, hNx, hNy, hQ] at hc
      omega
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hinter
    have hzQ : z ∈ Q := (Finset.mem_filter.mp hz1).1
    have hxz : G.Adj x z := (Finset.mem_filter.mp hz1).2
    have hyz : G.Adj y z := (Finset.mem_filter.mp hz2).2
    have hxlow := hlow x (hPW hx)
    have hylow := hlow y (hPW hy)
    have hzlow := hlow z (hQW hzQ)
    have hsx := degreeIn_add_le_of_adj G hfree A hxz
    have hsy := degreeIn_add_le_of_adj G hfree A hyz
    have hsumx : degreeIn G A x + degreeIn G A z = A.card := by omega
    have hsumy : degreeIn G A y + degreeIn G A z = A.card := by omega
    have hcx := complementary_traces_of_adj G hfree A hxz hsumx
    have hcy := complementary_traces_of_adj G hfree A hyz hsumy
    intro a ha
    exact (hcx a ha).trans (hcy a ha).symm
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hP]; norm_num)
  have hdx : degreeIn G A x = 3 := by
    have hpos : 0 < (Q.filter (G.Adj x)).card := by
      change 0 < degreeIn G Q x
      rw [hQexact x hx]
      norm_num
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hzQ := (Finset.mem_filter.mp hz).1
    have hxz := (Finset.mem_filter.mp hz).2
    have h1 := hlow x (hPW hx)
    have h2 := hlow z (hQW hzQ)
    have h3 := degreeIn_add_le_of_adj G hfree A hxz
    omega
  let T := A.filter (G.Adj x)
  let C := A \ T
  have hT : T.card = 3 := hdx
  have hC : C.card = 3 := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hA, hT]
  have hCi : G.IsIndepSet (C : Set V) :=
    Set.Pairwise.mono (by simp [C]) hAi
  have hCP : Disjoint C P := by
    apply Finset.disjoint_left.mpr
    intro z hzC hzP
    exact Finset.disjoint_left.mp hAW ((Finset.mem_sdiff.mp hzC).1) (hPW hzP)
  have hno : ∀ a ∈ C, ∀ y ∈ P, ¬ G.Adj a y := by
    intro a ha y hy hay
    have haA := (Finset.mem_sdiff.mp ha).1
    have haT := (Finset.mem_sdiff.mp ha).2
    have hxa : G.Adj x a := (hsame y x hy hx a haA).mp hay.symm
    exact haT (Finset.mem_filter.mpr ⟨haA, hxa⟩)
  have hind : G.IsIndepSet ((C ∪ P : Finset V) : Set V) :=
    Erdos128FourteenFinal.indep_union C P hCi hPi hno
  have hc : (C ∪ P).card = 7 := by rw [Finset.card_union_of_disjoint hCP, hC, hP]
  have hb := independent_card_le_six G hfree hV hd (C ∪ P) hind
  omega


open Classical in
/-- A sixteen-vertex triangle-free eight-dense graph has no vertex of
degree six.  The strict nonneighbors of such a vertex split into independent
parts of sizes four and five, and the preceding trace obstruction applies. -/
theorem no_degree_six (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G)
    (v : V) (hv : G.degree v = 6) : False := by
  classical
  let A := G.neighborFinset v
  let W : Finset V := (insert v A)ᶜ
  have hA : A.card = 6 := by simp [A, hv]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hvA : v ∉ A := by simp [A]
  have hW : W.card = 9 := by
    change ((insert v A)ᶜ).card = 9
    rw [Finset.card_compl, Finset.card_insert_of_notMem hvA, hA, hV]
  have hvW : v ∉ W := by simp [W]
  have hAW : Disjoint A W := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxW
    have hxnot : x ∉ insert v A := by simpa [W] using hxW
    exact hxnot (Finset.mem_insert_of_mem hxA)
  have hnon (x : V) (hx : x ∈ W) : ¬ G.Adj v x := by
    have hxnot : x ∉ insert v A := by simpa [W] using hx
    intro h
    exact hxnot (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr h))
  have hlow (x : V) (hx : x ∈ W) : 3 ≤ degreeIn G A x := by
    have hxA : x ∉ A := fun h => Finset.disjoint_left.mp hAW h hx
    exact independent_six_outside_degree G hfree hV hd A hA hAi x hxA
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hA]; norm_num)
  let P := W.filter (G.Adj a)
  let Q := W.filter (fun x => ¬ G.Adj a x)
  have hPW : P ⊆ W := Finset.filter_subset _ _
  have hQW : Q ⊆ W := Finset.filter_subset _ _
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxQ
    exact (Finset.mem_filter.mp hxQ).2 (Finset.mem_filter.mp hxP).2
  have hu : P ∪ Q = W := by
    ext x
    simp [P, Q]
    tauto
  have hc : P.card + Q.card = 9 := by
    have h := Finset.card_union_of_disjoint hPQ
    rw [hu, hW] at h
    omega
  have hPi : G.IsIndepSet (P : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree a)
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hQi : G.IsIndepSet (Q : Set V) := by
    intro x hx y hy hxy hadj
    have hxW := hQW hx
    have hyW := hQW hy
    have hxlo := hlow x hxW
    have hylo := hlow y hyW
    have hsum := degreeIn_add_le_of_adj G hfree A hadj
    have heq : degreeIn G A x + degreeIn G A y = A.card := by omega
    have hcomp := complementary_traces_of_adj G hfree A hadj heq a ha
    have hxno : ¬ G.Adj x a := fun h => (Finset.mem_filter.mp hx).2 h.symm
    have hyno : ¬ G.Adj y a := fun h => (Finset.mem_filter.mp hy).2 h.symm
    exact hxno (hcomp.mpr hyno)
  have hPbound : P.card ≤ 5 := by
    have hvP : v ∉ P := fun hvP => hvW (hPW hvP)
    have hi := Erdos128SmallGraphs.indep_insert_of_no_neighbors G P v hPi
      (fun x hx => hnon x (hPW hx))
    have h := independent_card_le_six G hfree hV hd (insert v P) hi
    rw [Finset.card_insert_of_notMem hvP] at h
    omega
  have hQbound : Q.card ≤ 5 := by
    have hvQ : v ∉ Q := fun hvQ => hvW (hQW hvQ)
    have hi := Erdos128SmallGraphs.indep_insert_of_no_neighbors G Q v hQi
      (fun x hx => hnon x (hQW hx))
    have h := independent_card_le_six G hfree hV hd (insert v Q) hi
    rw [Finset.card_insert_of_notMem hvQ] at h
    omega
  have hseven (S : Finset V) (hSW : S ⊆ W) (hS : S.card = 7) :
      6 ≤ (G.induce (S : Set V)).edgeSet.ncard := by
    have hvS : v ∉ S := fun h => hvW (hSW h)
    exact seven_non_neighbors_at_least_six G hd S hS v hvS
      (fun x hx => hnon x (hSW hx))
  have hdeg (x : V) : G.degree x ≤ 6 := degree_le_six G hfree hV hd x
  by_cases hp : P.card = 4
  · have hq : Q.card = 5 := by omega
    exact four_five_remainder_impossible G hfree hV hd A W P Q hA hAi hAW
      hPW hQW hp hq hPQ hPi hQi hdeg hseven
  · have hp' : P.card = 5 := by omega
    have hq' : Q.card = 4 := by omega
    exact four_five_remainder_impossible G hfree hV hd A W Q P hA hAi hAW
      hQW hPW hq' hp' hPQ.symm hQi hPi hdeg hseven

open Classical in
/-- Consequently the degree of every vertex is at most five. -/
theorem degree_le_five (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G) (v : V) : G.degree v ≤ 5 := by
  have h := degree_le_six G hfree hV hd v
  by_contra hn
  have heq : G.degree v = 6 := by omega
  exact no_degree_six G hfree hV hd v heq

/-- A hypothetical counterexample is restricted to 38, 39, or 40 edges. -/
theorem edge_interval_thirty_eight_forty (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 16) (hd : EightDense G) :
    38 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 40 := by
  classical
  have hl := edges_at_least_thirty_eight G hfree hV hd
  have hsum : (∑ v : V, G.degree v) ≤ 16 * 5 := by
    calc
      _ ≤ ∑ _v : V, 5 := Finset.sum_le_sum (fun v _ => degree_le_five G hfree hV hd v)
      _ = _ := by simp [hV]
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h := G.sum_degrees_eq_twice_card_edges
  rw [he] at h
  constructor <;> omega


open Classical in
/-- For an independent five-set, any two outside vertices contribute at
least three edges in total. -/
theorem two_outside_trace_lower (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G)
    (A : Finset V) (hA : A.card = 5) (hi : G.IsIndepSet (A : Set V))
    {x y : V} (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y) :
    3 ≤ degreeIn G A x + degreeIn G A y + (if G.Adj x y then 1 else 0) := by
  have hxins : x ∉ insert y A := by simp [hxy, hx]
  have hs : (insert x (insert y A)).card = 7 := by
    rw [Finset.card_insert_of_notMem hxins, Finset.card_insert_of_notMem hy, hA]
  have h7 := seven_edges_at_least_three G hfree hV hd (insert x (insert y A)) hs
  have he1 := twiceEdges_insert G A y hy
  have he2 := twiceEdges_insert G (insert y A) x hxins
  rw [twiceEdges_eq_zero_of_indep G A hi, twiceEdges_eq_two_mul_induced] at he1
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced,
    degreeIn_insert G A y x hy] at he2
  split_ifs at he2 ⊢ <;> omega

open Classical in
/-- When all degrees are at most five, an independent five-set with a full
outside trace is inclusion-maximal.  Otherwise inserting a nonneighbor gives
an independent six-set: its ten outside vertices each have at least three
neighbors, while the full-trace vertex has at least five.  This exceeds the
30 possible incidences at the six-set. -/
theorem positive_trace_of_five_root (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G)
    (A : Finset V) (hA : A.card = 5) (hi : G.IsIndepSet (A : Set V))
    (r : V) (hrA : r ∉ A) (hr : degreeIn G A r = 5)
    (x : V) (hx : x ∉ A) : 1 ≤ degreeIn G A x := by
  classical
  by_contra hn
  have hz : degreeIn G A x = 0 := by omega
  have hno : ∀ a ∈ A, ¬ G.Adj x a := by
    intro a ha hxa
    have hmem : a ∈ A.filter (G.Adj x) := Finset.mem_filter.mpr ⟨ha, hxa⟩
    have hp := Finset.card_pos.mpr ⟨a, hmem⟩
    change 0 < degreeIn G A x at hp
    omega
  let A' := insert x A
  have hA' : A'.card = 6 := by dsimp [A']; rw [Finset.card_insert_of_notMem hx, hA]
  have hi' : G.IsIndepSet (A' : Set V) :=
    Erdos128SmallGraphs.indep_insert_of_no_neighbors G A x hi hno
  have hrx : r ≠ x := by intro h; subst r; omega
  have hrA' : r ∉ A' := by simp [A', hrx, hrA]
  have hr' : 5 ≤ degreeIn G A' r := by
    dsimp [A']
    rw [degreeIn_insert G A x r hx, hr]
    split_ifs <;> omega
  let B : Finset V := A'ᶜ
  have hB : B.card = 10 := by
    change (A'ᶜ).card = 10
    rw [Finset.card_compl, hV, hA']
  have hrB : r ∈ B := by simpa [B] using hrA'
  have hpoint (y : V) (hy : y ∈ B) :
      3 + (if y = r then 2 else 0) ≤ degreeIn G A' y := by
    by_cases hyr : y = r
    · subst y
      simpa using hr'
    · have hyA : y ∉ A' := by simpa [B] using hy
      have hl := independent_six_outside_degree G hfree hV hd A' hA' hi' y hyA
      simpa [hyr] using hl
  have hlower : 32 ≤ pairCount G B A' := by
    unfold pairCount
    have h := Finset.sum_le_sum hpoint
    simpa [Finset.sum_add_distrib, hB, hrB] using h
  have hupper : pairCount G B A' ≤ 30 := by
    have hh := Erdos128SmallGraphs.pairCount_le_degree_sum G A' B
    calc
      _ ≤ ∑ y ∈ A', G.degree y := hh
      _ ≤ ∑ _y ∈ A', 5 := Finset.sum_le_sum (fun y _ => degree_le_five G hfree hV hd y)
      _ = 30 := by simp [hA']
  omega

open Classical in
/-- Any two thin outside vertices are adjacent. -/
theorem thin_vertices_adjacent (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G)
    (A : Finset V) (hA : A.card = 5) (hi : G.IsIndepSet (A : Set V))
    {x y : V} (hx : x ∈ Erdos128SmallGraphs.thinVertices G A)
    (hy : y ∈ Erdos128SmallGraphs.thinVertices G A) (hxy : x ≠ y) : G.Adj x y := by
  have hxp := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
  have hyp := (Erdos128SmallGraphs.mem_thinVertices G A y).mp hy
  have hl := two_outside_trace_lower G hfree hV hd A hA hi hxp.1 hyp.1 hxy
  by_contra h
  simp [h] at hl
  omega

/-- Triangle-freeness bounds the thin set by two, and if it has two vertices
those vertices are adjacent. -/
theorem thin_card_le_two (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G)
    (A : Finset V) (hA : A.card = 5) (hi : G.IsIndepSet (A : Set V)) :
    (Erdos128SmallGraphs.thinVertices G A).card ≤ 2 := by
  classical
  by_contra hn
  have h3 : 3 ≤ (Erdos128SmallGraphs.thinVertices G A).card := by omega
  obtain ⟨D, hDT, hD⟩ := Finset.exists_subset_card_eq h3
  have hc : G.IsClique (D : Set V) := by
    intro x hx y hy hxy
    exact thin_vertices_adjacent G hfree hV hd A hA hi (hDT hx) (hDT hy) hxy
  exact hfree D ⟨hc, hD⟩

open Classical in
omit [Fintype V] in
/-- Removing an adjacent point from the trace set removes exactly one
neighbor. -/
theorem degreeIn_erase_adj (G : SimpleGraph V) (A : Finset V)
    {a x : V} (ha : a ∈ A) (hax : G.Adj a x) :
    degreeIn G A x = 1 + degreeIn G (A.erase a) x := by
  have hx : a ∉ A.erase a := by simp
  have h := degreeIn_insert G (A.erase a) a x hx
  rw [show insert a (A.erase a) = A by simp [ha], if_pos hax.symm] at h
  exact h


open Classical in
/-- Swapping out `a` from an independent five-set and inserting low vertices
adjacent to `a`: the inserted vertices are independent and contribute at most
one edge apiece. -/
theorem low_swap_data (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (A D : Finset V) (hA : A.card = 5) (hi : G.IsIndepSet (A : Set V))
    (a : V) (ha : a ∈ A)
    (hD : D ⊆ (Erdos128Fourteen.lowVertices G A).filter (G.Adj a)) :
    (A.erase a).card = 4 ∧ Disjoint (A.erase a) D ∧
      (∀ x ∈ D, degreeIn G (A.erase a) x ≤ 1) ∧
      (G.induce (((A.erase a) ∪ D : Finset V) : Set V)).edgeSet.ncard =
        pairCount G D (A.erase a) := by
  classical
  let B := A.erase a
  have hB : B.card = 4 := by dsimp [B]; rw [Finset.card_erase_of_mem ha, hA]
  have hBi : G.IsIndepSet (B : Set V) := Set.Pairwise.mono (by simp [B]) hi
  have hDi : G.IsIndepSet (D : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree a)
    intro x hx
    exact (Finset.mem_filter.mp (hD hx)).2
  have hdis : Disjoint B D := by
    apply Finset.disjoint_left.mpr
    intro x hxB hxD
    have hout := (Erdos128Fourteen.mem_lowVertices G A x).mp (Finset.mem_filter.mp (hD hxD)).1
    exact hout.1 (Finset.mem_of_mem_erase hxB)
  have hbound (x : V) (hx : x ∈ D) : degreeIn G B x ≤ 1 := by
    have hl := (Erdos128Fourteen.mem_lowVertices G A x).mp (Finset.mem_filter.mp (hD hx)).1
    have hax := (Finset.mem_filter.mp (hD hx)).2
    have he := degreeIn_erase_adj G A ha hax
    change degreeIn G A x = 1 + degreeIn G B x at he
    omega
  have he := twiceEdges_union G B D hdis
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_zero_of_indep G B hBi,
    twiceEdges_eq_zero_of_indep G D hDi, pairCount_comm G B D] at he
  refine ⟨hB, hdis, hbound, ?_⟩
  change (G.induce ((B ∪ D : Finset V) : Set V)).edgeSet.ncard = pairCount G D B
  omega

open Classical in
/-- A point of an independent five-set has at most three low outside neighbors:
four would produce an eight-set with at most four edges. -/
theorem low_neighbors_at_most_three (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hd : EightDense G) (A : Finset V) (hA : A.card = 5)
    (hi : G.IsIndepSet (A : Set V)) (a : V) (ha : a ∈ A) :
    ((Erdos128Fourteen.lowVertices G A).filter (G.Adj a)).card ≤ 3 := by
  classical
  let R := (Erdos128Fourteen.lowVertices G A).filter (G.Adj a)
  by_contra hn
  change ¬ R.card ≤ 3 at hn
  have h4 : 4 ≤ R.card := by omega
  obtain ⟨D, hDR, hD⟩ := Finset.exists_subset_card_eq h4
  obtain ⟨hB, hdis, hpoint, heq⟩ := low_swap_data G hfree A D hA hi a ha hDR
  have hcross : pairCount G D (A.erase a) ≤ 4 := by
    unfold pairCount
    have h := Finset.sum_le_sum hpoint
    simpa [hD] using h
  have hs : ((A.erase a) ∪ D).card = 8 := by
    rw [Finset.card_union_of_disjoint hdis, hB, hD]
  have hd8 := hd ((A.erase a) ∪ D) hs
  rw [heq] at hd8
  omega

open Classical in
/-- If a point of the five-set is the unique trace of a thin vertex, it has
at most two low neighbors: three would give a seven-set with at most two
edges. -/
theorem low_neighbors_at_most_two_at_thin (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 16) (hd : EightDense G)
    (A : Finset V) (hA : A.card = 5) (hi : G.IsIndepSet (A : Set V))
    (a x : V) (ha : a ∈ A) (hx : x ∈ Erdos128SmallGraphs.thinVertices G A)
    (hax : G.Adj a x) :
    ((Erdos128Fourteen.lowVertices G A).filter (G.Adj a)).card ≤ 2 := by
  classical
  let R := (Erdos128Fourteen.lowVertices G A).filter (G.Adj a)
  have hxt := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
  have hxR : x ∈ R := by
    apply Finset.mem_filter.mpr
    exact ⟨(Erdos128Fourteen.mem_lowVertices G A x).mpr ⟨hxt.1, by omega⟩, hax⟩
  by_contra hn
  change ¬ R.card ≤ 2 at hn
  have hr : 3 ≤ R.card := by omega
  have h2 : 2 ≤ (R.erase x).card := by
    rw [Finset.card_erase_of_mem hxR]
    omega
  obtain ⟨D₀, hD₀R, hD₀⟩ := Finset.exists_subset_card_eq h2
  have hxD₀ : x ∉ D₀ := by
    intro hxD
    exact (Finset.mem_erase.mp (hD₀R hxD)).1 rfl
  let D := insert x D₀
  have hDR : D ⊆ R := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hxR
    · exact Finset.mem_of_mem_erase (hD₀R hy)
  have hD : D.card = 3 := by dsimp [D]; rw [Finset.card_insert_of_notMem hxD₀, hD₀]
  obtain ⟨hB, hdis, hpoint, heq⟩ := low_swap_data G hfree A D hA hi a ha hDR
  have hzero : degreeIn G (A.erase a) x = 0 := by
    have hh := degreeIn_erase_adj G A ha hax
    omega
  have hcross : pairCount G D (A.erase a) ≤ 2 := by
    unfold pairCount
    dsimp [D]
    rw [Finset.sum_insert hxD₀, hzero, zero_add]
    have hp (y : V) (hy : y ∈ D₀) : degreeIn G (A.erase a) y ≤ 1 :=
      hpoint y (Finset.mem_insert_of_mem hy)
    have hh := Finset.sum_le_sum hp
    simpa [hD₀] using hh
  have hs : ((A.erase a) ∪ D).card = 7 := by
    rw [Finset.card_union_of_disjoint hdis, hB, hD]
  have h7 := seven_edges_at_least_three G hfree hV hd ((A.erase a) ∪ D) hs
  rw [heq] at h7
  omega


open Classical in
/-- A degree-five root is also impossible.  Its five-neighborhood has eight
low and three high outside vertices.  The edge-incidence bounds force exactly
two thin vertices, which are adjacent and have distinct unique neighbors in
the five-set.  Those two exceptional points each support at most two low
vertices, improving the total low-incidence cap from 15 to 13, while the
same counting forces at least 14. -/
theorem no_degree_five (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G)
    (r : V) (hr : G.degree r = 5) : False := by
  classical
  let A := G.neighborFinset r
  let L := Erdos128Fourteen.lowVertices G A
  let H := LargeIndependence.highNeighbors G A
  let T := Erdos128SmallGraphs.thinVertices G A
  have hA : A.card = 5 := by simp [A, hr]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet r from SimpleGraph.coe_neighborFinset G r]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree r
  have hrA : r ∉ A := by simp [A]
  have hrtrace : degreeIn G A r = 5 := by
    unfold degreeIn
    have hf : A.filter (G.Adj r) = A := Finset.filter_eq_self.mpr
      (fun a ha => (G.mem_neighborFinset r a).mp ha)
    rw [hf, hA]
  have hrH : r ∈ H := (LargeIndependence.mem_highNeighbors G A r).mpr
    ⟨hrA, by rw [hA, hrtrace]; norm_num⟩
  have hLHdis : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro x hxL hxH
    have hl := (Erdos128Fourteen.mem_lowVertices G A x).mp hxL
    have hh := (LargeIndependence.mem_highNeighbors G A x).mp hxH
    rw [hA] at hh
    omega
  have hLH : L ∪ H = Aᶜ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_compl]
    constructor
    · rintro (hx | hx)
      · exact ((Erdos128Fourteen.mem_lowVertices G A x).mp hx).1
      · exact ((LargeIndependence.mem_highNeighbors G A x).mp hx).1
    · intro hx
      by_cases ht : degreeIn G A x ≤ 2
      · left
        exact (Erdos128Fourteen.mem_lowVertices G A x).mpr ⟨hx, ht⟩
      · right
        apply (LargeIndependence.mem_highNeighbors G A x).mpr
        refine ⟨hx, ?_⟩
        rw [hA]
        omega
  have hcards : L.card + H.card = 11 := by
    have hc := Finset.card_union_of_disjoint hLHdis
    rw [hLH, Finset.card_compl, hV, hA] at hc
    omega
  have hTsub : T ⊆ L := by
    intro x hx
    have ht := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
    exact (Erdos128Fourteen.mem_lowVertices G A x).mpr ⟨ht.1, by omega⟩
  have hTbound : T.card ≤ 2 := thin_card_le_two G hfree hV hd A hA hAi
  have hpos (x : V) (hx : x ∉ A) : 1 ≤ degreeIn G A x :=
    positive_trace_of_five_root G hfree hV hd A hA hAi r hrA hrtrace x hx
  have hlpoint (x : V) (hx : x ∈ L) :
      2 ≤ degreeIn G A x + (if x ∈ T then 1 else 0) := by
    have hlow := (Erdos128Fourteen.mem_lowVertices G A x).mp hx
    have hp := hpos x hlow.1
    by_cases ht : x ∈ T
    · simp [ht]; omega
    · have hdeg : 2 ≤ degreeIn G A x := by
        by_contra hn
        exact ht ((Erdos128SmallGraphs.mem_thinVertices G A x).mpr ⟨hlow.1, by omega⟩)
      simp [ht]; omega
  have hTsum : (∑ x ∈ L, if x ∈ T then (1 : ℕ) else 0) = T.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTsub]
    simp
  have hlowcount : 2 * L.card ≤ pairCount G L A + T.card := by
    have hs := Finset.sum_le_sum hlpoint
    simpa [Finset.sum_add_distrib, pairCount, hTsum, Nat.mul_comm] using hs
  have hhpoint (x : V) (hx : x ∈ H) :
      3 + (if x = r then 2 else 0) ≤ degreeIn G A x := by
    by_cases hxr : x = r
    · subst x
      simp [hrtrace]
    · have hh := (LargeIndependence.mem_highNeighbors G A x).mp hx
      rw [hA] at hh
      simp [hxr]
      omega
  have hhighcount : 3 * H.card + 2 ≤ pairCount G H A := by
    have hs := Finset.sum_le_sum hhpoint
    simpa [pairCount, Finset.sum_add_distrib, hrH, Nat.mul_comm] using hs
  have hcrossupper : pairCount G L A + pairCount G H A ≤ 25 := by
    have hp := pairCount_union_left G L H A hLHdis
    rw [hLH] at hp
    have hcap := Erdos128SmallGraphs.pairCount_le_degree_sum G A (Aᶜ)
    have hsum : (∑ x ∈ A, G.degree x) ≤ 25 := by
      calc
        _ ≤ ∑ _x ∈ A, 5 := Finset.sum_le_sum (fun x _ => degree_le_five G hfree hV hd x)
        _ = 25 := by simp [hA]
    omega
  have hlowcap : pairCount G L A ≤ 15 := by
    rw [pairCount_comm G L A]
    unfold pairCount
    have hp (a : V) (ha : a ∈ A) : degreeIn G L a ≤ 3 := by
      exact low_neighbors_at_most_three G hfree hd A hA hAi a ha
    have hs := Finset.sum_le_sum hp
    simpa [hA] using hs
  have hTtwo : T.card = 2 := by omega
  have hLfourteen : 14 ≤ pairCount G L A := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hxdata := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
  have hydata := (Erdos128SmallGraphs.mem_thinVertices G A y).mp hy
  have hdx : degreeIn G A x = 1 := by have := hpos x hxdata.1; omega
  have hdy : degreeIn G A y = 1 := by have := hpos y hydata.1; omega
  have hxyadj : G.Adj x y := thin_vertices_adjacent G hfree hV hd A hA hAi hx hy hxy
  have hxfilter : 0 < (A.filter (G.Adj x)).card := by
    change 0 < degreeIn G A x
    omega
  have hyfilter : 0 < (A.filter (G.Adj y)).card := by
    change 0 < degreeIn G A y
    omega
  obtain ⟨a, hax⟩ := Finset.card_pos.mp hxfilter
  obtain ⟨b, hby⟩ := Finset.card_pos.mp hyfilter
  have haA := (Finset.mem_filter.mp hax).1
  have hbA := (Finset.mem_filter.mp hby).1
  have hxa := (Finset.mem_filter.mp hax).2
  have hyb := (Finset.mem_filter.mp hby).2
  have hab : a ≠ b := by
    intro he
    subst b
    exact (G.isIndepSet_neighborSet_of_triangleFree hfree a)
      hxa.symm hyb.symm hxy hxyadj
  have hca : degreeIn G L a ≤ 2 :=
    low_neighbors_at_most_two_at_thin G hfree hV hd A hA hAi a x haA hx hxa.symm
  have hcb : degreeIn G L b ≤ 2 :=
    low_neighbors_at_most_two_at_thin G hfree hV hd A hA hAi b y hbA hy hyb.symm
  have hpoint (z : V) (hz : z ∈ A) :
      degreeIn G L z + (if z = a then 1 else 0) + (if z = b then 1 else 0) ≤ 3 := by
    have hgen : degreeIn G L z ≤ 3 :=
      low_neighbors_at_most_three G hfree hd A hA hAi z hz
    by_cases hza : z = a
    · subst z
      simp [hab]
      omega
    · by_cases hzb : z = b
      · subst z
        simp [Ne.symm hab]
        omega
      · simp [hza, hzb]
        omega
  have hlast : pairCount G A L + 2 ≤ 15 := by
    have hs := Finset.sum_le_sum hpoint
    simp only [Finset.sum_add_distrib] at hs
    have hsa : (∑ z ∈ A, if z = a then (1 : ℕ) else 0) = 1 := by simp [haA]
    have hsb : (∑ z ∈ A, if z = b then (1 : ℕ) else 0) = 1 := by simp [hbA]
    have hsc : (∑ _z ∈ A, (3 : ℕ)) = 15 := by simp [hA]
    rw [hsa, hsb, hsc] at hs
    change pairCount G A L + 1 + 1 ≤ 15 at hs
    omega
  rw [pairCount_comm G L A] at hLfourteen
  omega

open Classical in
/-- A hypothetical counterexample must have a degree-five vertex. -/
theorem exists_degree_five (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) (hd : EightDense G) :
    ∃ v : V, G.degree v = 5 := by
  classical
  by_contra hn
  have hdeg (v : V) : G.degree v ≤ 4 := by
    have hh := degree_le_five G hfree hV hd v
    have hv : G.degree v ≠ 5 := fun h => hn ⟨v, h⟩
    omega
  have hsum : (∑ v : V, G.degree v) ≤ 64 := by
    calc
      _ ≤ ∑ _v : V, 4 := Finset.sum_le_sum (fun v _ => hdeg v)
      _ = 64 := by simp [hV]
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [he] at hs
  have hm := edges_at_least_thirty_eight G hfree hV hd
  omega

/-- There is no triangle-free eight-dense graph on sixteen vertices. -/
theorem not_eightDense (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 16) : ¬ EightDense G := by
  intro hd
  obtain ⟨r, hr⟩ := exists_degree_five G hfree hV hd
  exact no_degree_five G hfree hV hd r hr

/-- In the original floor-half formulation, a triangle-free graph of order
sixteen cannot satisfy the dense-half hypothesis. -/
theorem not_floor_dense_of_card_eq_sixteen (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 16) :
    ¬ (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) := by
  intro hdense
  exact not_eightDense G hfree hV (eightDense_of_floor_dense G hV hdense)

/-- Every sixteen-vertex triangle-free graph has eight vertices spanning at
most five edges; this is exactly the required `n²/50` bound. -/
theorem sixteen_vertices_eight_set_at_most_five_edges (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 16) :
    ∃ S : Set V, S.ncard = 8 ∧ (G.induce S).edgeSet.ncard ≤ 5 := by
  classical
  have hn := not_eightDense G hfree hV
  unfold EightDense at hn
  push Not at hn
  obtain ⟨S, hS, hE⟩ := hn
  exact ⟨(S : Set V), by simpa using hS, by omega⟩

/-- The exact sparse-floor-half assertion for order sixteen. -/
theorem exists_sparse_floor_half_of_card_eq_sixteen (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 16) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hS, hE⟩ := sixteen_vertices_eight_set_at_most_five_edges G hfree hV
  refine ⟨S, by simpa [hV] using hS, ?_⟩
  rw [hV]
  norm_num
  omega


/-- Fixed-order form, for use with the established odd-order deletion lemma. -/
theorem sparse_floor_half_at_sixteen : Erdos128OddReduction.SparseFloorHalfAtOrder 16 := by
  intro W _ H hW hfree
  exact exists_sparse_floor_half_of_card_eq_sixteen H hfree hW

/-- At order seventeen, a sparse eight-set can be chosen avoiding any
prescribed vertex.  It retains the five-edge bound of the sixteen-vertex
predecessor. -/
theorem seventeen_vertices_eight_set_at_most_five_edges_avoiding (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 17) (v : V) :
    ∃ S : Set V, v ∉ S ∧ S.ncard = 8 ∧ (G.induce S).edgeSet.ncard ≤ 5 := by
  have hodd : Odd (Fintype.card V) := by rw [hV]; norm_num
  have hprev : Erdos128OddReduction.SparseFloorHalfAtOrder (Fintype.card V - 1) := by
    simpa [hV] using sparse_floor_half_at_sixteen
  obtain ⟨S, hv, hS, he⟩ :=
    Erdos128OddReduction.sparse_half_avoiding_vertex_of_odd G hfree hodd v hprev
  refine ⟨S, hv, ?_, ?_⟩
  · simpa [hV] using hS
  · rw [hV] at he
    norm_num at he
    omega

/-- The exact sparse-floor-half assertion for every graph of order at most
seventeen.  This is a bounded-order result, not the general conjecture. -/
theorem exists_sparse_floor_half_of_card_le_seventeen (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V ≤ 17) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_cases hsmall : Fintype.card V ≤ 15
  · exact Erdos128OddReduction.exists_sparse_floor_half_of_card_le_fifteen G hfree hsmall
  · by_cases h16 : Fintype.card V = 16
    · exact exists_sparse_floor_half_of_card_eq_sixteen G hfree h16
    · have h17 : Fintype.card V = 17 := by omega
      have hpos : 0 < Fintype.card V := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      obtain ⟨S, _, hS, he⟩ :=
        seventeen_vertices_eight_set_at_most_five_edges_avoiding G hfree h17 v
      refine ⟨S, by simpa [h17] using hS, ?_⟩
      rw [h17]
      norm_num
      omega

/-- Bounded-order version of the original dense-half implication. -/
theorem statement_for_card_le_seventeen (G : SimpleGraph V) (hV : Fintype.card V ≤ 17) :
    (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro hdense hfree
  obtain ⟨S, hS, he⟩ := exists_sparse_floor_half_of_card_le_seventeen G hfree hV
  have hs : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
  have hh := hdense S hs
  omega

end Erdos128Sixteen

#print axioms Erdos128Sixteen.no_degree_six
#print axioms Erdos128Sixteen.no_degree_five
#print axioms Erdos128Sixteen.not_floor_dense_of_card_eq_sixteen
#print axioms Erdos128Sixteen.sixteen_vertices_eight_set_at_most_five_edges
#print axioms Erdos128Sixteen.exists_sparse_floor_half_of_card_eq_sixteen
#print axioms Erdos128Sixteen.seventeen_vertices_eight_set_at_most_five_edges_avoiding
#print axioms Erdos128Sixteen.exists_sparse_floor_half_of_card_le_seventeen
#print axioms Erdos128Sixteen.statement_for_card_le_seventeen
