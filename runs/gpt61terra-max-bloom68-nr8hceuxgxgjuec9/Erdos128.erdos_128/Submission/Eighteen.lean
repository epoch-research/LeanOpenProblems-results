import Submission.Sixteen

/-!
# Structural results at order eighteen

We work with the exact integral form of a putative counterexample: every
nine vertices span at least seven edges.  These are bounded-order lemmas;
no conjecture specification is imported.
-/

namespace Erdos128Eighteen

open Finset LargeIndependence
open scoped BigOperators

variable {V : Type} [Fintype V]

/-- The exact integral negation of the desired nine-vertex witness. -/
def NineDense (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.card = 9 → 7 ≤ (G.induce (S : Set V)).edgeSet.ncard

/-- The dense-half hypothesis implies the integral nine-set condition. -/
theorem nineDense_of_floor_dense (G : SimpleGraph V) (hV : Fintype.card V = 18)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) : NineDense G := by
  intro S hS
  have h := hdense (S : Set V) (by rw [Set.ncard_coe_finset, hS, hV]; norm_num)
  rw [hV] at h
  norm_num at h
  omega

/-- The integral nine-set condition is also sufficient for dense half-sets. -/
theorem floor_dense_of_nineDense (G : SimpleGraph V) (hV : Fintype.card V = 18)
    (hd : NineDense G) :
    ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2 := by
  classical
  intro S hs
  let T : Finset V := S.toFinset
  have hcard : 9 ≤ T.card := by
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

/-- The general two-fifths independence theorem yields the initial bound seven. -/
theorem independent_card_le_seven (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) : I.card ≤ 7 := by
  have h := Erdos128SmallGraphs.independent_set_bound_of_dense_triangle_free G hfree
    (floor_dense_of_nineDense G hV hd) I hi
  rw [hV] at h
  omega

open Classical in
omit [Fintype V] in
/-- Every one-vertex extension of an eight-set has at least seven edges. -/
theorem eight_insert_lower (G : SimpleGraph V) (hd : NineDense G)
    (S : Finset V) (hS : S.card = 8) (x : V) (hx : x ∉ S) :
    7 ≤ (G.induce (S : Set V)).edgeSet.ncard + degreeIn G S x := by
  have hc : (insert x S).card = 9 := by rw [Finset.card_insert_of_notMem hx, hS]
  have hd9 := hd (insert x S) hc
  have he := twiceEdges_insert G S x hx
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced] at he
  omega

open Classical in
omit [Fintype V] in
/-- Adding two vertices to a seven-set forces this exact trace inequality. -/
theorem seven_two_insert_lower (G : SimpleGraph V) (hd : NineDense G)
    (S : Finset V) (hS : S.card = 7) {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    7 ≤ (G.induce (S : Set V)).edgeSet.ncard + degreeIn G S x +
      degreeIn G S y + (if G.Adj x y then 1 else 0) := by
  have hxins : x ∉ insert y S := by simp [hxy, hx]
  have hs : (insert x (insert y S)).card = 9 := by
    rw [Finset.card_insert_of_notMem hxins, Finset.card_insert_of_notMem hy, hS]
  have h9 := hd (insert x (insert y S)) hs
  have he1 := twiceEdges_insert G S y hy
  have he2 := twiceEdges_insert G (insert y S) x hxins
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced] at he1
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced,
    degreeIn_insert G S y x hy] at he2
  split_ifs at he2 ⊢ <;> omega

/-- In fact an independent seven-set cannot occur.  Its three low-trace
outside vertices would be pairwise adjacent.  The high-trace set is itself
independent, so the general independence bound guarantees these low vertices. -/
theorem no_independent_seven (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G)
    (A : Finset V) (hA : A.card = 7) (hi : G.IsIndepSet (A : Set V)) : False := by
  classical
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
    intro I hI
    have h := independent_card_le_seven G hfree hV hd I hI
    omega
  obtain ⟨D, hD, hdis, hlow⟩ := exists_low_neighbor_set G hfree A A hmax 3 (by omega)
  have hcl : G.IsClique (D : Set V) := by
    intro x hx y hy hxy
    have hxA : x ∉ A := fun h => Finset.disjoint_left.mp hdis h hx
    have hyA : y ∉ A := fun h => Finset.disjoint_left.mp hdis h hy
    have h := seven_two_insert_lower G hd A hA hxA hyA hxy
    have hz := twiceEdges_eq_zero_of_indep G A hi
    rw [twiceEdges_eq_two_mul_induced] at hz
    have hxlow := hlow x hx
    have hylow := hlow y hy
    by_contra hn
    simp only [hn, ↓reduceIte] at h
    omega
  exact hfree D ⟨hcl, hD⟩

/-- Therefore every independent set in a putative counterexample has at
most six vertices, improving the general two-fifths bound. -/
theorem independent_card_le_six (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) : I.card ≤ 6 := by
  by_contra hn
  obtain ⟨A, hAI, hA⟩ := Finset.exists_subset_card_eq (show 7 ≤ I.card by omega)
  have hAi : G.IsIndepSet (A : Set V) := Set.Pairwise.mono (by simpa using hAI) hi
  exact no_independent_seven G hfree hV hd A hA hAi

open Classical in
/-- All vertex degrees are at most six, since neighborhoods are independent. -/
theorem degree_le_six (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G) (v : V) : G.degree v ≤ 6 := by
  have hi : G.IsIndepSet (G.neighborFinset v : Set V) := by
    rw [SimpleGraph.coe_neighborFinset]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  simpa using independent_card_le_six G hfree hV hd (G.neighborFinset v) hi

/-- A maximum independent set has size five or six.  The lower bound is
`R(3,5) ≤ 14`; no unproved `R(3,6)` assertion is used. -/
theorem maximum_independent_five_or_six (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G) :
    ∃ A : Finset V, (A.card = 5 ∨ A.card = 6) ∧ G.IsIndepSet (A : Set V) ∧
      ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
  obtain ⟨B, hB, hBi⟩ := Erdos128SmallGraphs.indep_five_of_card_ge_fourteen G hfree (by omega)
  obtain ⟨A, hAi, hmax⟩ := exists_maximum_independent_set G
  have hl := hmax B hBi
  have hu := independent_card_le_six G hfree hV hd A hAi
  exact ⟨A, by omega, hAi, hmax⟩

/-- Every eight-set has at least three edges.  Otherwise all ten vertices
outside it have at least five neighbors there and form an independent set. -/
theorem eight_edges_at_least_three (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G)
    (S : Finset V) (hS : S.card = 8) :
    3 ≤ (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  by_contra hn
  let B : Finset V := Sᶜ
  have hB : B.card = 10 := by simp [B, Finset.card_compl, hV, hS]
  have hdeg (x : V) (hx : x ∈ B) : 5 ≤ degreeIn G S x := by
    have hxs : x ∉ S := by simpa [B] using hx
    have h := eight_insert_lower G hd S hS x hxs
    omega
  have hi : G.IsIndepSet (B : Set V) := by
    intro x hx y hy hxy hadj
    have h := degreeIn_add_le_of_adj G hfree S hadj
    have hx' := hdeg x hx
    have hy' := hdeg y hy
    omega
  have h := independent_card_le_six G hfree hV hd B hi
  omega

omit [Fintype V] in
/-- Nine-set density propagates by averaging to every induced graph of order
at least nine. -/
theorem induced_nine_average_lower (G : SimpleGraph V) (hd : NineDense G)
    (W : Finset V) (hW : 9 ≤ W.card) :
    7 * W.card.choose 2 ≤ 36 * (G.induce (W : Set V)).edgeSet.ncard := by
  classical
  let J := G.induce (W : Set V)
  have hWtype : Fintype.card (W : Set V) = W.card := by simp
  obtain ⟨s, hs, havg⟩ := Erdos128LowDensity.exists_induced_edges_le_average J
    (k := 9) (by omega)
  let f : (W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let T := s.map f
  have hT : T.card = 9 := by simp [T, hs]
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
/-- In particular every ten-set spans at least nine edges. -/
theorem ten_edges_at_least_nine (G : SimpleGraph V) (hd : NineDense G)
    (W : Finset V) (hW : W.card = 10) :
    9 ≤ (G.induce (W : Set V)).edgeSet.ncard := by
  have h := induced_nine_average_lower G hd W (by omega)
  rw [hW] at h
  norm_num [Nat.choose] at h
  omega

omit [Fintype V] in
/-- The sixteen-vertex theorem applies inside every specified sixteen-set. -/
theorem eight_at_most_five_inside_sixteen (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (W : Finset V) (hW : W.card = 16) :
    ∃ S : Finset V, S ⊆ W ∧ S.card = 8 ∧
      (G.induce (S : Set V)).edgeSet.ncard ≤ 5 := by
  classical
  let J := G.induce (W : Set V)
  have hJfree : J.CliqueFree 3 := by
    exact (G.cliqueFree_induce_iff (W : Set V) 3).mpr hfree.cliqueFreeOn
  have hJcard : Fintype.card (W : Set V) = 16 := by simpa using hW
  obtain ⟨T, hT, hE⟩ :=
    Erdos128Sixteen.sixteen_vertices_eight_set_at_most_five_edges J hJfree hJcard
  let t : Finset (W : Set V) := T.toFinset
  let f : (W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset V := t.map f
  have hSc : S.card = 8 := by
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

/-- A sparse eight-set can be chosen avoiding any two distinct vertices. -/
theorem eight_at_most_five_avoiding_two (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) {x y : V} (hxy : x ≠ y) :
    ∃ S : Finset V, x ∉ S ∧ y ∉ S ∧ S.card = 8 ∧
      (G.induce (S : Set V)).edgeSet.ncard ≤ 5 := by
  classical
  let W : Finset V := (Finset.univ : Finset V) \ {x, y}
  have hW : W.card = 16 := by
    simp [W, Finset.card_sdiff, hxy, hV]
  obtain ⟨S, hSW, hS, hE⟩ := eight_at_most_five_inside_sixteen G hfree W hW
  refine ⟨S, ?_, ?_, hS, hE⟩
  · intro hx
    have := hSW hx
    simp [W] at this
  · intro hy
    have := hSW hy
    simp [W] at this

/-- An eight-set and its ten-vertex complement give a global edge tradeoff:
`|E(G)| + 9|E(S)| ≥ 79`.  It uses the exact extension count and
nine-subset averaging on the complement. -/
theorem eight_set_global_edge_tradeoff (G : SimpleGraph V)
    (hV : Fintype.card V = 18) (hd : NineDense G)
    (S : Finset V) (hS : S.card = 8) :
    79 ≤ G.edgeSet.ncard + 9 * (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  let B : Finset V := Sᶜ
  have hB : B.card = 10 := by simp [B, Finset.card_compl, hV, hS]
  have hdis : Disjoint S B := by
    simpa [B] using (disjoint_compl_right : Disjoint S Sᶜ)
  have hu : S ∪ B = Finset.univ := by simp [B]
  have hdeg (x : V) (hx : x ∈ B) :
      7 ≤ (G.induce (S : Set V)).edgeSet.ncard + degreeIn G S x := by
    exact eight_insert_lower G hd S hS x (by simpa [B] using hx)
  have hcross : 70 ≤ 10 * (G.induce (S : Set V)).edgeSet.ncard + pairCount G B S := by
    have hsum := Finset.sum_le_sum hdeg
    simpa [Finset.sum_add_distrib, pairCount, hB, Nat.mul_comm] using hsum
  have hBe := ten_edges_at_least_nine G hd B hB
  have he := twiceEdges_union G S B hdis
  rw [hu, Erdos128Fourteen.twiceEdges_univ,
    twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced,
    pairCount_comm G S B] at he
  omega

/-- The 16-vertex result plus the tradeoff implies at least 34 edges. -/
theorem edges_at_least_thirty_four (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G) : 34 ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨W, _, hW⟩ := Finset.exists_subset_card_eq
    (show 16 ≤ (Finset.univ : Finset V).card by simp [hV])
  obtain ⟨S, _, hS, he⟩ := eight_at_most_five_inside_sixteen G hfree W hW
  have ht := eight_set_global_edge_tradeoff G hV hd S hS
  omega

/-- The independent-six case has at least 38 edges by the rounded
fractional independent-set bound. -/
theorem edges_at_least_thirty_eight_of_independent_six (G : SimpleGraph V)
    (hV : Fintype.card V = 18) (hd : NineDense G)
    (A : Finset V) (hA : A.card = 6) (hi : G.IsIndepSet (A : Set V)) :
    38 ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨S, hS, hb⟩ := Erdos128MaxDegree.independent_half_mul_bound G A hi
    (by omega) (by omega)
  have hcard : S.ncard = 9 := by simpa [hV] using hS
  have he := hd S.toFinset (by rw [← Set.ncard_coe_finset, Set.coe_toFinset, hcard])
  have hcoe : ((S.toFinset : Finset V) : Set V) = S := Set.coe_toFinset S
  rw [hcoe] at he
  rw [hV, hA] at hb
  norm_num at hb
  omega

/-- A three-edge eight-set forces the whole graph to have at least 52 edges;
a four-edge eight-set forces at least 43. -/
theorem sparse_eight_forces_many_edges (G : SimpleGraph V)
    (hV : Fintype.card V = 18) (hd : NineDense G)
    (S : Finset V) (hS : S.card = 8) :
    ((G.induce (S : Set V)).edgeSet.ncard ≤ 3 → 52 ≤ G.edgeSet.ncard) ∧
    ((G.induce (S : Set V)).edgeSet.ncard ≤ 4 → 43 ≤ G.edgeSet.ncard) := by
  have h := eight_set_global_edge_tradeoff G hV hd S hS
  constructor <;> intro hS' <;> omega

/-- Combining the lower tradeoff with the degree bound, a hypothetical
counterexample has between 34 and 54 edges. -/
theorem edge_interval (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G) :
    34 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 54 := by
  classical
  have hlo := edges_at_least_thirty_four G hfree hV hd
  have hsum : (∑ v : V, G.degree v) ≤ 108 := by
    calc
      _ ≤ ∑ _v : V, 6 := Finset.sum_le_sum (fun v _ => degree_le_six G hfree hV hd v)
      _ = 108 := by simp [hV]
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [he] at hs
  omega

omit [Fintype V] in
/-- The fourteen-vertex Ramsey bound, localized to a specified finite set. -/
theorem indep_five_in_of_card_ge_fourteen (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (U : Finset V) (hU : 14 ≤ U.card) :
    ∃ I : Finset V, I ⊆ U ∧ I.card = 5 ∧ G.IsIndepSet (I : Set V) := by
  classical
  let W : Set V := U
  have hcardW : Fintype.card W = U.card := by simp [W]
  have hfreeW : (G.induce W).CliqueFree 3 := by
    exact (G.cliqueFree_induce_iff W 3).mpr hfree.cliqueFreeOn
  obtain ⟨I, hI, hi⟩ := Erdos128SmallGraphs.indep_five_of_card_ge_fourteen
    (G.induce W) hfreeW (by omega)
  let e : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let J : Finset V := I.map e
  have hJc : J.card = 5 := by simp [J, hI]
  have hsub : J ⊆ U := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
    exact u.property
  have hJi : G.IsIndepSet (J : Set V) := by
    intro x hx y hy hne hadj
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    have hne' : x' ≠ y' := fun he => hne (congrArg e he)
    exact hi hx' hy' hne' hadj
  exact ⟨J, hsub, hJc, hJi⟩

open Classical in
/-- A triangle-free 18-vertex graph with independence at most five has
minimum degree at least four.  This uses `R(3,5) ≤ 14`. -/
theorem degree_ge_four_of_independence_le_five (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18)
    (hfive : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ 5)
    (v : V) : 4 ≤ G.degree v := by
  classical
  by_contra hn
  have hB : 14 ≤ (Gᶜ.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, G.degree_compl]
    omega
  obtain ⟨I, hI, hIc, hi⟩ :=
    indep_five_in_of_card_ge_fourteen G hfree (Gᶜ.neighborFinset v) hB
  have hvI : v ∉ I := by
    intro hvI
    have h := (Gᶜ.mem_neighborFinset v v).mp (hI hvI)
    exact Gᶜ.irrefl h
  have hno : ∀ w ∈ I, ¬ G.Adj v w := by
    intro w hw
    have h := (Gᶜ.mem_neighborFinset v w).mp (hI hw)
    exact (SimpleGraph.compl_adj G v w).mp h |>.2
  have h := hfive (insert v I) (Erdos128SmallGraphs.indep_insert_of_no_neighbors G I v hi hno)
  rw [Finset.card_insert_of_notMem hvI, hIc] at h
  omega

open Classical in
/-- Independence at most five also bounds all degrees from above by five. -/
theorem degree_le_five_of_independence_le_five (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hfive : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ 5)
    (v : V) : G.degree v ≤ 5 := by
  have hi : G.IsIndepSet (G.neighborFinset v : Set V) := by
    rw [SimpleGraph.coe_neighborFinset]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  simpa using hfive (G.neighborFinset v) hi

omit [Fintype V] in
/-- If adjoining `v` to any independent set in `W` is possible, its
independence number is one less than the ambient bound. -/
theorem independent_bound_in_nonneighbors (G : SimpleGraph V)
    (hfive : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ 5)
    (v : V) (W : Finset V) (hvW : v ∉ W)
    (hnon : ∀ w ∈ W, ¬ G.Adj v w)
    (I : Finset V) (hIW : I ⊆ W) (hi : G.IsIndepSet (I : Set V)) : I.card ≤ 4 := by
  classical
  have hvI : v ∉ I := fun h => hvW (hIW h)
  have h := hfive (insert v I)
    (Erdos128SmallGraphs.indep_insert_of_no_neighbors G I v hi (fun w hw => hnon w (hIW hw)))
  rw [Finset.card_insert_of_notMem hvI] at h
  omega

omit [Fintype V] in
/-- An induced subgraph with independence at most four has at most eight
strict nonneighbors at each vertex, by `R(3,4) ≤ 9`. -/
theorem local_degree_lower_of_independence_le_four (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (W : Finset V)
    (hmax : ∀ I : Finset V, I ⊆ W → G.IsIndepSet (I : Set V) → I.card ≤ 4)
    (w : V) (hw : w ∈ W) : W.card ≤ degreeIn G W w + 9 := by
  classical
  let N := (W.erase w).filter (fun x => ¬ G.Adj w x)
  have hp : (W.erase w).filter (G.Adj w) = W.filter (G.Adj w) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, ha⟩
      exact ⟨hx, ha⟩
    · rintro ⟨hx, ha⟩
      exact ⟨⟨ha.ne.symm, hx⟩, ha⟩
  have hcard : degreeIn G W w + N.card + 1 = W.card := by
    have hh := Finset.card_filter_add_card_filter_not (s := W.erase w) (p := G.Adj w)
    rw [hp] at hh
    change degreeIn G W w + N.card = (W.erase w).card at hh
    have herase := Finset.card_erase_add_one hw
    omega
  have hN : N.card ≤ 8 := by
    by_contra hn
    obtain ⟨I, hIN, hIc, hi⟩ := Erdos128SmallGraphs.indep_four_in_of_card_ge_nine
      G hfree N (by omega)
    have hwI : w ∉ I := by
      intro hiw
      have hm := hIN hiw
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
    have hno : ∀ x ∈ I, ¬ G.Adj w x := by
      intro x hx
      exact (Finset.mem_filter.mp (hIN hx)).2
    have hsub : insert w I ⊆ W := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hw
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hIN hx)).1).2
    have hh := hmax (insert w I) hsub
      (Erdos128SmallGraphs.indep_insert_of_no_neighbors G I w hi hno)
    rw [Finset.card_insert_of_notMem hwI, hIc] at hh
    omega
  omega

omit [Fintype V] in
/-- Neighborhood counts are monotone in their target set. -/
theorem degreeIn_mono (G : SimpleGraph V) {B C : Finset V} (h : B ⊆ C) (v : V) :
    degreeIn G B v ≤ degreeIn G C v := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter (G.Adj v) h)

open Classical in
/-- In the independence-five case a degree-four root is impossible.
Its thirteen strict nonneighbors form a four-regular triangle-free graph.
An independent four-set there has an extension by a vertex with at most one
neighbor; all five vertices have at most one neighbor in the root's
four-neighborhood, giving a nine-set with at most six edges. -/
theorem no_degree_four_of_independence_le_five (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (hfive : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ 5)
    (v : V) (hv : G.degree v = 4) : False := by
  classical
  let A := G.neighborFinset v
  let W : Finset V := (insert v A)ᶜ
  have hA : A.card = 4 := by simp [A, hv]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hvA : v ∉ A := by simp [A]
  have hW : W.card = 13 := by
    change ((insert v A)ᶜ).card = 13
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
  have hmaxW (I : Finset V) (hIW : I ⊆ W)
      (hi : G.IsIndepSet (I : Set V)) : I.card ≤ 4 :=
    independent_bound_in_nonneighbors G hfive v W hvW hnon I hIW hi
  have hWdegree (x : V) (hx : x ∈ W) : degreeIn G W x = 4 := by
    have hlo := local_degree_lower_of_independence_le_four G hfree W hmaxW x hx
    have hNi : G.IsIndepSet ((W.filter (G.Adj x) : Finset V) : Set V) := by
      apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree x)
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    have hu := hmaxW (W.filter (G.Adj x)) (Finset.filter_subset _ _) hNi
    change degreeIn G W x ≤ 4 at hu
    omega
  have htrace (x : V) (hx : x ∈ W) : degreeIn G A x ≤ 1 := by
    have hlocal := hWdegree x hx
    have hdegree := degree_le_five_of_independence_le_five G hfree hfive x
    have hunion := Erdos128SmallGraphs.degreeIn_le_degree G (A ∪ W) x
    rw [degreeIn_union G A W x hAW] at hunion
    omega
  obtain ⟨I, hIW, hIc, hi⟩ :=
    Erdos128SmallGraphs.indep_four_in_of_card_ge_nine G hfree W (by omega)
  let B : Finset V := W \ I
  have hB : B.card = 9 := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset hIW, hW, hIc]
  have hBW : B ⊆ W := Finset.sdiff_subset
  have hcrossupper : pairCount G B I ≤ 16 := by
    rw [pairCount_comm G B I]
    unfold pairCount
    calc
      _ ≤ ∑ _x ∈ I, 4 := Finset.sum_le_sum (fun x hx => by
        have hm := degreeIn_mono G hBW x
        have hh := hWdegree x (hIW hx)
        omega)
      _ = 16 := by simp [hIc]
  have hex : ∃ x ∈ B, degreeIn G I x ≤ 1 := by
    by_contra hn
    push Not at hn
    have hlower : 18 ≤ pairCount G B I := by
      unfold pairCount
      have hh := Finset.sum_le_sum (fun x hx => show 2 ≤ degreeIn G I x by
        have h := hn x hx
        omega)
      simpa [hB] using hh
    omega
  obtain ⟨x, hxB, hxdegree⟩ := hex
  have hxI : x ∉ I := (Finset.mem_sdiff.mp hxB).2
  let T := insert x I
  have hT : T.card = 5 := by simp [T, hxI, hIc]
  have hTW : T ⊆ W := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hBW hxB
    · exact hIW hz
  have hAT : Disjoint A T := hAW.mono_right hTW
  have hTe : (G.induce (T : Set V)).edgeSet.ncard ≤ 1 := by
    have hh := twiceEdges_insert G I x hxI
    rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_zero_of_indep G I hi] at hh
    change 2 * (G.induce (T : Set V)).edgeSet.ncard = _ at hh
    omega
  have hTA : pairCount G T A ≤ 5 := by
    unfold pairCount
    calc
      _ ≤ ∑ _z ∈ T, 1 := Finset.sum_le_sum (fun z hz => htrace z (hTW hz))
      _ = 5 := by simp [hT]
  have hS : (A ∪ T).card = 9 := by rw [Finset.card_union_of_disjoint hAT, hA, hT]
  have hd9 := hd (A ∪ T) hS
  have he := twiceEdges_union G A T hAT
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_zero_of_indep G A hAi,
    twiceEdges_eq_two_mul_induced, pairCount_comm G A T] at he
  omega

open Classical in
/-- Thus, if a putative counterexample had independence number at most five,
it would have to be five-regular and have exactly 45 edges. -/
theorem independence_le_five_forces_five_regular (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (hfive : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ 5) :
    (∀ v : V, G.degree v = 5) ∧ G.edgeSet.ncard = 45 := by
  classical
  have hreg (v : V) : G.degree v = 5 := by
    have hl := degree_ge_four_of_independence_le_five G hfree hV hfive v
    have hu := degree_le_five_of_independence_le_five G hfree hfive v
    have hn : G.degree v ≠ 4 := no_degree_four_of_independence_le_five G hfree hV hd hfive v
    omega
  have hsum : (∑ v : V, G.degree v) = 90 := by simp [hreg, hV]
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [he, hsum] at hs
  exact ⟨hreg, by omega⟩

/-- Without any Ramsey-six input, the possible edge interval strengthens to
38 through 54: the five-independent case would be 5-regular with 45 edges. -/
theorem edge_interval_strong (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G) :
    38 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 54 := by
  obtain ⟨A, hAsize, hAi, hmax⟩ := maximum_independent_five_or_six G hfree hV hd
  have he := edge_interval G hfree hV hd
  rcases hAsize with hA | hA
  · have hfive (I : Finset V) (hi : G.IsIndepSet (I : Set V)) : I.card ≤ 5 := by
      have h := hmax I hi
      omega
    have hr := (independence_le_five_forces_five_regular G hfree hV hd hfive).2
    omega
  · have hl := edges_at_least_thirty_eight_of_independent_six G hV hd A hA hAi
    omega

open Classical in
/-- The relative degree in the full vertex set is the ordinary degree. -/
theorem degreeIn_univ (G : SimpleGraph V) (v : V) :
    degreeIn G Finset.univ v = G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold degreeIn
  congr 1
  ext x
  simp [SimpleGraph.mem_neighborFinset]

omit [Fintype V] in
/-- A vertex in an independent set has no neighbors inside it. -/
theorem degreeIn_zero_of_independent (G : SimpleGraph V) (A : Finset V)
    (hi : G.IsIndepSet (A : Set V)) (v : V) (hv : v ∈ A) : degreeIn G A v = 0 := by
  classical
  unfold degreeIn
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro x hx ha
  exact hi hv hx ha.ne ha

open Classical in
/-- The strict nonneighbors of a root in the five-regular independence-five
case have twelve vertices and twenty edges.  Exactly four vertices have
relative degree four, and those four span at least three edges. -/
theorem five_regular_nonneighbor_structure (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (hfive : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ 5)
    (hreg : ∀ v : V, G.degree v = 5) (v : V) :
    ∃ W T : Finset V, W.card = 12 ∧ v ∉ W ∧
      (∀ w ∈ W, ¬ G.Adj v w) ∧
      (∀ w ∈ W, 3 ≤ degreeIn G W w) ∧
      T ⊆ W ∧ T.card = 4 ∧
      (∀ w ∈ T, degreeIn G W w = 4) ∧
      3 ≤ (G.induce (T : Set V)).edgeSet.ncard ∧
      (G.induce (W : Set V)).edgeSet.ncard = 20 := by
  classical
  let A := G.neighborFinset v
  let W : Finset V := (insert v A)ᶜ
  have hA : A.card = 5 := by simp [A, hreg v]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hvA : v ∉ A := by simp [A]
  have hW : W.card = 12 := by
    change ((insert v A)ᶜ).card = 12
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
  have hmaxW (I : Finset V) (hIW : I ⊆ W)
      (hi : G.IsIndepSet (I : Set V)) : I.card ≤ 4 :=
    independent_bound_in_nonneighbors G hfive v W hvW hnon I hIW hi
  have hWlower (x : V) (hx : x ∈ W) : 3 ≤ degreeIn G W x := by
    have h := local_degree_lower_of_independence_le_four G hfree W hmaxW x hx
    omega
  have hWupper (x : V) (hx : x ∈ W) : degreeIn G W x ≤ 4 := by
    have hNi : G.IsIndepSet ((W.filter (G.Adj x) : Finset V) : Set V) := by
      apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree x)
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    have hu := hmaxW (W.filter (G.Adj x)) (Finset.filter_subset _ _) hNi
    exact hu
  have hdis : Disjoint W (insert v A) := by
    simpa [W] using (disjoint_compl_left : Disjoint (insert v A)ᶜ (insert v A))
  have hunion : W ∪ insert v A = Finset.univ := by
    ext x
    simp only [W, Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
    tauto
  have hpart (x : V) : degreeIn G W x + degreeIn G (insert v A) x = 5 := by
    have hh := degreeIn_union G W (insert v A) x hdis
    rw [hunion, degreeIn_univ, hreg] at hh
    exact hh.symm
  have hWA (x : V) (hx : x ∈ W) : degreeIn G W x + degreeIn G A x = 5 := by
    have hh := hpart x
    have hn : ¬ G.Adj x v := fun h => hnon x hx h.symm
    rw [degreeIn_insert G A v x hvA, if_neg hn, zero_add] at hh
    exact hh
  have hAWdeg (a : V) (ha : a ∈ A) : degreeIn G W a = 4 := by
    have hh := hpart a
    have hav : G.Adj a v := ((G.mem_neighborFinset v a).mp ha).symm
    have hz := degreeIn_zero_of_independent G A hAi a ha
    rw [degreeIn_insert G A v a hvA, if_pos hav, hz] at hh
    omega
  have hcross : pairCount G W A = 20 := by
    rw [pairCount_comm G W A]
    unfold pairCount
    calc
      _ = ∑ _a ∈ A, 4 := Finset.sum_congr rfl hAWdeg
      _ = 20 := by simp [hA]
  let T : Finset V := W.filter (fun x => degreeIn G A x ≤ 1)
  have hTW : T ⊆ W := Finset.filter_subset _ _
  have htrace (x : V) (hx : x ∈ W) :
      degreeIn G A x + (if degreeIn G A x ≤ 1 then 1 else 0) = 2 := by
    have hlo := hWlower x hx
    have hhi := hWupper x hx
    have hp := hWA x hx
    split_ifs <;> omega
  have hT : T.card = 4 := by
    have hs := Finset.sum_congr rfl htrace
    simp only [Finset.sum_add_distrib] at hs
    have hfirst : (∑ x ∈ W, degreeIn G A x) = pairCount G W A := rfl
    have hsecond : (∑ x ∈ W, if degreeIn G A x ≤ 1 then (1 : ℕ) else 0) = T.card := by
      rw [← Finset.sum_filter]
      simp [T]
    have hconst : (∑ _x ∈ W, (2 : ℕ)) = 24 := by simp [hW]
    rw [hfirst, hsecond, hconst, hcross] at hs
    omega
  have hTdeg (x : V) (hx : x ∈ T) : degreeIn G W x = 4 := by
    have hxW := hTW hx
    have hxlo : degreeIn G A x ≤ 1 := (Finset.mem_filter.mp hx).2
    have hp := hWA x hxW
    have hu := hWupper x hxW
    omega
  have hTA : pairCount G T A = 4 := by
    unfold pairCount
    calc
      _ = ∑ _x ∈ T, 1 := Finset.sum_congr rfl (fun x hx => by
        have hp := hWA x (hTW hx)
        have ht := hTdeg x hx
        omega)
      _ = 4 := by simp [hT]
  have hAT : Disjoint A T := hAW.mono_right hTW
  have hATsize : (A ∪ T).card = 9 := by
    rw [Finset.card_union_of_disjoint hAT, hA, hT]
  have hTedge : 3 ≤ (G.induce (T : Set V)).edgeSet.ncard := by
    have hh := hd (A ∪ T) hATsize
    have he := twiceEdges_union G A T hAT
    rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_zero_of_indep G A hAi,
      twiceEdges_eq_two_mul_induced, pairCount_comm G A T, hTA] at he
    omega
  have hWpoint (x : V) (hx : x ∈ W) :
      degreeIn G W x = 3 + (if degreeIn G A x ≤ 1 then 1 else 0) := by
    have hp := hWA x hx
    have hlo := hWlower x hx
    have hu := hWupper x hx
    split_ifs <;> omega
  have hWsum : twiceEdges G W = 40 := by
    have hs := Finset.sum_congr rfl hWpoint
    simp only [Finset.sum_add_distrib] at hs
    have hsecond : (∑ x ∈ W, if degreeIn G A x ≤ 1 then (1 : ℕ) else 0) = T.card := by
      rw [← Finset.sum_filter]
      simp [T]
    have hconst : (∑ _x ∈ W, (3 : ℕ)) = 36 := by simp [hW]
    rw [hconst, hsecond, hT] at hs
    change twiceEdges G W = 36 + 4 at hs
    omega
  have hWedge : (G.induce (W : Set V)).edgeSet.ncard = 20 := by
    rw [twiceEdges_eq_two_mul_induced] at hWsum
    omega
  exact ⟨W, T, hW, hvW, hnon, hWlower, hTW, hT, hTdeg, hTedge, hWedge⟩

omit [Fintype V] in
/-- In a twelve-vertex triangle-free graph of minimum relative degree three,
four vertices of relative degree four that span at least three edges yield
an independent four-set whose relative degree sum is at least fourteen. -/
theorem high_degree_independent_four (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (W T : Finset V) (hW : W.card = 12)
    (hWmin : ∀ w ∈ W, 3 ≤ degreeIn G W w)
    (hTW : T ⊆ W) (hT : T.card = 4)
    (hTdeg : ∀ w ∈ T, degreeIn G W w = 4)
    (hTe : 3 ≤ (G.induce (T : Set V)).edgeSet.ncard) :
    ∃ I : Finset V, I ⊆ W ∧ I.card = 4 ∧ G.IsIndepSet (I : Set V) ∧
      14 ≤ ∑ x ∈ I, degreeIn G W x := by
  classical
  have htwice : 6 ≤ twiceEdges G T := by
    rw [twiceEdges_eq_two_mul_induced]
    omega
  have hz : ∃ z ∈ T, 2 ≤ degreeIn G T z := by
    by_contra hn
    push Not at hn
    have hu : twiceEdges G T ≤ 4 := by
      unfold twiceEdges pairCount
      calc
        _ ≤ ∑ _z ∈ T, 1 := Finset.sum_le_sum (fun z hz => by have h := hn z hz; omega)
        _ = 4 := by simp [hT]
    omega
  obtain ⟨z, hzT, hzdeg⟩ := hz
  have hN : 1 < (T.filter (G.Adj z)).card := by change 1 < degreeIn G T z; omega
  obtain ⟨p, hpN, q, hqN, hpq⟩ := Finset.one_lt_card.mp hN
  have hpT : p ∈ T := (Finset.mem_filter.mp hpN).1
  have hqT : q ∈ T := (Finset.mem_filter.mp hqN).1
  have hzp : G.Adj z p := (Finset.mem_filter.mp hpN).2
  have hzq : G.Adj z q := (Finset.mem_filter.mp hqN).2
  have hpqno : ¬ G.Adj p q :=
    G.isIndepSet_neighborSet_of_triangleFree hfree z hzp hzq hpq
  let P := W.filter (G.Adj p)
  let Q := W.filter (G.Adj q)
  have hP : P.card = 4 := hTdeg p hpT
  have hQ : Q.card = 4 := hTdeg q hqT
  have hzPQ : z ∈ P ∩ Q := by
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hTW hzT, hzp.symm⟩,
      Finset.mem_filter.mpr ⟨hTW hzT, hzq.symm⟩⟩
  have hint : 1 ≤ (P ∩ Q).card := Finset.card_pos.mpr ⟨z, hzPQ⟩
  have hPQ : (P ∪ Q).card ≤ 7 := by
    have hh := Finset.card_union_add_card_inter P Q
    omega
  have hpPQ : p ∉ P ∪ Q := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact G.irrefl ((Finset.mem_filter.mp h).2)
    · exact hpqno ((Finset.mem_filter.mp h).2).symm
  have hqPQ : q ∉ P ∪ Q := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hpqno ((Finset.mem_filter.mp h).2)
    · exact G.irrefl ((Finset.mem_filter.mp h).2)
  let D := insert p (insert q (P ∪ Q))
  have hpD : p ∉ insert q (P ∪ Q) := by simp [hpq, hpPQ]
  have hDsize : D.card ≤ 9 := by
    dsimp [D]
    rw [Finset.card_insert_of_notMem hpD, Finset.card_insert_of_notMem hqPQ]
    omega
  have hDW : D ⊆ W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hTW hpT
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hTW hqT
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact (Finset.mem_filter.mp hx).1
        · exact (Finset.mem_filter.mp hx).1
  let U := W \ D
  have hU : 3 ≤ U.card := by
    dsimp [U]
    rw [Finset.card_sdiff_of_subset hDW, hW]
    omega
  obtain ⟨J, hJU, hJ, hiJ⟩ :=
    Erdos128SmallGraphs.indep_pair_in_of_card_ge_three G hfree U hU
  have hJnot (x : V) (hx : x ∈ J) : x ∈ W ∧ x ∉ D :=
    Finset.mem_sdiff.mp (hJU hx)
  have hpJ : p ∉ J := by
    intro hpJ
    exact (hJnot p hpJ).2 (by simp [D])
  have hqJ : q ∉ J := by
    intro hqJ
    exact (hJnot q hqJ).2 (by simp [D])
  have hnoP (x : V) (hx : x ∈ J) : ¬ G.Adj p x := by
    intro ha
    have hxP : x ∈ P := Finset.mem_filter.mpr ⟨(hJnot x hx).1, ha⟩
    have hxD : x ∈ D := by simp [D, hxP]
    exact (hJnot x hx).2 hxD
  have hnoQ (x : V) (hx : x ∈ J) : ¬ G.Adj q x := by
    intro ha
    have hxQ : x ∈ Q := Finset.mem_filter.mpr ⟨(hJnot x hx).1, ha⟩
    have hxD : x ∈ D := by simp [D, hxQ]
    exact (hJnot x hx).2 hxD
  let I := insert p (insert q J)
  have hpins : p ∉ insert q J := by simp [hpq, hpJ]
  have hI : I.card = 4 := by
    dsimp [I]
    rw [Finset.card_insert_of_notMem hpins, Finset.card_insert_of_notMem hqJ, hJ]
  have hIW : I ⊆ W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hTW hpT
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hTW hqT
      · exact (hJnot x hx).1
  have hiI : G.IsIndepSet (I : Set V) := by
    have hiQ := Erdos128SmallGraphs.indep_insert_of_no_neighbors G J q hiJ hnoQ
    apply Erdos128SmallGraphs.indep_insert_of_no_neighbors G (insert q J) p hiQ
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hpqno
    · exact hnoP x hx
  have hJsum : 6 ≤ ∑ x ∈ J, degreeIn G W x := by
    have hs := Finset.sum_le_sum (fun x hx => hWmin x (hJnot x hx).1)
    simpa [hJ] using hs
  have hIsum : 14 ≤ ∑ x ∈ I, degreeIn G W x := by
    dsimp [I]
    rw [Finset.sum_insert hpins, Finset.sum_insert hqJ, hTdeg p hpT, hTdeg q hqT]
    omega
  exact ⟨I, hIW, hI, hiI, hIsum⟩

omit [Fintype V] in
/-- Under the indicated nonneighbor structure, deleting the high-degree
independent four-set leaves eight vertices spanning at most six edges.  The
root can be added without creating edges, contradicting nine-density. -/
theorem nonneighbor_structure_impossible (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hd : NineDense G) (v : V) (W T : Finset V) (hW : W.card = 12) (hvW : v ∉ W)
    (hnon : ∀ w ∈ W, ¬ G.Adj v w)
    (hWmin : ∀ w ∈ W, 3 ≤ degreeIn G W w)
    (hTW : T ⊆ W) (hT : T.card = 4)
    (hTdeg : ∀ w ∈ T, degreeIn G W w = 4)
    (hTe : 3 ≤ (G.induce (T : Set V)).edgeSet.ncard)
    (hWe : (G.induce (W : Set V)).edgeSet.ncard = 20) : False := by
  classical
  obtain ⟨I, hIW, hI, hiI, hIsum⟩ :=
    high_degree_independent_four G hfree W T hW hWmin hTW hT hTdeg hTe
  let B := W \ I
  have hB : B.card = 8 := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset hIW, hW, hI]
  have hBW : B ⊆ W := Finset.sdiff_subset
  have hdis : Disjoint I B := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxB
    exact (Finset.mem_sdiff.mp hxB).2 hxI
  have hIB : I ∪ B = W := by
    dsimp [B]
    exact Finset.union_sdiff_of_subset hIW
  have hpoint (x : V) (hx : x ∈ I) : degreeIn G W x = degreeIn G B x := by
    have hh := degreeIn_union G I B x hdis
    rw [hIB, degreeIn_zero_of_independent G I hiI x hx, zero_add] at hh
    exact hh
  have hcross : 14 ≤ pairCount G I B := by
    have hh := Finset.sum_congr rfl hpoint
    change (∑ x ∈ I, degreeIn G W x) = pairCount G I B at hh
    omega
  have hBe : (G.induce (B : Set V)).edgeSet.ncard ≤ 6 := by
    have he := twiceEdges_union G I B hdis
    rw [hIB, twiceEdges_eq_two_mul_induced, hWe,
      twiceEdges_eq_zero_of_indep G I hiI, twiceEdges_eq_two_mul_induced] at he
    omega
  have hvB : v ∉ B := fun h => hvW (hBW h)
  have hvdeg : degreeIn G B v = 0 := by
    unfold degreeIn
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx h
    exact hnon x (hBW hx) h
  have h9size : (insert v B).card = 9 := by rw [Finset.card_insert_of_notMem hvB, hB]
  have h9 := hd (insert v B) h9size
  have he := twiceEdges_insert G B v hvB
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced, hvdeg] at he
  omega

/-- The independence-five alternative is impossible; this establishes the
Ramsey-six conclusion needed here under the dense-nine-set hypothesis. -/
theorem independent_six_exists (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G) :
    ∃ A : Finset V, A.card = 6 ∧ G.IsIndepSet (A : Set V) := by
  classical
  obtain ⟨A, hsize, hAi, hmax⟩ := maximum_independent_five_or_six G hfree hV hd
  rcases hsize with hA | hA
  · have hfive (I : Finset V) (hi : G.IsIndepSet (I : Set V)) : I.card ≤ 5 := by
      have hh := hmax I hi
      omega
    have hreg := (independence_le_five_forces_five_regular G hfree hV hd hfive).1
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    obtain ⟨W, T, hW, hvW, hnon, hWmin, hTW, hT, hTdeg, hTe, hWe⟩ :=
      five_regular_nonneighbor_structure G hfree hV hd hfive hreg v
    exact (nonneighbor_structure_impossible G hfree hd v W T hW hvW hnon hWmin
      hTW hT hTdeg hTe hWe).elim
  · exact ⟨A, hA, hAi⟩

omit [Fintype V] in
/-- For an independent six-set, every disjoint triple contributes at least
seven edges, counting its internal edges and its traces on the six-set. -/
theorem independent_six_triple_lower (G : SimpleGraph V) (hd : NineDense G)
    (A T : Finset V) (hA : A.card = 6) (hi : G.IsIndepSet (A : Set V))
    (hT : T.card = 3) (hdis : Disjoint A T) :
    7 ≤ pairCount G T A + (G.induce (T : Set V)).edgeSet.ncard := by
  classical
  have hsize : (A ∪ T).card = 9 := by
    rw [Finset.card_union_of_disjoint hdis, hA, hT]
  have hh := hd (A ∪ T) hsize
  have he := twiceEdges_union G A T hdis
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_zero_of_indep G A hi,
    twiceEdges_eq_two_mul_induced, pairCount_comm G A T] at he
  omega

omit [Fintype V] in
/-- In a triangle-free graph a triple has at most two edges. -/
theorem three_edges_at_most_two (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (T : Finset V) (hT : T.card = 3) :
    (G.induce (T : Set V)).edgeSet.ncard ≤ 2 := by
  have h := triangleFree_twiceEdges_le G hfree T
  rw [twiceEdges_eq_two_mul_induced, hT] at h
  omega

/-- The vertices outside a set with trace at most two. -/
noncomputable def twoTraceVertices (G : SimpleGraph V) (A : Finset V) : Finset V := by
  classical
  exact (Finset.univ \ A).filter (fun v => degreeIn G A v ≤ 2)

@[simp] theorem mem_twoTraceVertices (G : SimpleGraph V) (A : Finset V) (v : V) :
    v ∈ twoTraceVertices G A ↔ v ∉ A ∧ degreeIn G A v ≤ 2 := by
  classical
  simp [twoTraceVertices]

/-- No independent triple can consist of vertices with trace at most two on
an independent six-set. -/
theorem two_trace_independent_card_le_two (G : SimpleGraph V) (hd : NineDense G)
    (A : Finset V) (hA : A.card = 6) (hi : G.IsIndepSet (A : Set V))
    (I : Finset V) (hIL : I ⊆ twoTraceVertices G A) (hIi : G.IsIndepSet (I : Set V)) :
    I.card ≤ 2 := by
  classical
  by_contra hn
  obtain ⟨T, hTI, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ I.card by omega)
  have hdis : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxT
    exact ((mem_twoTraceVertices G A x).mp (hIL (hTI hxT))).1 hxA
  have hTi : G.IsIndepSet (T : Set V) := Set.Pairwise.mono (by simpa using hTI) hIi
  have hTe : (G.induce (T : Set V)).edgeSet.ncard = 0 := by
    have hz := twiceEdges_eq_zero_of_indep G T hTi
    rw [twiceEdges_eq_two_mul_induced] at hz
    omega
  have hcross : pairCount G T A ≤ 6 := by
    unfold pairCount
    calc
      _ ≤ ∑ _x ∈ T, 2 := Finset.sum_le_sum (fun x hx =>
        ((mem_twoTraceVertices G A x).mp (hIL (hTI hx))).2)
      _ = 6 := by simp [hT]
  have hh := independent_six_triple_lower G hd A T hA hi hT hdis
  omega

/-- There are at most five vertices whose trace on an independent six-set is
at most two. -/
theorem two_trace_card_le_five (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hd : NineDense G) (A : Finset V) (hA : A.card = 6)
    (hi : G.IsIndepSet (A : Set V)) : (twoTraceVertices G A).card ≤ 5 := by
  by_contra hn
  obtain ⟨I, hI, hIc, hIi⟩ := Erdos128SmallGraphs.indep_three_in_of_card_ge_six
    G hfree (twoTraceVertices G A) (by omega)
  have h := two_trace_independent_card_le_two G hd A hA hi I hI hIi
  omega

/-- At most two outside vertices have trace at most one on an independent
six-set. -/
theorem one_trace_card_le_two (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hd : NineDense G) (A : Finset V) (hA : A.card = 6)
    (hi : G.IsIndepSet (A : Set V)) :
    (Erdos128SmallGraphs.thinVertices G A).card ≤ 2 := by
  classical
  by_contra hn
  obtain ⟨T, hTT, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤
    (Erdos128SmallGraphs.thinVertices G A).card by omega)
  have hdis : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxT
    exact ((Erdos128SmallGraphs.mem_thinVertices G A x).mp (hTT hxT)).1 hxA
  have hcross : pairCount G T A ≤ 3 := by
    unfold pairCount
    calc
      _ ≤ ∑ _x ∈ T, 1 := Finset.sum_le_sum (fun x hx =>
        ((Erdos128SmallGraphs.mem_thinVertices G A x).mp (hTT hx)).2)
      _ = 3 := by simp [hT]
  have hTe := three_edges_at_most_two G hfree T hT
  have hh := independent_six_triple_lower G hd A T hA hi hT hdis
  omega

/-- If two distinct vertices have trace at most one, no third outside vertex
can have trace at most two. -/
theorem two_thin_no_other_low (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hd : NineDense G) (A : Finset V) (hA : A.card = 6)
    (hi : G.IsIndepSet (A : Set V)) {x y z : V}
    (hx : x ∈ Erdos128SmallGraphs.thinVertices G A)
    (hy : y ∈ Erdos128SmallGraphs.thinVertices G A)
    (hz : z ∈ twoTraceVertices G A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  classical
  have hx' := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
  have hy' := (Erdos128SmallGraphs.mem_thinVertices G A y).mp hy
  have hz' := (mem_twoTraceVertices G A z).mp hz
  let T : Finset V := {x, y, z}
  have hT : T.card = 3 := by simp [T, hxy, hxz, hyz]
  have hdis : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro w hwA hwT
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
    rcases hwT with rfl | rfl | rfl
    · exact hx'.1 hwA
    · exact hy'.1 hwA
    · exact hz'.1 hwA
  have hcross : pairCount G T A ≤ 4 := by
    unfold pairCount
    simp only [T, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, hxz, hxy, hyz, or_self, not_false_eq_true]
    omega
  have hTe := three_edges_at_most_two G hfree T hT
  have hh := independent_six_triple_lower G hd A T hA hi hT hdis
  omega

/-- With one thin vertex there are at most four vertices of trace at most
two.  The low vertices adjacent to it are independent (hence at most two),
and among the other low vertices only one can accompany the thin vertex. -/
theorem two_trace_card_le_four_of_thin (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hd : NineDense G) (A : Finset V) (hA : A.card = 6)
    (hi : G.IsIndepSet (A : Set V)) {x : V}
    (hx : x ∈ Erdos128SmallGraphs.thinVertices G A) :
    (twoTraceVertices G A).card ≤ 4 := by
  classical
  let L := twoTraceVertices G A
  let N := L.filter (G.Adj x)
  let R := L.filter (fun y => ¬ G.Adj x y)
  change L.card ≤ 4
  have hx' := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
  have hxL : x ∈ L := (mem_twoTraceVertices G A x).mpr ⟨hx'.1, by omega⟩
  have hxR : x ∈ R := by simp [R, hxL]
  have hNi : G.IsIndepSet (N : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree x)
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hN : N.card ≤ 2 := two_trace_independent_card_le_two G hd A hA hi N
    (Finset.filter_subset _ _) hNi
  have hR : R.card ≤ 2 := by
    by_contra hn
    have hlarge : 1 < (R.erase x).card := by
      have hh := Finset.card_erase_add_one hxR
      omega
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp hlarge
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
    have hyR := (Finset.mem_erase.mp hy).2
    have hzR := (Finset.mem_erase.mp hz).2
    have hyL : y ∈ L := (Finset.mem_filter.mp hyR).1
    have hzL : z ∈ L := (Finset.mem_filter.mp hzR).1
    have hxy : ¬ G.Adj x y := (Finset.mem_filter.mp hyR).2
    have hxz : ¬ G.Adj x z := (Finset.mem_filter.mp hzR).2
    have hy' := (mem_twoTraceVertices G A y).mp hyL
    have hz' := (mem_twoTraceVertices G A z).mp hzL
    let J : Finset V := {y, z}
    have hJ : J.card = 2 := by simp [J, hyz]
    have hxJ : x ∉ J := by simp [J, hyx.symm, hzx.symm]
    let T := insert x J
    have hT : T.card = 3 := by simp [T, hxJ, hJ]
    have hdis : Disjoint A T := by
      apply Finset.disjoint_left.mpr
      intro w hwA hwT
      simp only [T, J, Finset.mem_insert, Finset.mem_singleton] at hwT
      rcases hwT with rfl | rfl | rfl
      · exact hx'.1 hwA
      · exact hy'.1 hwA
      · exact hz'.1 hwA
    have hxdegree : degreeIn G J x = 0 := by
      unfold degreeIn
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro w hw ha
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hxy ha
      · exact hxz ha
    have hJe : (G.induce (J : Set V)).edgeSet.ncard ≤ 1 := by
      have hh := triangleFree_twiceEdges_le G hfree J
      rw [twiceEdges_eq_two_mul_induced, hJ] at hh
      omega
    have hTe : (G.induce (T : Set V)).edgeSet.ncard ≤ 1 := by
      have hh := twiceEdges_insert G J x hxJ
      rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced, hxdegree] at hh
      change 2 * (G.induce (T : Set V)).edgeSet.ncard = _ at hh
      omega
    have hcross : pairCount G T A ≤ 5 := by
      unfold pairCount
      dsimp [T, J]
      rw [Finset.sum_insert hxJ, Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
      omega
    have hh := independent_six_triple_lower G hd A T hA hi hT hdis
    omega
  have hpartition : N.card + R.card = L.card := by
    exact Finset.card_filter_add_card_filter_not (G.Adj x)
  omega

/-- The combined number of one-trace and two-trace outside vertices is at
most five, counting a one-trace vertex in both categories. -/
theorem combined_low_trace_card_le_five (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hd : NineDense G) (A : Finset V) (hA : A.card = 6)
    (hi : G.IsIndepSet (A : Set V)) :
    (twoTraceVertices G A).card + (Erdos128SmallGraphs.thinVertices G A).card ≤ 5 := by
  classical
  let L := twoTraceVertices G A
  let T := Erdos128SmallGraphs.thinVertices G A
  change L.card + T.card ≤ 5
  have hL : L.card ≤ 5 := two_trace_card_le_five G hfree hd A hA hi
  have hT : T.card ≤ 2 := one_trace_card_le_two G hfree hd A hA hi
  by_cases hzero : T.card = 0
  · omega
  · by_cases hone : T.card = 1
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hh := two_trace_card_le_four_of_thin G hfree hd A hA hi hx
      change L.card ≤ 4 at hh
      omega
    · have htwo : T.card = 2 := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      have hsub : L ⊆ {x, y} := by
        intro z hz
        by_contra hn
        have hzx : x ≠ z := by intro he; subst z; exact hn (by simp)
        have hzy : y ≠ z := by intro he; subst z; exact hn (by simp)
        exact two_thin_no_other_low G hfree hd A hA hi hx hy hz hxy hzx hzy
      have hh := Finset.card_le_card hsub
      simp [hxy] at hh
      omega

open Classical in
/-- For an independent six-set, the twelve outside vertices send at least 31
edges into it.  If one outside vertex sees all six, there are at least 34. -/
theorem independent_six_cross_bounds (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G)
    (A : Finset V) (hA : A.card = 6) (hi : G.IsIndepSet (A : Set V)) :
    31 ≤ pairCount G (Finset.univ \ A) A ∧
    ∀ r ∉ A, degreeIn G A r = 6 → 34 ≤ pairCount G (Finset.univ \ A) A := by
  classical
  let B : Finset V := Finset.univ \ A
  let L := twoTraceVertices G A
  let T := Erdos128SmallGraphs.thinVertices G A
  have hB : B.card = 12 := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hV, hA]
  have hmax (I : Finset V) (hI : G.IsIndepSet (I : Set V)) : I.card ≤ A.card := by
    have hh := independent_card_le_six G hfree hV hd I hI
    omega
  have hlow : L.card + T.card ≤ 5 := combined_low_trace_card_le_five G hfree hd A hA hi
  have hpos (x : V) (hx : x ∈ B) : 1 ≤ degreeIn G A x := by
    exact Erdos128SmallGraphs.degreeIn_pos_of_max_independent G A hi hmax x
      (Finset.mem_sdiff.mp hx).2
  have hpoint (x : V) (hx : x ∈ B) :
      3 ≤ degreeIn G A x + (if degreeIn G A x ≤ 2 then 1 else 0) +
        (if degreeIn G A x ≤ 1 then 1 else 0) := by
    have hp := hpos x hx
    split_ifs <;> omega
  have hsumL : (∑ x ∈ B, if degreeIn G A x ≤ 2 then (1 : ℕ) else 0) = L.card := by
    rw [← Finset.sum_filter]
    simp [L, twoTraceVertices, B]
  have hsumT : (∑ x ∈ B, if degreeIn G A x ≤ 1 then (1 : ℕ) else 0) = T.card := by
    rw [← Finset.sum_filter]
    simp [T, Erdos128SmallGraphs.thinVertices, B]
  have hsum : 36 ≤ pairCount G B A + L.card + T.card := by
    have hh := Finset.sum_le_sum hpoint
    simpa [Finset.sum_add_distrib, pairCount, hB, hsumL, hsumT] using hh
  constructor
  · change 31 ≤ pairCount G B A
    omega
  · intro r hrA hrdegree
    change 34 ≤ pairCount G B A
    have hrB : r ∈ B := by simp [B, hrA]
    have hboost (x : V) (hx : x ∈ B) :
        3 + (if x = r then 3 else 0) ≤
          degreeIn G A x + (if degreeIn G A x ≤ 2 then 1 else 0) +
            (if degreeIn G A x ≤ 1 then 1 else 0) := by
      by_cases hxr : x = r
      · subst x
        simp [hrdegree]
      · simpa [hxr] using hpoint x hx
    have hr : (∑ x ∈ B, if x = r then (3 : ℕ) else 0) = 3 := by simp [hrB]
    have hsum' : 39 ≤ pairCount G B A + L.card + T.card := by
      have hh := Finset.sum_le_sum hboost
      simpa [Finset.sum_add_distrib, pairCount, hB, hsumL, hsumT, hr] using hh
    omega

open Classical in
/-- A putative counterexample must have maximum degree exactly six. -/
theorem exists_degree_six (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G) :
    ∃ v : V, G.degree v = 6 := by
  classical
  obtain ⟨A, hA, hi⟩ := independent_six_exists G hfree hV hd
  have hlo := (independent_six_cross_bounds G hfree hV hd A hA hi).1
  by_contra hn
  have hdeg (v : V) : G.degree v ≤ 5 := by
    have hh := degree_le_six G hfree hV hd v
    have hne : G.degree v ≠ 6 := fun h => hn ⟨v, h⟩
    omega
  have hcross := Erdos128SmallGraphs.pairCount_le_degree_sum G A (Finset.univ \ A)
  have hsum : (∑ v ∈ A, G.degree v) ≤ 30 := by
    calc
      _ ≤ ∑ _v ∈ A, 5 := Finset.sum_le_sum (fun v _ => hdeg v)
      _ = 30 := by simp [hA]
  omega

open Classical in
/-- At any degree-six root, the six neighbors have total degree at least 34. -/
theorem degree_six_root_neighbor_sum (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G) (r : V) (hr : G.degree r = 6) :
    34 ≤ ∑ v ∈ G.neighborFinset r, G.degree v := by
  classical
  let A := G.neighborFinset r
  have hA : A.card = 6 := by simp [A, hr]
  have hi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet r from SimpleGraph.coe_neighborFinset G r]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree r
  have hrA : r ∉ A := by simp [A]
  have hfilter : A.filter (G.Adj r) = A := by
    ext x
    simp [A, G.mem_neighborFinset]
  have hrtrace : degreeIn G A r = 6 := by simp [degreeIn, hfilter, hA]
  have hcross := (independent_six_cross_bounds G hfree hV hd A hA hi).2 r hrA hrtrace
  have hu := Erdos128SmallGraphs.pairCount_le_degree_sum G A (Finset.univ \ A)
  exact le_trans hcross hu

open Classical in
/-- Every neighbor of a degree-six vertex has degree at least four. -/
theorem degree_six_root_neighbor_degree_ge_four (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    {r a : V} (hr : G.degree r = 6) (hra : G.Adj r a) : 4 ≤ G.degree a := by
  classical
  by_contra hn
  let A := G.neighborFinset r
  have ha : a ∈ A := (G.mem_neighborFinset r a).mpr hra
  have hA : A.card = 6 := by simp [A, hr]
  have herase : (A.erase a).card = 5 := by simp [hA, ha]
  have hsum : (∑ v ∈ A.erase a, G.degree v) ≤ 30 := by
    calc
      _ ≤ ∑ _v ∈ A.erase a, 6 :=
        Finset.sum_le_sum (fun v _ => degree_le_six G hfree hV hd v)
      _ = 30 := by simp [herase]
  have he := Finset.sum_erase_add A (fun v => G.degree v) ha
  have hl := degree_six_root_neighbor_sum G hfree hV hd r hr
  change 34 ≤ ∑ v ∈ A, G.degree v at hl
  omega

open Classical in
/-- The strict nonneighbors of a vertex of degree at most three contain a
seven-set with at most three edges.  Adding the root produces a three-edge
(or sparser) eight-set, forcing at least 52 edges in the whole graph. -/
theorem fifty_two_edges_of_degree_le_three (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (v : V) (hv : G.degree v ≤ 3) : 52 ≤ G.edgeSet.ncard := by
  classical
  let B := Gᶜ.neighborFinset v
  have hB : 14 ≤ B.card := by
    change 14 ≤ (Gᶜ.neighborFinset v).card
    rw [SimpleGraph.card_neighborFinset_eq_degree, G.degree_compl]
    omega
  obtain ⟨W, hWB, hW⟩ := Finset.exists_subset_card_eq hB
  obtain ⟨S, hSW, hS, heS⟩ :=
    Erdos128Sixteen.seven_at_most_three_inside_fourteen G hfree W hW
  have hvS : v ∉ S := by
    intro hvS
    have hh : Gᶜ.Adj v v := (Gᶜ.mem_neighborFinset v v).mp (hWB (hSW hvS))
    exact Gᶜ.irrefl hh
  have hnon (x : V) (hx : x ∈ S) : ¬ G.Adj v x := by
    have hh : Gᶜ.Adj v x := (Gᶜ.mem_neighborFinset v x).mp (hWB (hSW hx))
    exact (SimpleGraph.compl_adj G v x).mp hh |>.2
  have hzero : degreeIn G S v = 0 := by
    unfold degreeIn
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx h
    exact hnon x hx h
  have hU : (insert v S).card = 8 := by rw [Finset.card_insert_of_notMem hvS, hS]
  have heU : (G.induce ((insert v S : Finset V) : Set V)).edgeSet.ncard ≤ 3 := by
    have hh := twiceEdges_insert G S v hvS
    rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_two_mul_induced, hzero] at hh
    omega
  exact (sparse_eight_forces_many_edges G hV hd (insert v S) hU).1 heU

open Classical in
/-- Every vertex of a putative counterexample has degree at least four.
A low-degree vertex forces 52 edges, and then must be adjacent to a
six-degree vertex; the six-root cross bound rules that out. -/
theorem degree_ge_four (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 18) (hd : NineDense G) (v : V) : 4 ≤ G.degree v := by
  classical
  by_contra hn
  have hv : G.degree v ≤ 3 := by omega
  have hedge := fifty_two_edges_of_degree_le_three G hfree hV hd v hv
  have hsumlow : 104 ≤ ∑ x : V, G.degree x := by
    have he : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hh := G.sum_degrees_eq_twice_card_edges
    rw [he] at hh
    omega
  have hneighbor : ∃ a : V, G.Adj v a ∧ G.degree a = 6 := by
    by_contra hnone
    have hnbr (x : V) (hx : G.Adj v x) : G.degree x ≤ 5 := by
      have hh := degree_le_six G hfree hV hd x
      have hne : G.degree x ≠ 6 := fun he => hnone ⟨x, hx, he⟩
      omega
    have hpoint (x : V) : G.degree x + (if x = v then 6 - G.degree v else 0) +
        (if G.Adj v x then 1 else 0) ≤ 6 := by
      by_cases hxv : x = v
      · subst x
        simp
        omega
      · by_cases ha : G.Adj v x
        · have hh := hnbr x ha
          simp [hxv, ha]
          omega
        · have hh := degree_le_six G hfree hV hd x
          simpa [hxv, ha] using hh
    have hpen0 : (∑ x : V, if x = v then 6 - G.degree v else 0) = 6 - G.degree v := by
      simp
    have hpen1 : (∑ x : V, if G.Adj v x then (1 : ℕ) else 0) = G.degree v := by
      rw [← degreeIn_univ G v]
      unfold degreeIn
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hh := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset V)) => hpoint x)
    simp only [Finset.sum_add_distrib] at hh
    rw [hpen0, hpen1] at hh
    have hconst : (∑ _x : V, (6 : ℕ)) = 108 := by simp [hV]
    rw [hconst] at hh
    omega
  obtain ⟨a, hva, ha⟩ := hneighbor
  have hh := degree_six_root_neighbor_degree_ge_four G hfree hV hd ha hva.symm
  omega

/-- The six-degree vertices of a putative counterexample. -/
noncomputable def sixDegreeVertices (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.degree v = 6)

open Classical in
@[simp] theorem mem_sixDegreeVertices (G : SimpleGraph V) (v : V) :
    v ∈ sixDegreeVertices G ↔ G.degree v = 6 := by
  classical
  simp [sixDegreeVertices]

open Classical in
/-- Each six-degree vertex has at least four six-degree neighbors. -/
theorem six_degree_has_four_six_neighbors (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (r : V) (hr : G.degree r = 6) : 4 ≤ degreeIn G (sixDegreeVertices G) r := by
  classical
  let A := G.neighborFinset r
  let H := sixDegreeVertices G
  let P := A.filter (fun v => G.degree v = 6)
  have hA : A.card = 6 := by simp [A, hr]
  have hP : P = H.filter (G.Adj r) := by
    ext x
    simp [P, H, sixDegreeVertices, A, G.mem_neighborFinset, and_comm]
  have hpoint (x : V) (hx : x ∈ A) :
      G.degree x ≤ 5 + (if G.degree x = 6 then 1 else 0) := by
    have hh := degree_le_six G hfree hV hd x
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum hpoint
  have hind : (∑ x ∈ A, if G.degree x = 6 then (1 : ℕ) else 0) = P.card := by
    rw [← Finset.sum_filter]
    simp [P]
  have hconst : (∑ _x ∈ A, (5 : ℕ)) = 30 := by simp [hA]
  simp only [Finset.sum_add_distrib] at hsum
  rw [hconst, hind] at hsum
  have hroot := degree_six_root_neighbor_sum G hfree hV hd r hr
  change 34 ≤ ∑ x ∈ A, G.degree x at hroot
  have hPsize : 4 ≤ P.card := by omega
  rw [hP] at hPsize
  exact hPsize

/-- There are at least eight six-degree vertices: two adjacent such vertices
have disjoint neighborhoods, each containing at least four of them. -/
theorem six_degree_vertices_card_ge_eight (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G) :
    8 ≤ (sixDegreeVertices G).card := by
  classical
  let H := sixDegreeVertices G
  change 8 ≤ H.card
  obtain ⟨r, hr⟩ := exists_degree_six G hfree hV hd
  have hrH := six_degree_has_four_six_neighbors G hfree hV hd r hr
  change 4 ≤ degreeIn G H r at hrH
  have hpos : 0 < (H.filter (G.Adj r)).card := by
    change 0 < degreeIn G H r
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have haH : a ∈ H := (Finset.mem_filter.mp ha).1
  have hra : G.Adj r a := (Finset.mem_filter.mp ha).2
  have ha6 : G.degree a = 6 := (mem_sixDegreeVertices G a).mp haH
  have haN := six_degree_has_four_six_neighbors G hfree hV hd a ha6
  have hh := degreeIn_add_le_of_adj G hfree H hra
  change 4 ≤ degreeIn G H r at hrH
  change 4 ≤ degreeIn G H a at haN
  omega

/-- In a hypothetical counterexample there are between 44 and 54 edges. -/
theorem edge_interval_forty_four_fifty_four (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G) :
    44 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 54 := by
  classical
  let H := sixDegreeVertices G
  have hH : 8 ≤ H.card := six_degree_vertices_card_ge_eight G hfree hV hd
  have hpoint (x : V) : 4 + (if x ∈ H then 2 else 0) ≤ G.degree x := by
    by_cases hx : x ∈ H
    · have hh : G.degree x = 6 := (mem_sixDegreeVertices G x).mp hx
      simp [hx, hh]
    · have hh := degree_ge_four G hfree hV hd x
      simpa [hx] using hh
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset V)) => hpoint x)
  simp only [Finset.sum_add_distrib] at hsum
  have hconst : (∑ _x : V, (4 : ℕ)) = 72 := by simp [hV]
  have hhigh : (∑ x : V, if x ∈ H then (2 : ℕ) else 0) = 2 * H.card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [hconst, hhigh] at hsum
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hdegree := G.sum_degrees_eq_twice_card_edges
  rw [he] at hdegree
  have hu := (edge_interval G hfree hV hd).2
  constructor <;> omega

open Classical in
/-- Each pair of deleted vertices can be avoided by an eight-set with three
to five edges, every outside vertex has at least two neighbors into it, and
its ten-vertex complement has at least nine edges. -/
theorem sparse_eight_complement_structure (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    {x y : V} (hxy : x ≠ y) :
    ∃ S : Finset V, x ∉ S ∧ y ∉ S ∧ S.card = 8 ∧
      3 ≤ (G.induce (S : Set V)).edgeSet.ncard ∧
      (G.induce (S : Set V)).edgeSet.ncard ≤ 5 ∧
      (∀ z ∉ S, 2 ≤ degreeIn G S z) ∧
      (G.induce ((Sᶜ : Finset V) : Set V)).edgeSet.ncard ≥ 9 := by
  classical
  obtain ⟨S, hx, hy, hS, he⟩ := eight_at_most_five_avoiding_two G hfree hV hxy
  have hlo := eight_edges_at_least_three G hfree hV hd S hS
  have hdeg (z : V) (hz : z ∉ S) : 2 ≤ degreeIn G S z := by
    have hh := eight_insert_lower G hd S hS z hz
    omega
  have hC : (Sᶜ).card = 10 := by simp [Finset.card_compl, hV, hS]
  have hCe := ten_edges_at_least_nine G hd Sᶜ hC
  exact ⟨S, hx, hy, hS, hlo, he, hdeg, hCe⟩

omit [Fintype V] in
/-- Negating the integral dense-nine-set condition directly supplies the
sought nine-set with at most six edges. -/
theorem sparse_nine_of_not_nineDense (G : SimpleGraph V) (hn : ¬ NineDense G) :
    ∃ S : Set V, S.ncard = 9 ∧ (G.induce S).edgeSet.ncard ≤ 6 := by
  classical
  unfold NineDense at hn
  push Not at hn
  obtain ⟨S, hS, he⟩ := hn
  exact ⟨(S : Set V), by simpa using hS, by omega⟩

/-- The eighteen-vertex conclusion holds whenever the graph has an
independent seven-set. -/
theorem sparse_nine_of_independent_seven (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18)
    (A : Finset V) (hA : 7 ≤ A.card) (hi : G.IsIndepSet (A : Set V)) :
    ∃ S : Set V, S.ncard = 9 ∧ (G.induce S).edgeSet.ncard ≤ 6 := by
  apply sparse_nine_of_not_nineDense G
  intro hd
  have hh := independent_card_le_six G hfree hV hd A hi
  omega

/-- Also, the conclusion holds if every independent set has size at most
five.  The remaining independence case is exactly six. -/
theorem sparse_nine_of_independence_le_five (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18)
    (hfive : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ 5) :
    ∃ S : Set V, S.ncard = 9 ∧ (G.induce S).edgeSet.ncard ≤ 6 := by
  apply sparse_nine_of_not_nineDense G
  intro hd
  obtain ⟨A, hA, hi⟩ := independent_six_exists G hfree hV hd
  have hh := hfive A hi
  omega

open Classical in
/-- A partial order-18 theorem: the desired nine-set exists if there are at
most 43 edges, or a vertex of degree at most three, or maximum degree at most
five, or at most seven vertices of degree six. -/
theorem sparse_nine_of_structural_case (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18)
    (hcase : G.edgeSet.ncard ≤ 43 ∨ (∃ v : V, G.degree v ≤ 3) ∨
      (∀ v : V, G.degree v ≤ 5) ∨ (sixDegreeVertices G).card ≤ 7) :
    ∃ S : Set V, S.ncard = 9 ∧ (G.induce S).edgeSet.ncard ≤ 6 := by
  apply sparse_nine_of_not_nineDense G
  intro hd
  rcases hcase with he | hmin | hmax | hh
  · have hlo := (edge_interval_forty_four_fifty_four G hfree hV hd).1
    omega
  · obtain ⟨v, hv⟩ := hmin
    have hlo := degree_ge_four G hfree hV hd v
    omega
  · obtain ⟨v, hv⟩ := exists_degree_six G hfree hV hd
    have hu := hmax v
    omega
  · have hlo := six_degree_vertices_card_ge_eight G hfree hV hd
    omega

open Classical in
/-- The same partial result in the original exact floor-half formulation. -/
theorem sparse_floor_half_of_structural_case (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18)
    (hcase : G.edgeSet.ncard ≤ 43 ∨ (∃ v : V, G.degree v ≤ 3) ∨
      (∀ v : V, G.degree v ≤ 5) ∨ (sixDegreeVertices G).card ≤ 7) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hS, he⟩ := sparse_nine_of_structural_case G hfree hV hcase
  refine ⟨S, by simpa [hV] using hS, ?_⟩
  rw [hV]
  norm_num
  omega

omit [Fintype V] in
/-- Under nine-density, an independent four-set has at most four distinct
nonneighbors outside itself.  Five such nonneighbors, together with the
four-set, would span at most six edges by the triangle-free bound on five
vertices. -/
theorem independent_four_nonneighbors_card_le_four (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hd : NineDense G)
    (A U : Finset V) (hA : A.card = 4) (hi : G.IsIndepSet (A : Set V))
    (hdis : Disjoint A U) (hnon : ∀ x ∈ U, ∀ a ∈ A, ¬ G.Adj x a) :
    U.card ≤ 4 := by
  classical
  by_contra hn
  obtain ⟨T, hTU, hT⟩ := Finset.exists_subset_card_eq (show 5 ≤ U.card by omega)
  have hAT : Disjoint A T := hdis.mono_right hTU
  have hTedge : (G.induce (T : Set V)).edgeSet.ncard ≤ 6 := by
    have hh := triangleFree_twiceEdges_le G hfree T
    rw [twiceEdges_eq_two_mul_induced, hT] at hh
    omega
  have hcross : pairCount G T A = 0 := by
    unfold pairCount
    apply Finset.sum_eq_zero
    intro x hx
    unfold degreeIn
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro a ha hadj
    exact hnon x (hTU hx) a ha hadj
  have hsize : (A ∪ T).card = 9 := by
    rw [Finset.card_union_of_disjoint hAT, hA, hT]
  have hh := hd (A ∪ T) hsize
  have he := twiceEdges_union G A T hAT
  rw [twiceEdges_eq_two_mul_induced, twiceEdges_eq_zero_of_indep G A hi,
    twiceEdges_eq_two_mul_induced, pairCount_comm G A T, hcross] at he
  omega

/-- A putative eighteen-vertex counterexample contains no complete
bipartite subgraph with two independent sides of four vertices each. -/
theorem no_independent_four_four_complete (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G)
    (A B : Finset V) (hA : A.card = 4) (hB : B.card = 4)
    (hAi : G.IsIndepSet (A : Set V)) (hBi : G.IsIndepSet (B : Set V))
    (hdis : Disjoint A B) (hab : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : False := by
  classical
  let C : Finset V := (A ∪ B)ᶜ
  let X : Finset V := C.filter (fun x => ∀ a ∈ A, ¬ G.Adj x a)
  let Y : Finset V := C.filter (fun x => ∀ b ∈ B, ¬ G.Adj x b)
  have hC : C.card = 10 := by
    dsimp [C]
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdis, hA, hB, hV]
  have hAX : Disjoint A X := by
    apply Finset.disjoint_left.mpr
    intro a ha hax
    have hC := (Finset.mem_filter.mp hax).1
    have hn : a ∉ A ∪ B := by simpa [C] using hC
    exact hn (Finset.mem_union_left B ha)
  have hBY : Disjoint B Y := by
    apply Finset.disjoint_left.mpr
    intro b hb hby
    have hC := (Finset.mem_filter.mp hby).1
    have hn : b ∉ A ∪ B := by simpa [C] using hC
    exact hn (Finset.mem_union_right A hb)
  have hX : X.card ≤ 4 := independent_four_nonneighbors_card_le_four G hfree hd A X
    hA hAi hAX (fun x hx => (Finset.mem_filter.mp hx).2)
  have hY : Y.card ≤ 4 := independent_four_nonneighbors_card_le_four G hfree hd B Y
    hB hBi hBY (fun x hx => (Finset.mem_filter.mp hx).2)
  have hcover : C ⊆ X ∪ Y := by
    intro x hx
    by_cases hxA : ∀ a ∈ A, ¬ G.Adj x a
    · exact Finset.mem_union_left Y (Finset.mem_filter.mpr ⟨hx, hxA⟩)
    · push Not at hxA
      obtain ⟨a, ha, hxa⟩ := hxA
      have hxB : ∀ b ∈ B, ¬ G.Adj x b := by
        intro b hb hxb
        exact (G.isIndepSet_neighborSet_of_triangleFree hfree x) hxa hxb
          (fun he => by subst b; exact (Finset.disjoint_left.mp hdis) ha hb) (hab a ha b hb)
      exact Finset.mem_union_right X (Finset.mem_filter.mpr ⟨hx, hxB⟩)
  have hc := Finset.card_le_card hcover
  have hu := Finset.card_union_le X Y
  omega

/-- In fact there are at least nine degree-six vertices: eight would form
a forbidden complete bipartite four-by-four subgraph. -/
theorem six_degree_vertices_card_ge_nine (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G) :
    9 ≤ (sixDegreeVertices G).card := by
  classical
  let H := sixDegreeVertices G
  change 9 ≤ H.card
  have hlo : 8 ≤ H.card := six_degree_vertices_card_ge_eight G hfree hV hd
  by_contra hn
  have hH : H.card = 8 := by omega
  obtain ⟨r, hr⟩ := exists_degree_six G hfree hV hd
  let P := H.filter (G.Adj r)
  have hPlo : 4 ≤ P.card := six_degree_has_four_six_neighbors G hfree hV hd r hr
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have haH : a ∈ H := (Finset.mem_filter.mp ha).1
  have hra : G.Adj r a := (Finset.mem_filter.mp ha).2
  have ha6 : G.degree a = 6 := (mem_sixDegreeVertices G a).mp haH
  let Q := H.filter (G.Adj a)
  have hQlo : 4 ≤ Q.card := six_degree_has_four_six_neighbors G hfree hV hd a ha6
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hzP hzQ
    have hrz := (Finset.mem_filter.mp hzP).2
    have haz := (Finset.mem_filter.mp hzQ).2
    exact (G.isIndepSet_neighborSet_of_triangleFree hfree z) hrz.symm haz.symm hra.ne hra
  have hsub : P ∪ Q ⊆ H := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hPQ] at hcard
  have hP : P.card = 4 := by omega
  have hQ : Q.card = 4 := by omega
  have hfull : P ∪ Q = H := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_union_of_disjoint hPQ, hP, hQ, hH])
  have hPi : G.IsIndepSet (P : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree r)
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hQi : G.IsIndepSet (Q : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree a)
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hab (p : V) (hp : p ∈ P) (q : V) (hq : q ∈ Q) : G.Adj p q := by
    have hpH : p ∈ H := (Finset.mem_filter.mp hp).1
    have hp6 : G.degree p = 6 := (mem_sixDegreeVertices G p).mp hpH
    have hh := six_degree_has_four_six_neighbors G hfree hV hd p hp6
    change 4 ≤ degreeIn G H p at hh
    rw [← hfull, degreeIn_union G P Q p hPQ,
      degreeIn_zero_of_independent G P hPi p hp, zero_add] at hh
    have hfilter : (Q.filter (G.Adj p)).card = Q.card := by
      change 4 ≤ (Q.filter (G.Adj p)).card at hh
      have hu := degreeIn_le_card G Q p
      change (Q.filter (G.Adj p)).card ≤ Q.card at hu
      omega
    have heq : Q.filter (G.Adj p) = Q :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hm : q ∈ Q.filter (G.Adj p) := by rw [heq]; exact hq
    exact (Finset.mem_filter.mp hm).2
  exact no_independent_four_four_complete G hfree hV hd P Q hP hQ hPi hQi hPQ hab

/-- The edge interval improves again because there are at least nine vertices
of degree six. -/
theorem edge_interval_forty_five_fifty_four (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18) (hd : NineDense G) :
    45 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 54 := by
  classical
  let H := sixDegreeVertices G
  have hH : 9 ≤ H.card := six_degree_vertices_card_ge_nine G hfree hV hd
  have hpoint (x : V) : 4 + (if x ∈ H then 2 else 0) ≤ G.degree x := by
    by_cases hx : x ∈ H
    · have hh : G.degree x = 6 := (mem_sixDegreeVertices G x).mp hx
      simp [hx, hh]
    · have hh := degree_ge_four G hfree hV hd x
      simpa [hx] using hh
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset V)) => hpoint x)
  simp only [Finset.sum_add_distrib] at hs
  have hc : (∑ _x : V, (4 : ℕ)) = 72 := by simp [hV]
  have hhigh : (∑ x : V, if x ∈ H then (2 : ℕ) else 0) = 2 * H.card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [hc, hhigh] at hs
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hdegree := G.sum_degrees_eq_twice_card_edges
  rw [he] at hdegree
  have hu := (edge_interval G hfree hV hd).2
  constructor <;> omega

open Classical in
/-- Refined partial eighteen-vertex theorem: the desired witness exists if
there are at most 44 edges or at most eight vertices of degree six, in
addition to the low- and high-degree cases already proved. -/
theorem sparse_nine_of_refined_structural_case (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18)
    (hcase : G.edgeSet.ncard ≤ 44 ∨ (∃ v : V, G.degree v ≤ 3) ∨
      (∀ v : V, G.degree v ≤ 5) ∨ (sixDegreeVertices G).card ≤ 8) :
    ∃ S : Set V, S.ncard = 9 ∧ (G.induce S).edgeSet.ncard ≤ 6 := by
  apply sparse_nine_of_not_nineDense G
  intro hd
  rcases hcase with he | hmin | hmax | hh
  · have hlo := (edge_interval_forty_five_fifty_four G hfree hV hd).1
    omega
  · obtain ⟨v, hv⟩ := hmin
    have hlo := degree_ge_four G hfree hV hd v
    omega
  · obtain ⟨v, hv⟩ := exists_degree_six G hfree hV hd
    have hu := hmax v
    omega
  · have hlo := six_degree_vertices_card_ge_nine G hfree hV hd
    omega

open Classical in
/-- The refined partial result in the original exact floor-half formulation. -/
theorem sparse_floor_half_of_refined_structural_case (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 18)
    (hcase : G.edgeSet.ncard ≤ 44 ∨ (∃ v : V, G.degree v ≤ 3) ∨
      (∀ v : V, G.degree v ≤ 5) ∨ (sixDegreeVertices G).card ≤ 8) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨S, hS, he⟩ := sparse_nine_of_refined_structural_case G hfree hV hcase
  refine ⟨S, by simpa [hV] using hS, ?_⟩
  rw [hV]
  norm_num
  omega

end Erdos128Eighteen

#print axioms Erdos128Eighteen.independent_card_le_six
#print axioms Erdos128Eighteen.eight_at_most_five_avoiding_two
#print axioms Erdos128Eighteen.eight_set_global_edge_tradeoff
#print axioms Erdos128Eighteen.edges_at_least_thirty_eight_of_independent_six
#print axioms Erdos128Eighteen.edge_interval

#print axioms Erdos128Eighteen.independent_six_exists

#print axioms Erdos128Eighteen.independent_six_cross_bounds
#print axioms Erdos128Eighteen.degree_ge_four
#print axioms Erdos128Eighteen.edge_interval_forty_four_fifty_four
#print axioms Erdos128Eighteen.sparse_eight_complement_structure
#print axioms Erdos128Eighteen.sparse_nine_of_structural_case
#print axioms Erdos128Eighteen.sparse_floor_half_of_structural_case

#print axioms Erdos128Eighteen.independent_four_nonneighbors_card_le_four

#print axioms Erdos128Eighteen.no_independent_four_four_complete

#print axioms Erdos128Eighteen.six_degree_vertices_card_ge_nine
#print axioms Erdos128Eighteen.edge_interval_forty_five_fifty_four

#print axioms Erdos128Eighteen.sparse_nine_of_refined_structural_case
#print axioms Erdos128Eighteen.sparse_floor_half_of_refined_structural_case
