import Submission.Boundary
import Submission.LargeIndependence
import Submission.LowDensity
import Submission.MaxDegree

/-!
# Small orders for the exact Erdős 128 statement

This file works directly with the floor-half condition appearing in the problem
statement.  It does not import the problem specification.  Three elementary
Ramsey upper bounds are proved here for triangle-free graphs, with explicit finite
independent sets as witnesses.
-/

namespace Erdos128SmallGraphs

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V]

open Classical in
omit [Fintype V] in
/-- An independent set remains independent when a vertex with no neighbors in it
is inserted. -/
theorem indep_insert_of_no_neighbors (G : SimpleGraph V) (I : Finset V) (v : V)
    (hI : G.IsIndepSet (I : Set V)) (hno : ∀ w ∈ I, ¬ G.Adj v w) :
    G.IsIndepSet ((insert v I : Finset V) : Set V) := by
  classical
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact (hxy rfl).elim
  · exact hno y hy
  · exact fun h => hno x hx h.symm
  · exact hI hx hy hxy

omit [Fintype V] in
/-- In a triangle-free graph, every set of at least three vertices contains an
independent pair. -/
theorem indep_pair_in_of_card_ge_three (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (U : Finset V) (hU : 3 ≤ U.card) :
    ∃ I : Finset V, I ⊆ U ∧ I.card = 2 ∧ G.IsIndepSet (I : Set V) := by
  classical
  obtain ⟨T, hTU, hT⟩ := Finset.exists_subset_card_eq hU
  have hnot : ¬ G.IsClique (T : Set V) := by
    intro hc
    exact hfree T ⟨hc, hT⟩
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, hne, hnotadj⟩ := (G.not_isClique_iff).mp hnot
  have hne' : v ≠ w := by
    intro heq
    apply hne
    exact Subtype.ext heq
  refine ⟨{v, w}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hTU hv
    · exact hTU hw
  · simp [hne']
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hnotadj
    · exact fun h => hnotadj h.symm
    · exact (hxy rfl).elim

omit [Fintype V] in
/-- The upper bound `R(3,3) ≤ 6`, localized to an arbitrary vertex set. -/
theorem indep_three_in_of_card_ge_six (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (U : Finset V) (hU : 6 ≤ U.card) :
    ∃ I : Finset V, I ⊆ U ∧ I.card = 3 ∧ G.IsIndepSet (I : Set V) := by
  classical
  have hUnonempty : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hUnonempty
  let T := U.erase v
  let N := T.filter (G.Adj v)
  let M := T.filter (fun w => ¬ G.Adj v w)
  have hcards : N.card + M.card + 1 = U.card := by
    dsimp [N, M, T]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_add_one hv]
  have hNind : G.IsIndepSet (N : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree v)
    intro w hw
    exact (Finset.mem_filter.mp hw).2
  by_cases hN : 3 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN
    refine ⟨I, ?_, hIcard, Set.Pairwise.mono (by simpa using hIN) hNind⟩
    intro w hw
    have hwN := hIN hw
    have hwT : w ∈ T := (Finset.mem_filter.mp hwN).1
    exact (Finset.mem_erase.mp hwT).2
  · have hM : 3 ≤ M.card := by omega
    obtain ⟨I, hIM, hIcard, hIind⟩ := indep_pair_in_of_card_ge_three G hfree M hM
    have hvI : v ∉ I := by
      intro hvI
      have hvM := hIM hvI
      have hvT : v ∈ T := (Finset.mem_filter.mp hvM).1
      exact (Finset.mem_erase.mp hvT).1 rfl
    have hno : ∀ w ∈ I, ¬ G.Adj v w := by
      intro w hw
      exact (Finset.mem_filter.mp (hIM hw)).2
    refine ⟨insert v I, ?_, ?_, indep_insert_of_no_neighbors G I v hIind hno⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hv
      · have hwT : w ∈ T := (Finset.mem_filter.mp (hIM hw)).1
        exact (Finset.mem_erase.mp hwT).2
    · rw [Finset.card_insert_of_notMem hvI, hIcard]

theorem indep_three_of_card_ge_six (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : 6 ≤ Fintype.card V) :
    ∃ I : Finset V, I.card = 3 ∧ G.IsIndepSet (I : Set V) := by
  classical
  obtain ⟨I, _, hI, hi⟩ :=
    indep_three_in_of_card_ge_six G hfree Finset.univ (by simpa using hV)
  exact ⟨I, hI, hi⟩

/-- The upper bound `R(3,4) ≤ 9`.  If no four-set is independent, all degrees
are at most three, while the six-vertex Ramsey bound forces at most five
nonneighbors of any vertex.  Nine vertices would then all have degree three,
contradicting the handshaking lemma. -/
theorem indep_four_of_card_ge_nine (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : 9 ≤ Fintype.card V) :
    ∃ I : Finset V, I.card = 4 ∧ G.IsIndepSet (I : Set V) := by
  classical
  by_contra hn
  have hmax (I : Finset V) (hi : G.IsIndepSet (I : Set V)) : I.card ≤ 3 := by
    by_contra hbig
    have hfour : 4 ≤ I.card := by omega
    obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hfour
    have hj : G.IsIndepSet (J : Set V) := Set.Pairwise.mono (by simpa using hJI) hi
    exact hn ⟨J, hJ, hj⟩
  have hdeg (v : V) : G.degree v ≤ 3 := by
    have hi : G.IsIndepSet (G.neighborFinset v : Set V) := by
      rw [SimpleGraph.coe_neighborFinset]
      exact G.isIndepSet_neighborSet_of_triangleFree hfree v
    simpa using hmax (G.neighborFinset v) hi
  have hnondeg (v : V) : Gᶜ.degree v ≤ 5 := by
    by_contra hbig
    have hsix : 6 ≤ (Gᶜ.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨I, hI, hcard, hi⟩ :=
      indep_three_in_of_card_ge_six G hfree (Gᶜ.neighborFinset v) hsix
    have hvI : v ∉ I := by
      intro hvI
      have hvadj : Gᶜ.Adj v v := (Gᶜ.mem_neighborFinset v v).mp (hI hvI)
      exact Gᶜ.irrefl hvadj
    have hno : ∀ w ∈ I, ¬ G.Adj v w := by
      intro w hw
      have hadj : Gᶜ.Adj v w := (Gᶜ.mem_neighborFinset v w).mp (hI hw)
      exact (SimpleGraph.compl_adj G v w).mp hadj |>.2
    have hlarge := hmax (insert v I) (indep_insert_of_no_neighbors G I v hi hno)
    rw [Finset.card_insert_of_notMem hvI, hcard] at hlarge
    omega
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
  have hnine : Fintype.card V = 9 := by
    have h1 := hdeg v₀
    have h2 := hnondeg v₀
    have h3 := G.degree_compl (v := v₀)
    omega
  have hreg (v : V) : G.degree v = 3 := by
    have h1 := hdeg v
    have h2 := hnondeg v
    have h3 := G.degree_compl (v := v)
    omega
  have hsum : (∑ v : V, G.degree v) = 27 := by simp [hreg, hnine]
  have heven := G.sum_degrees_eq_twice_card_edges
  rw [hsum] at heven
  omega

/-- If `A` is a maximum independent set and there is room for one vertex
outside both `A` and the high-neighborhood set, `A` can be extended by one
vertex while adding at most `⌊|A|/2⌋` edges.  The high-neighborhood set is
independent in every triangle-free graph. -/
theorem extend_max_independent_by_one (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (A : Finset V) (hA : G.IsIndepSet (A : Set V))
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card)
    (hroom : 2 * A.card + 1 ≤ Fintype.card V) :
    ∃ S : Finset V, A ⊆ S ∧ S.card = A.card + 1 ∧
      2 * (G.induce (S : Set V)).edgeSet.ncard ≤ A.card := by
  classical
  obtain ⟨D, hD, hdis, hlow⟩ :=
    LargeIndependence.exists_low_neighbor_set G hfree A A hmax 1 (by omega)
  have hDpos : 0 < D.card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hDpos
  have hvA : v ∉ A := by
    intro hvA
    exact Finset.disjoint_left.mp hdis hvA hv
  have hdegree := hlow v hv
  have hcount : LargeIndependence.twiceEdges G (insert v A) =
      2 * LargeIndependence.degreeIn G A v := by
    rw [LargeIndependence.twiceEdges_insert G A v hvA,
      LargeIndependence.twiceEdges_eq_zero_of_indep G A hA]
    simp
  rw [LargeIndependence.twiceEdges_eq_two_mul_induced] at hcount
  refine ⟨insert v A, Finset.subset_insert v A, ?_, ?_⟩
  · exact Finset.card_insert_of_notMem hvA
  · omega

/-- The extension lemma as a sparse-floor-half criterion, including integral
rounding of the half-edge bound. -/
theorem sparse_half_of_max_independent_one_short (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (A : Finset V) (hA : G.IsIndepSet (A : Set V))
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card)
    (hsize : A.card + 1 = Fintype.card V / 2)
    (hroom : 2 * A.card + 1 ≤ Fintype.card V)
    (hbudget : 50 * (A.card / 2) ≤ Fintype.card V ^ 2) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨S, _, hS, hedge⟩ := extend_max_independent_by_one G hfree A hA hmax hroom
  refine ⟨(S : Set V), by simpa [hsize] using hS, ?_⟩
  have hr : (G.induce (S : Set V)).edgeSet.ncard ≤ A.card / 2 := by omega
  omega

/-- Eight vertices: every triangle-free graph has a four-set with at most one
edge.  In the non-independent case, a maximum independent triple is extended
by a vertex with at most one neighbor in the triple. -/
theorem eight_vertices_four_set_at_most_one_edge (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 8) :
    ∃ S : Set V, S.ncard = 4 ∧ (G.induce S).edgeSet.ncard ≤ 1 := by
  classical
  obtain ⟨A, hA, hmax⟩ := LargeIndependence.exists_maximum_independent_set G
  obtain ⟨I, hI, hi⟩ := indep_three_of_card_ge_six G hfree (by omega)
  have ha : 3 ≤ A.card := by have := hmax I hi; omega
  by_cases hlarge : 4 ≤ A.card
  · obtain ⟨S, hS, he⟩ := Erdos128MaxDegree.independent_subset_floor_half G A hA (by
        rw [hV]; norm_num; omega)
    exact ⟨S, by simpa [hV] using hS, by omega⟩
  · have hA3 : A.card = 3 := by omega
    obtain ⟨S, _, hS, he⟩ := extend_max_independent_by_one G hfree A hA hmax (by omega)
    refine ⟨(S : Set V), ?_, ?_⟩
    · simpa [hA3] using hS
    · omega

/-- Eleven vertices also suffice: `R(3,4) ≤ 9` gives an independent four-set,
which either extends to an independent five-set or can be enlarged with at
most two edges by the high-neighborhood argument. -/
theorem sparse_half_of_card_eq_eleven (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 11) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨A, hA, hmax⟩ := LargeIndependence.exists_maximum_independent_set G
  obtain ⟨I, hI, hi⟩ := indep_four_of_card_ge_nine G hfree (by omega)
  have ha : 4 ≤ A.card := by have := hmax I hi; omega
  by_cases hlarge : 5 ≤ A.card
  · obtain ⟨S, hS, he⟩ := Erdos128MaxDegree.independent_subset_floor_half G A hA (by
        rw [hV]; norm_num; omega)
    exact ⟨S, hS, by rw [he]; simp⟩
  · have hA4 : A.card = 4 := by omega
    apply sparse_half_of_max_independent_one_short G hfree A hA hmax
    · simp [hV, hA4]
    · omega
    · norm_num [hV, hA4]

/-- A concrete sparse set of exactly floor-half size exists for every
triangle-free graph of order at most eleven.  All quantities are natural
numbers, so this includes the empty graph and both parities. -/
theorem exists_sparse_floor_half_of_card_le_eleven (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V ≤ 11) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  by_cases hthree : Fintype.card V ≤ 3
  · have hk : Fintype.card V / 2 ≤ (Finset.univ : Finset V).card := by
      simp only [Finset.card_univ]
      omega
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hk
    have he := Erdos128LowDensity.induced_edges_eq_zero_of_card_lt_two G S (by omega)
    exact ⟨(S : Set V), by simpa using hS, by rw [he]; simp⟩
  by_cases hfive : Fintype.card V ≤ 5
  · obtain ⟨I, _, hI, hi⟩ :=
      indep_pair_in_of_card_ge_three G hfree Finset.univ (by simp; omega)
    obtain ⟨S, hS, he⟩ := Erdos128MaxDegree.independent_subset_floor_half G I hi (by omega)
    exact ⟨S, hS, by rw [he]; simp⟩
  by_cases hseven : Fintype.card V ≤ 7
  · obtain ⟨I, hI, hi⟩ := indep_three_of_card_ge_six G hfree (by omega)
    obtain ⟨S, hS, he⟩ := Erdos128MaxDegree.independent_subset_floor_half G I hi (by omega)
    exact ⟨S, hS, by rw [he]; simp⟩
  by_cases height : Fintype.card V = 8
  · obtain ⟨S, hS, he⟩ := eight_vertices_four_set_at_most_one_edge G hfree height
    refine ⟨S, by simpa [height] using hS, ?_⟩
    rw [height]
    norm_num
    omega
  by_cases hten : Fintype.card V ≤ 10
  · obtain ⟨I, hI, hi⟩ := indep_four_of_card_ge_nine G hfree (by omega)
    exact LargeIndependence.exists_sparse_floor_half_of_large_independence G hfree I hi (by omega)
  · exact sparse_half_of_card_eq_eleven G hfree (by omega)

/-- The exact floor-half Erdős 128 implication holds unconditionally for every
finite graph with at most eleven vertices. -/
theorem statement_for_card_le_eleven (G : SimpleGraph V) (hV : Fintype.card V ≤ 11) :
    (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro hdense hfree
  by_cases hsmall : Fintype.card V ≤ 5
  · exact Erdos128Boundary.statement_for_card_le_five G hsmall hdense hfree
  · obtain ⟨S, hS, he⟩ := exists_sparse_floor_half_of_card_le_eleven G hfree hV
    have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
    have h := hdense S hsize
    omega

/-- Any triangle-free graph satisfying the exact dense-floor-half hypothesis
must have at least twelve vertices. -/
theorem card_ge_twelve_of_dense_triangle_free (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    12 ≤ Fintype.card V := by
  by_contra h
  exact statement_for_card_le_eleven G (by omega) hdense hfree

/-- In a hypothetical triangle-free counterexample, *every* independent
set has size strictly less than two-fifths of the order. -/
theorem independent_set_bound_of_dense_triangle_free (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) :
    5 * I.card < 2 * Fintype.card V := by
  by_contra h
  exact LargeIndependence.not_floor_half_dense_of_large_independence G hfree I hi (by omega) hdense

open Classical in
/-- All vertex degrees in such a graph are below two-fifths of its order. -/
theorem degree_bound_of_dense_triangle_free (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) (v : V) :
    5 * G.degree v < 2 * Fintype.card V := by
  classical
  have hi : G.IsIndepSet (G.neighborFinset v : Set V) := by
    rw [SimpleGraph.coe_neighborFinset]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  simpa using independent_set_bound_of_dense_triangle_free G hfree hdense
    (G.neighborFinset v) hi

/-- The degree restriction with its exact integer rounding, summed over all
vertices. -/
theorem edge_upper_bound_of_dense_triangle_free (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    2 * G.edgeSet.ncard ≤
      Fintype.card V * ((2 * Fintype.card V - 1) / 5) := by
  classical
  have hdeg (v : V) : G.degree v ≤ (2 * Fintype.card V - 1) / 5 := by
    have h := degree_bound_of_dense_triangle_free G hfree hdense v
    omega
  have hsum : (∑ v : V, G.degree v) ≤
      Fintype.card V * ((2 * Fintype.card V - 1) / 5) := by
    calc
      _ ≤ ∑ _v : V, ((2 * Fintype.card V - 1) / 5) :=
        Finset.sum_le_sum (fun v _ => hdeg v)
      _ = _ := by simp
  have he : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  simpa [G.sum_degrees_eq_twice_card_edges, he] using hsum

/-- A convenient polynomial consequence of the rounded degree-sum bound. -/
theorem edge_upper_polynomial_of_dense_triangle_free (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    10 * G.edgeSet.ncard + Fintype.card V ≤ 2 * Fintype.card V ^ 2 := by
  have hu := edge_upper_bound_of_dense_triangle_free G hfree hdense
  have hpos := card_ge_twelve_of_dense_triangle_free G hfree hdense
  have hd : 5 * ((2 * Fintype.card V - 1) / 5) + 1 ≤ 2 * Fintype.card V := by omega
  have hmul := Nat.mul_le_mul_left (Fintype.card V) hd
  have hmul' := Nat.mul_le_mul_left 5 hu
  nlinarith

/-- A triangle-free counterexample would have strictly between `n²/12` and
`n²/5` edges.  The upper inequality improves the `2n²/9` density ceiling. -/
theorem density_interval_of_dense_triangle_free (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard ∧
      5 * G.edgeSet.ncard < Fintype.card V ^ 2 := by
  have hlo := (Erdos128MaxDegree.density_interval_of_floor_half_dense G hfree hdense).1
  have hu := edge_upper_polynomial_of_dense_triangle_free G hfree hdense
  have hn := card_ge_twelve_of_dense_triangle_free G hfree hdense
  constructor
  · exact hlo
  · nlinarith

/-- An exact finite-order density lower bound from the uniform average over
floor-half sets.  It keeps the integer rounding forced by strict density and
does not require triangle-freeness. -/
theorem edge_lower_bound_of_dense (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    (Fintype.card V).choose 2 * (Fintype.card V ^ 2 / 50 + 1) ≤
      (Fintype.card V / 2).choose 2 * G.edgeSet.ncard := by
  classical
  obtain ⟨s, hs, havg⟩ := Erdos128LowDensity.exists_induced_edges_le_average G
    (k := Fintype.card V / 2) (by omega)
  have hsize : 2 * (s : Set V).ncard + 1 ≥ Fintype.card V := by
    rw [Set.ncard_coe_finset, hs]
    omega
  have hd := hdense (s : Set V) hsize
  have hlower : Fintype.card V ^ 2 / 50 + 1 ≤ (G.induce (s : Set V)).edgeSet.ncard := by
    omega
  exact (Nat.mul_le_mul_left _ hlower).trans havg

/-- As a concrete finite-order restriction, a putative twelve-vertex
triangle-free counterexample would have between 14 and 24 edges inclusive. -/
theorem twelve_vertex_edge_restriction (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 12) :
    14 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 24 := by
  have hlower := edge_lower_bound_of_dense G hdense
  have hupper := edge_upper_bound_of_dense_triangle_free G hfree hdense
  rw [hV] at hlower hupper
  norm_num [Nat.choose] at hlower hupper
  omega

/-- A five-vertex set inducing at most two edges exists at order eleven. -/
theorem eleven_vertices_five_set_at_most_two_edges (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 11) :
    ∃ S : Set V, S.ncard = 5 ∧ (G.induce S).edgeSet.ncard ≤ 2 := by
  obtain ⟨S, hS, he⟩ := sparse_half_of_card_eq_eleven G hfree hV
  refine ⟨S, by simpa [hV] using hS, ?_⟩
  rw [hV] at he
  norm_num at he
  omega

/-- Outside vertices having at most one neighbor in a specified set. -/
noncomputable def thinVertices (G : SimpleGraph V) (A : Finset V) : Finset V := by
  classical
  exact (Finset.univ \ A).filter (fun v => LargeIndependence.degreeIn G A v ≤ 1)

@[simp] theorem mem_thinVertices (G : SimpleGraph V) (A : Finset V) (v : V) :
    v ∈ thinVertices G A ↔ v ∉ A ∧ LargeIndependence.degreeIn G A v ≤ 1 := by
  classical
  simp [thinVertices]

/-- If all six-sets in a twelve-vertex graph have more than two edges, then
the vertices outside an independent four-set with at most one neighbor inside
it are pairwise adjacent. -/
theorem thinVertices_clique_at_twelve (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 12) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 4) :
    G.IsClique (thinVertices G A : Set V) := by
  classical
  intro x hx y hy hxy
  have hx' := (mem_thinVertices G A x).mp hx
  have hy' := (mem_thinVertices G A y).mp hy
  by_contra hn
  have hyx : ¬ G.Adj y x := fun h => hn h.symm
  have hyB : y ∉ insert x A := by simp [hxy.symm, hy'.1]
  let B : Finset V := insert y (insert x A)
  have hB : B.card = 6 := by
    dsimp [B]
    rw [Finset.card_insert_of_notMem hyB, Finset.card_insert_of_notMem hx'.1, hcard]
  have ht : LargeIndependence.twiceEdges G B =
      2 * LargeIndependence.degreeIn G A x + 2 * LargeIndependence.degreeIn G A y := by
    dsimp [B]
    rw [LargeIndependence.twiceEdges_insert G (insert x A) y hyB,
      LargeIndependence.twiceEdges_insert G A x hx'.1,
      LargeIndependence.twiceEdges_eq_zero_of_indep G A hA,
      LargeIndependence.degreeIn_insert G A x y hx'.1]
    simp [hyx]
  rw [LargeIndependence.twiceEdges_eq_two_mul_induced] at ht
  have hs : 2 * (B : Set V).ncard + 1 ≥ Fintype.card V := by
    rw [Set.ncard_coe_finset, hB, hV]
    norm_num
  have he := hdense (B : Set V) hs
  rw [hV] at he
  norm_num at he
  omega

/-- In a triangle-free twelve-vertex graph satisfying the floor-half
density hypothesis, there are at most two thin vertices. -/
theorem thinVertices_card_le_two (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 12) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 4) :
    (thinVertices G A).card ≤ 2 := by
  classical
  by_contra h
  have hthree : 3 ≤ (thinVertices G A).card := by omega
  obtain ⟨I, hI, hIc⟩ := Finset.exists_subset_card_eq hthree
  have hcl := thinVertices_clique_at_twelve G hdense hV A hA hcard
  have hIcl : G.IsClique (I : Set V) := Set.Pairwise.mono (by simpa using hI) hcl
  exact hfree I ⟨hIcl, hIc⟩

omit [Fintype V] in
/-- Every vertex outside a maximum independent set has a neighbor in it. -/
theorem degreeIn_pos_of_max_independent (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V))
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card)
    (v : V) (hv : v ∉ A) : 1 ≤ LargeIndependence.degreeIn G A v := by
  classical
  by_contra h
  have hzero : LargeIndependence.degreeIn G A v = 0 := by omega
  have hno : ∀ w ∈ A, ¬ G.Adj v w := by
    intro w hw hadj
    have hw' : w ∈ A.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hw, hadj⟩
    have hp := Finset.card_pos.mpr ⟨w, hw'⟩
    unfold LargeIndependence.degreeIn at hzero
    omega
  have hbig := hmax (insert v A) (indep_insert_of_no_neighbors G A v hA hno)
  rw [Finset.card_insert_of_notMem hv] at hbig
  omega

open Classical in
/-- A vertex has no more neighbors inside a set than in the whole graph. -/
theorem degreeIn_le_degree (G : SimpleGraph V) (A : Finset V) (v : V) :
    LargeIndependence.degreeIn G A v ≤ G.degree v := by
  classical
  unfold LargeIndependence.degreeIn
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  exact (G.mem_neighborFinset v w).mpr (Finset.mem_filter.mp hw).2

open Classical in
/-- Counting from outside a maximum independent set: a thin vertex can save at
most one from the baseline of two cross-neighbors. -/
theorem thin_count_lower (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V))
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card) :
    2 * (Finset.univ \ A).card ≤
      LargeIndependence.pairCount G (Finset.univ \ A) A + (thinVertices G A).card := by
  classical
  let T : Finset V := Finset.univ \ A
  have hp (v : V) (hv : v ∈ T) :
      2 ≤ LargeIndependence.degreeIn G A v +
        (if LargeIndependence.degreeIn G A v ≤ 1 then 1 else 0) := by
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    have hn := degreeIn_pos_of_max_independent G A hA hmax v hvA
    split_ifs <;> omega
  have hs := Finset.sum_le_sum hp
  have hi : (∑ v ∈ T, if LargeIndependence.degreeIn G A v ≤ 1 then (1 : ℕ) else 0) =
      (thinVertices G A).card := by
    rw [← Finset.sum_filter]
    simp [thinVertices, T]
  have hs' : 2 * T.card ≤ LargeIndependence.pairCount G T A + (thinVertices G A).card := by
    simpa [Finset.sum_add_distrib, LargeIndependence.pairCount, hi, Nat.mul_comm] using hs
  exact hs'

open Classical in
/-- A vertex joined to all four points of the independent set contributes
two additional cross-neighbors over the same baseline. -/
theorem thin_count_lower_of_four (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V))
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card)
    (v : V) (hv : v ∉ A) (hdeg : LargeIndependence.degreeIn G A v = 4) :
    2 * (Finset.univ \ A).card + 2 ≤
      LargeIndependence.pairCount G (Finset.univ \ A) A + (thinVertices G A).card := by
  classical
  let T : Finset V := Finset.univ \ A
  have hvT : v ∈ T := by simp [T, hv]
  have hp (w : V) (hw : w ∈ T) :
      2 + (if w = v then 2 else 0) ≤ LargeIndependence.degreeIn G A w +
        (if LargeIndependence.degreeIn G A w ≤ 1 then 1 else 0) := by
    by_cases hwv : w = v
    · subst w
      simp [hdeg]
    · have hwA : w ∉ A := (Finset.mem_sdiff.mp hw).2
      have hn := degreeIn_pos_of_max_independent G A hA hmax w hwA
      simp only [hwv, ↓reduceIte, add_zero]
      split_ifs <;> omega
  have hs := Finset.sum_le_sum hp
  have hi : (∑ w ∈ T, if LargeIndependence.degreeIn G A w ≤ 1 then (1 : ℕ) else 0) =
      (thinVertices G A).card := by
    rw [← Finset.sum_filter]
    simp [thinVertices, T]
  have hs' : 2 * T.card + 2 ≤
      LargeIndependence.pairCount G T A + (thinVertices G A).card := by
    simpa [Finset.sum_add_distrib, LargeIndependence.pairCount, hi, Nat.mul_comm, hvT] using hs
  exact hs'

open Classical in
/-- Cross-neighbor pairs are bounded by the sum of the degrees on either side. -/
theorem pairCount_le_degree_sum (G : SimpleGraph V) (A T : Finset V) :
    LargeIndependence.pairCount G T A ≤ ∑ v ∈ A, G.degree v := by
  classical
  rw [LargeIndependence.pairCount_comm]
  unfold LargeIndependence.pairCount
  exact Finset.sum_le_sum (fun v _ => degreeIn_le_degree G T v)

/-- In a twelve-vertex candidate, no independent set has more than four
vertices. -/
theorem twelve_independent_set_card_le_four (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 12) (I : Finset V) (hi : G.IsIndepSet (I : Set V)) :
    I.card ≤ 4 := by
  have h := independent_set_bound_of_dense_triangle_free G hfree hdense I hi
  rw [hV] at h
  omega

open Classical in
/-- Every vertex of a twelve-vertex candidate has degree at most four. -/
theorem twelve_degree_le_four (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 12) (v : V) : G.degree v ≤ 4 := by
  have h := degree_bound_of_dense_triangle_free G hfree hdense v
  rw [hV] at h
  omega

open Classical in
/-- The thin-vertex count forces a vertex of degree four: otherwise an
independent four-set has too few cross-neighbors. -/
theorem twelve_exists_degree_four (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 12) : ∃ v : V, G.degree v = 4 := by
  classical
  obtain ⟨A, hcard, hA⟩ := indep_four_of_card_ge_nine G hfree (by omega)
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
    intro I hi
    have h := twelve_independent_set_card_le_four G hfree hdense hV I hi
    omega
  have hT : (Finset.univ \ A).card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hV, hcard]
  have hlo := thin_count_lower G A hA hmax
  have hthin := thinVertices_card_le_two G hfree hdense hV A hA hcard
  have hcross := pairCount_le_degree_sum G A (Finset.univ \ A)
  by_contra hn
  have hdeg3 (v : V) (hv : v ∈ A) : G.degree v ≤ 3 := by
    have hdeg := twelve_degree_le_four G hfree hdense hV v
    have hne : G.degree v ≠ 4 := fun he => hn ⟨v, he⟩
    omega
  have hsum : (∑ v ∈ A, G.degree v) ≤ 12 := by
    calc
      _ ≤ ∑ _v ∈ A, 3 := Finset.sum_le_sum hdeg3
      _ = 12 := by simp [hcard]
  rw [hT] at hlo
  omega

open Classical in
/-- Equality in the cross-neighbor count around a degree-four vertex forces
two thin vertices, degree four on its neighborhood, and exactly two
neighbors in that neighborhood for all other outside vertices. -/
theorem twelve_degree_four_structure (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 12) (v : V) (hv : G.degree v = 4)
    (A : Finset V) (hAeq : A = G.neighborFinset v) :
    (thinVertices G A).card = 2 ∧
      (∀ a ∈ A, G.degree a = 4) ∧
      (∀ z, z ∉ A → z ≠ v → z ∉ thinVertices G A →
        LargeIndependence.degreeIn G A z = 2) := by
  classical
  have hA : G.IsIndepSet (A : Set V) := by
    rw [hAeq, SimpleGraph.coe_neighborFinset]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hcard : A.card = 4 := by
    rw [hAeq, SimpleGraph.card_neighborFinset_eq_degree, hv]
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
    intro I hi
    have h := twelve_independent_set_card_le_four G hfree hdense hV I hi
    omega
  have hvA : v ∉ A := by rw [hAeq]; exact G.notMem_neighborFinset_self v
  have hvdeg : LargeIndependence.degreeIn G A v = 4 := by
    unfold LargeIndependence.degreeIn
    rw [Finset.filter_eq_self.mpr (by
      intro w hw
      rw [hAeq] at hw
      exact (G.mem_neighborFinset v w).mp hw)]
    exact hcard
  let T : Finset V := Finset.univ \ A
  have hvT : v ∈ T := by simp [T, hvA]
  have hT : T.card = 8 := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hV, hcard]
  have hlo := thin_count_lower_of_four G A hA hmax v hvA hvdeg
  change 2 * T.card + 2 ≤ LargeIndependence.pairCount G T A + (thinVertices G A).card at hlo
  have hthin := thinVertices_card_le_two G hfree hdense hV A hA hcard
  have hcross := pairCount_le_degree_sum G A T
  have hsumupper : (∑ w ∈ A, G.degree w) ≤ 16 := by
    calc
      _ ≤ ∑ _w ∈ A, 4 := Finset.sum_le_sum (fun w _ => twelve_degree_le_four G hfree hdense hV w)
      _ = 16 := by simp [hcard]
  have hthin_eq : (thinVertices G A).card = 2 := by omega
  have hcross_eq : LargeIndependence.pairCount G T A = 16 := by omega
  have hsum_eq : (∑ w ∈ A, G.degree w) = ∑ _w ∈ A, (4 : ℕ) := by
    have hc : (∑ _w ∈ A, (4 : ℕ)) = 16 := by simp [hcard]
    omega
  have hregular : ∀ a ∈ A, G.degree a = 4 :=
    (Finset.sum_eq_sum_iff_of_le (fun w _ => twelve_degree_le_four G hfree hdense hV w)).mp hsum_eq
  have hp (w : V) (hw : w ∈ T) :
      2 + (if w = v then 2 else 0) ≤ LargeIndependence.degreeIn G A w +
        (if LargeIndependence.degreeIn G A w ≤ 1 then 1 else 0) := by
    by_cases hwv : w = v
    · subst w
      simp [hvdeg]
    · have hwA : w ∉ A := (Finset.mem_sdiff.mp hw).2
      have hn := degreeIn_pos_of_max_independent G A hA hmax w hwA
      simp only [hwv, ↓reduceIte, add_zero]
      split_ifs <;> omega
  have hi : (∑ w ∈ T, if LargeIndependence.degreeIn G A w ≤ 1 then (1 : ℕ) else 0) =
      (thinVertices G A).card := by
    rw [← Finset.sum_filter]
    simp [thinVertices, T]
  have hdegSum : (∑ w ∈ T, LargeIndependence.degreeIn G A w) = 16 := by
    simpa [LargeIndependence.pairCount] using hcross_eq
  have hsum_eq' :
      (∑ w ∈ T, ((2 : ℕ) + (if w = v then 2 else 0))) =
      ∑ w ∈ T, (LargeIndependence.degreeIn G A w +
        (if LargeIndependence.degreeIn G A w ≤ 1 then 1 else 0)) := by
    have hl : (∑ w ∈ T, ((2 : ℕ) + (if w = v then 2 else 0))) = 18 := by
      simp [Finset.sum_add_distrib, hT, hvT]
    have hr : (∑ w ∈ T, (LargeIndependence.degreeIn G A w +
        (if LargeIndependence.degreeIn G A w ≤ 1 then 1 else 0))) = 18 := by
      simp [Finset.sum_add_distrib, hdegSum, hi, hthin_eq]
    omega
  have heach := (Finset.sum_eq_sum_iff_of_le hp).mp hsum_eq'
  refine ⟨hthin_eq, hregular, ?_⟩
  intro z hzA hzv hzthin
  have hzT : z ∈ T := by simp [T, hzA]
  have hznot : ¬ LargeIndependence.degreeIn G A z ≤ 1 := by
    intro hz
    exact hzthin ((mem_thinVertices G A z).mpr ⟨hzA, hz⟩)
  have he := heach z hzT
  simp [hzv, hznot] at he
  exact he.symm

/-- The twelve-vertex case: assuming every six-set has more than two edges
forces a degree-four neighborhood into an equality configuration.  Swapping a
thin vertex into that independent set produces two nonadjacent thin vertices,
contradicting density. -/
theorem not_floor_dense_of_card_eq_twelve (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 12) :
    ¬ (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) := by
  classical
  intro hdense
  obtain ⟨v, hv⟩ := twelve_exists_degree_four G hfree hdense hV
  let A : Finset V := G.neighborFinset v
  have hA : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hcard : A.card = 4 := by
    dsimp [A]
    exact hv
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
    intro I hi
    have h := twelve_independent_set_card_le_four G hfree hdense hV I hi
    omega
  obtain ⟨hthin, hregular, hother⟩ :=
    twelve_degree_four_structure G hfree hdense hV v hv A rfl
  have hcl := thinVertices_clique_at_twelve G hdense hV A hA hcard
  have hthinpos : 0 < (thinVertices G A).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hthinpos
  have hx' := (mem_thinVertices G A x).mp hx
  have hxpos := degreeIn_pos_of_max_independent G A hA hmax x hx'.1
  have hxone : LargeIndependence.degreeIn G A x = 1 := by omega
  have hvdeg : LargeIndependence.degreeIn G A v = 4 := by
    unfold LargeIndependence.degreeIn
    rw [Finset.filter_eq_self.mpr (by
      intro w hw
      exact (G.mem_neighborFinset v w).mp hw)]
    exact hcard
  have hxv : x ≠ v := by
    intro he
    subst x
    omega
  have hfilter : (A.filter (G.Adj x)).card = 1 := by
    simpa [LargeIndependence.degreeIn] using hxone
  have hfilterpos : 0 < (A.filter (G.Adj x)).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hfilterpos
  have haA : a ∈ A := (Finset.mem_filter.mp ha).1
  have hxa : G.Adj x a := (Finset.mem_filter.mp ha).2
  have hva : G.Adj v a := (G.mem_neighborFinset v a).mp haA
  have hrega : G.degree a = 4 := hregular a haA
  have hvN : v ∈ G.neighborFinset a := (G.mem_neighborFinset a v).mpr hva.symm
  have hxN : x ∈ G.neighborFinset a := (G.mem_neighborFinset a x).mpr hxa.symm
  have hxN' : x ∈ (G.neighborFinset a).erase v := Finset.mem_erase.mpr ⟨hxv, hxN⟩
  let Z : Finset V := ((G.neighborFinset a).erase v).erase x
  have hZ : Z.card = 2 := by
    dsimp [Z]
    rw [Finset.card_erase_of_mem hxN', Finset.card_erase_of_mem hvN,
      SimpleGraph.card_neighborFinset_eq_degree, hrega]
  have hZlarge : 1 < Z.card := by omega
  obtain ⟨z, hz, w, hw, hzw⟩ := Finset.one_lt_card.mp hZlarge
  have hdata (u : V) (hu : u ∈ Z) :
      u ∉ A ∧ u ≠ x ∧ G.Adj u a ∧ ¬ G.Adj u x ∧
        LargeIndependence.degreeIn G A u = 2 := by
    have hu1 := Finset.mem_erase.mp hu
    have hu2 := Finset.mem_erase.mp hu1.2
    have hau : G.Adj a u := (G.mem_neighborFinset a u).mp hu2.2
    have huA : u ∉ A := by
      intro huA
      exact hA haA huA hau.ne hau
    have hxu : ¬ G.Adj x u := by
      have hn := G.isIndepSet_neighborSet_of_triangleFree hfree a
      exact hn hxa.symm hau hu1.1.symm
    have huthin : u ∉ thinVertices G A := by
      intro hut
      exact hxu (hcl hx hut hu1.1.symm)
    have hudeg := hother u huA hu2.1 huthin
    exact ⟨huA, hu1.1, hau.symm, (fun h => hxu h.symm), hudeg⟩
  obtain ⟨hzA, hzx, hza, hzxno, hzdeg⟩ := hdata z hz
  obtain ⟨hwA, hwx, hwa, hwxno, hwdeg⟩ := hdata w hw
  let A' : Finset V := insert x (A.erase a)
  have hxAe : x ∉ A.erase a := by simp [hx'.1]
  have hno : ∀ b ∈ A.erase a, ¬ G.Adj x b := by
    intro b hb hxb
    have hb' : b ∈ A.filter (G.Adj x) := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hb).2, hxb⟩
    have hone : (A.filter (G.Adj x)).card ≤ 1 := by omega
    have heq : b = a := (Finset.card_le_one.mp hone) b hb' a ha
    exact (Finset.mem_erase.mp hb).1 heq
  have hA' : G.IsIndepSet (A' : Set V) := by
    have hi : G.IsIndepSet ((A.erase a : Finset V) : Set V) :=
      Set.Pairwise.mono (by intro b hb; exact (Finset.mem_erase.mp hb).2) hA
    exact indep_insert_of_no_neighbors G (A.erase a) x hi hno
  have hA'card : A'.card = 4 := by
    dsimp [A']
    rw [Finset.card_insert_of_notMem hxAe, Finset.card_erase_of_mem haA, hcard]
  have hcl' := thinVertices_clique_at_twelve G hdense hV A' hA' hA'card
  have hzA' : z ∉ A' := by simp [A', hzx, hzA]
  have hwA' : w ∉ A' := by simp [A', hwx, hwA]
  have hswap (u : V) (hua : G.Adj u a) (hux : ¬ G.Adj u x)
      (hu : LargeIndependence.degreeIn G A u = 2) :
      LargeIndependence.degreeIn G A' u = 1 := by
    have haerase : a ∉ A.erase a := by simp
    have h1 := LargeIndependence.degreeIn_insert G (A.erase a) a u haerase
    rw [Finset.insert_erase haA] at h1
    simp [hua] at h1
    have h2 := LargeIndependence.degreeIn_insert G (A.erase a) x u hxAe
    change LargeIndependence.degreeIn G A' u = _ at h2
    simp [hux] at h2
    omega
  have hzt : z ∈ thinVertices G A' :=
    (mem_thinVertices G A' z).mpr ⟨hzA', by rw [hswap z hza hzxno hzdeg]⟩
  have hwt : w ∈ thinVertices G A' :=
    (mem_thinVertices G A' w).mpr ⟨hwA', by rw [hswap w hwa hwxno hwdeg]⟩
  have hzwadj : G.Adj z w := hcl' hzt hwt hzw
  have hneigh := G.isIndepSet_neighborSet_of_triangleFree hfree a
  exact hneigh hza.symm hwa.symm hzw hzwadj

/-- Induced edge count is monotone under inclusion of finite vertex sets. -/
theorem induced_edge_count_mono (G : SimpleGraph V) (A B : Finset V) (hAB : A ⊆ B) :
    (G.induce (A : Set V)).edgeSet.ncard ≤ (G.induce (B : Set V)).edgeSet.ncard := by
  classical
  rw [Erdos128Boundary.induced_edges_as_filter, Erdos128Boundary.induced_edges_as_filter]
  apply Finset.card_le_card
  intro e he
  obtain ⟨he, hsub⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨he, hsub.trans hAB⟩

/-- Extract a six-vertex witness from the twelve-vertex implication. -/
theorem twelve_vertices_six_set_at_most_two_edges (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 12) :
    ∃ S : Set V, S.ncard = 6 ∧ (G.induce S).edgeSet.ncard ≤ 2 := by
  classical
  have hn := not_floor_dense_of_card_eq_twelve G hfree hV
  push Not at hn
  obtain ⟨S, hsize, he⟩ := hn
  let T : Finset V := S.toFinset
  have hTS : (T : Set V) = S := Set.coe_toFinset S
  have hTc : T.card = S.ncard := by rw [← Set.ncard_coe_finset, hTS]
  have hsix : 6 ≤ T.card := by rw [hV] at hsize; omega
  obtain ⟨U, hUT, hU⟩ := Finset.exists_subset_card_eq hsix
  have hmono := induced_edge_count_mono G U T hUT
  rw [hTS] at hmono
  refine ⟨(U : Set V), by simpa using hU, ?_⟩
  rw [hV] at he
  norm_num at he
  omega

/-- Every triangle-free graph of order at most twelve has an exactly
floor-half-sized induced subgraph with at most `n²/50` edges. -/
theorem exists_sparse_floor_half_of_card_le_twelve (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V ≤ 12) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_cases h11 : Fintype.card V ≤ 11
  · exact exists_sparse_floor_half_of_card_le_eleven G hfree h11
  · have h12 : Fintype.card V = 12 := by omega
    obtain ⟨S, hS, he⟩ := twelve_vertices_six_set_at_most_two_edges G hfree h12
    refine ⟨S, by simpa [h12] using hS, ?_⟩
    rw [h12]
    norm_num
    omega

/-- The exact Erdős 128 implication for all graphs of order at most twelve. -/
theorem statement_for_card_le_twelve (G : SimpleGraph V) (hV : Fintype.card V ≤ 12) :
    (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro hdense hfree
  obtain ⟨S, hS, he⟩ := exists_sparse_floor_half_of_card_le_twelve G hfree hV
  have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
  have h := hdense S hsize
  omega

/-- A triangle-free graph satisfying the exact dense-floor-half hypothesis has
at least thirteen vertices. -/
theorem card_ge_thirteen_of_dense_triangle_free (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    13 ≤ Fintype.card V := by
  by_contra h
  exact statement_for_card_le_twelve G (by omega) hdense hfree

/-- At order thirteen the exact average and rounded degree bound require a
hypothetical triangle-free counterexample to have 21 through 32 edges. -/
theorem thirteen_vertex_edge_restriction (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 13) :
    21 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 32 := by
  have hlower := edge_lower_bound_of_dense G hdense
  have hupper := edge_upper_bound_of_dense_triangle_free G hfree hdense
  rw [hV] at hlower hupper
  norm_num [Nat.choose] at hlower hupper
  omega

/-- At order thirteen, even an adjacent pair of thin vertices extends an
independent four-set to a six-set with at most three edges. -/
theorem thirteen_thin_card_le_one (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 13) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 4) :
    (thinVertices G A).card ≤ 1 := by
  classical
  by_contra h
  have hlarge : 1 < (thinVertices G A).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlarge
  have hx' := (mem_thinVertices G A x).mp hx
  have hy' := (mem_thinVertices G A y).mp hy
  have hyB : y ∉ insert x A := by simp [hxy.symm, hy'.1]
  let B : Finset V := insert y (insert x A)
  have hB : B.card = 6 := by
    dsimp [B]
    rw [Finset.card_insert_of_notMem hyB, Finset.card_insert_of_notMem hx'.1, hcard]
  have ht : LargeIndependence.twiceEdges G B ≤ 6 := by
    dsimp [B]
    rw [LargeIndependence.twiceEdges_insert G (insert x A) y hyB,
      LargeIndependence.twiceEdges_insert G A x hx'.1,
      LargeIndependence.twiceEdges_eq_zero_of_indep G A hA,
      LargeIndependence.degreeIn_insert G A x y hx'.1]
    split_ifs <;> omega
  rw [LargeIndependence.twiceEdges_eq_two_mul_induced] at ht
  have hs : 2 * (B : Set V).ncard + 1 ≥ Fintype.card V := by
    rw [Set.ncard_coe_finset, hB, hV]
  have he := hdense (B : Set V) hs
  rw [hV] at he
  norm_num at he
  omega

/-- The thirteen-vertex case follows from the high-neighbor extension when
`α = 5`, and from the thin-vertex count when `α = 4`. -/
theorem not_floor_dense_of_card_eq_thirteen (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : Fintype.card V = 13) :
    ¬ (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) := by
  classical
  intro hdense
  obtain ⟨A, hA, hmax⟩ := LargeIndependence.exists_maximum_independent_set G
  obtain ⟨I, hI, hi⟩ := indep_four_of_card_ge_nine G hfree (by omega)
  have hlo : 4 ≤ A.card := by have := hmax I hi; omega
  have hup : A.card ≤ 5 := by
    have h := independent_set_bound_of_dense_triangle_free G hfree hdense A hA
    rw [hV] at h
    omega
  by_cases h5 : 5 ≤ A.card
  · have hA5 : A.card = 5 := by omega
    obtain ⟨S, hS, he⟩ := sparse_half_of_max_independent_one_short G hfree A hA hmax
      (by simp [hA5, hV]) (by omega) (by norm_num [hA5, hV])
    have hs : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
    have hd := hdense S hs
    omega
  · have hA4 : A.card = 4 := by omega
    have hT : (Finset.univ \ A).card = 9 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hV, hA4]
    have hthin := thirteen_thin_card_le_one G hdense hV A hA hA4
    have hcount := thin_count_lower G A hA hmax
    have hcross := pairCount_le_degree_sum G A (Finset.univ \ A)
    have hdeg (v : V) : G.degree v ≤ 4 := by
      have hN : G.IsIndepSet (G.neighborFinset v : Set V) := by
        rw [SimpleGraph.coe_neighborFinset]
        exact G.isIndepSet_neighborSet_of_triangleFree hfree v
      have h := hmax (G.neighborFinset v) hN
      simpa [hA4] using h
    have hsum : (∑ v ∈ A, G.degree v) ≤ 16 := by
      calc
        _ ≤ ∑ _v ∈ A, 4 := Finset.sum_le_sum (fun v _ => hdeg v)
        _ = 16 := by simp [hA4]
    rw [hT] at hcount
    omega

/-- In a finite graph, failure of the floor-half density hypothesis always
has a witness of exactly floor-half size. -/
theorem sparse_floor_half_of_not_dense (G : SimpleGraph V)
    (hn : ¬ (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  push Not at hn
  obtain ⟨S, hsize, he⟩ := hn
  let T : Finset V := S.toFinset
  have hTS : (T : Set V) = S := Set.coe_toFinset S
  have hTc : T.card = S.ncard := by rw [← Set.ncard_coe_finset, hTS]
  have hhalf : Fintype.card V / 2 ≤ T.card := by omega
  obtain ⟨U, hUT, hU⟩ := Finset.exists_subset_card_eq hhalf
  have hmono := induced_edge_count_mono G U T hUT
  rw [hTS] at hmono
  refine ⟨(U : Set V), by simpa using hU, ?_⟩
  omega

/-- Every triangle-free graph of order at most thirteen has an exactly
floor-half-sized induced subgraph with at most `n²/50` edges. -/
theorem exists_sparse_floor_half_of_card_le_thirteen (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V ≤ 13) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_cases h12 : Fintype.card V ≤ 12
  · exact exists_sparse_floor_half_of_card_le_twelve G hfree h12
  · exact sparse_floor_half_of_not_dense G
      (not_floor_dense_of_card_eq_thirteen G hfree (by omega))

/-- The exact floor-half Erdős 128 implication for all graphs of order at most
thirteen. -/
theorem statement_for_card_le_thirteen (G : SimpleGraph V) (hV : Fintype.card V ≤ 13) :
    (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro hdense hfree
  obtain ⟨S, hS, he⟩ := exists_sparse_floor_half_of_card_le_thirteen G hfree hV
  have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
  have h := hdense S hsize
  omega

/-- A triangle-free graph satisfying the dense-floor-half hypothesis has at
least fourteen vertices. -/
theorem card_ge_fourteen_of_dense_triangle_free (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    14 ≤ Fintype.card V := by
  by_contra h
  exact statement_for_card_le_thirteen G (by omega) hdense hfree

/-- At order fourteen, exact averaging and the rounded degree bound restrict
any hypothetical triangle-free counterexample to 18 through 35 edges. -/
theorem fourteen_vertex_edge_restriction (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) :
    18 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 35 := by
  have hlower := edge_lower_bound_of_dense G hdense
  have hupper := edge_upper_bound_of_dense_triangle_free G hfree hdense
  rw [hV] at hlower hupper
  norm_num [Nat.choose] at hlower hupper
  omega

omit [Fintype V] in
/-- The nine-vertex Ramsey bound holds inside any specified vertex set. -/
theorem indep_four_in_of_card_ge_nine (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (U : Finset V) (hU : 9 ≤ U.card) :
    ∃ I : Finset V, I ⊆ U ∧ I.card = 4 ∧ G.IsIndepSet (I : Set V) := by
  classical
  let W : Set V := U
  have hcardW : Fintype.card W = U.card := by
    simp [W]
  have hfreeW : (G.induce W).CliqueFree 3 := by
    apply (G.cliqueFree_induce_iff W 3).mpr
    exact hfree.cliqueFreeOn
  obtain ⟨I, hI, hi⟩ := indep_four_of_card_ge_nine (G.induce W) hfreeW (by omega)
  let e : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let J : Finset V := I.map e
  have hJc : J.card = 4 := by simp [J, hI]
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

/-- The upper bound `R(3,5) ≤ 14`, using `R(3,4) ≤ 9` in a
non-neighborhood. -/
theorem indep_five_of_card_ge_fourteen (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hV : 14 ≤ Fintype.card V) :
    ∃ I : Finset V, I.card = 5 ∧ G.IsIndepSet (I : Set V) := by
  classical
  by_contra hn
  have hmax (I : Finset V) (hi : G.IsIndepSet (I : Set V)) : I.card ≤ 4 := by
    by_contra hbig
    have hfive : 5 ≤ I.card := by omega
    obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hfive
    have hj : G.IsIndepSet (J : Set V) := Set.Pairwise.mono (by simpa using hJI) hi
    exact hn ⟨J, hJ, hj⟩
  have hdeg (v : V) : G.degree v ≤ 4 := by
    have hi : G.IsIndepSet (G.neighborFinset v : Set V) := by
      rw [SimpleGraph.coe_neighborFinset]
      exact G.isIndepSet_neighborSet_of_triangleFree hfree v
    simpa using hmax (G.neighborFinset v) hi
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hnine : 9 ≤ (Gᶜ.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, G.degree_compl]
    have h := hdeg v
    omega
  obtain ⟨I, hI, hcard, hi⟩ :=
    indep_four_in_of_card_ge_nine G hfree (Gᶜ.neighborFinset v) hnine
  have hvI : v ∉ I := by
    intro hvI
    have hvadj : Gᶜ.Adj v v := (Gᶜ.mem_neighborFinset v v).mp (hI hvI)
    exact Gᶜ.irrefl hvadj
  have hno : ∀ w ∈ I, ¬ G.Adj v w := by
    intro w hw
    have hadj : Gᶜ.Adj v w := (Gᶜ.mem_neighborFinset v w).mp (hI hw)
    exact (SimpleGraph.compl_adj G v w).mp hadj |>.2
  have hlarge := hmax (insert v I) (indep_insert_of_no_neighbors G I v hi hno)
  rw [Finset.card_insert_of_notMem hvI, hcard] at hlarge
  omega

/-- At order fourteen, a hypothetical counterexample has independence number
exactly five. -/
theorem fourteen_maximum_independent_set (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) :
    ∃ A : Finset V, A.card = 5 ∧ G.IsIndepSet (A : Set V) ∧
      ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
  obtain ⟨A, hA, hi⟩ := indep_five_of_card_ge_fourteen G hfree (by omega)
  refine ⟨A, hA, hi, ?_⟩
  intro I hI
  have h := independent_set_bound_of_dense_triangle_free G hfree hdense I hI
  rw [hV] at h
  omega

/-- The independent-five-set rounding bound sharpens the order-fourteen edge
restriction to 24 through 35 edges. -/
theorem fourteen_vertex_edge_restriction_strong (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) :
    24 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 35 := by
  obtain ⟨A, hA, hi, _⟩ := fourteen_maximum_independent_set G hfree hdense hV
  obtain ⟨S, hS, hbound⟩ := Erdos128MaxDegree.independent_half_mul_bound G A hi
    (by omega) (by omega)
  have hs : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
  have he := hdense S hs
  rw [hV] at he hbound
  rw [hA] at hbound
  norm_num at he hbound
  have hupper := (fourteen_vertex_edge_restriction G hfree hdense hV).2
  omega

/-- In the same order-fourteen case the maximum degree must be four or five. -/
theorem fourteen_maximum_degree_restriction (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) :
    4 ≤ Erdos128MaxDegree.maximumDegree G ∧ Erdos128MaxDegree.maximumDegree G ≤ 5 := by
  have hm := (fourteen_vertex_edge_restriction_strong G hfree hdense hV).1
  have hsum := Erdos128MaxDegree.twice_edges_le_card_mul_maximumDegree G
  rw [hV] at hsum
  obtain ⟨_, A, _, hA, hi⟩ := Erdos128MaxDegree.exists_maximum_degree_neighborhood G hfree (by omega)
  have h := independent_set_bound_of_dense_triangle_free G hfree hdense A hi
  rw [hV, hA] at h
  constructor <;> omega

/-- The five-cycle witnesses that the upper bound `R(3,3) ≤ 6` is sharp. -/
theorem five_cycle_no_independent_triple :
    ∀ I : Finset (Fin 5), I.card = 3 →
      ¬ (SimpleGraph.cycleGraph 5).IsIndepSet (I : Set (Fin 5)) := by
  decide

/-- The Wagner graph (an eight-cycle with four opposite chords). -/
def wagnerGraph : SimpleGraph (Fin 8) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    i.val + 4 = j.val ∨ j.val + 4 = i.val ∨
    (i.val = 0 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 0)
  symm := ⟨by intro i j h; rcases h with h | h | h | h | h | h <;> omega⟩
  loopless := ⟨by intro i h; rcases h with h | h | h | h | h | h <;> omega⟩

instance : DecidableRel wagnerGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    i.val + 4 = j.val ∨ j.val + 4 = i.val ∨
    (i.val = 0 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 0)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The Wagner graph is triangle-free. -/
theorem wagnerGraph_triangle_free : wagnerGraph.CliqueFree 3 := by
  apply SimpleGraph.cliqueFinset_eq_empty_iff.mp
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Together with `indep_four_of_card_ge_nine`, this witnesses the sharpness
of `R(3,4) ≤ 9`. -/
theorem wagnerGraph_no_independent_four :
    ∀ I : Finset (Fin 8), I.card = 4 → ¬ wagnerGraph.IsIndepSet (I : Set (Fin 8)) := by
  decide

/-- At order thirteen a triangle-free graph has six vertices inducing at most
three edges. -/
theorem thirteen_vertices_six_set_at_most_three_edges (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hV : Fintype.card V = 13) :
    ∃ S : Set V, S.ncard = 6 ∧ (G.induce S).edgeSet.ncard ≤ 3 := by
  obtain ⟨S, hS, he⟩ := sparse_floor_half_of_not_dense G
    (not_floor_dense_of_card_eq_thirteen G hfree hV)
  refine ⟨S, by simpa [hV] using hS, ?_⟩
  rw [hV] at he
  norm_num at he
  omega

end Erdos128SmallGraphs

#print axioms Erdos128SmallGraphs.indep_three_in_of_card_ge_six
#print axioms Erdos128SmallGraphs.indep_four_of_card_ge_nine
#print axioms Erdos128SmallGraphs.extend_max_independent_by_one
#print axioms Erdos128SmallGraphs.eight_vertices_four_set_at_most_one_edge
#print axioms Erdos128SmallGraphs.eleven_vertices_five_set_at_most_two_edges
#print axioms Erdos128SmallGraphs.exists_sparse_floor_half_of_card_le_eleven
#print axioms Erdos128SmallGraphs.statement_for_card_le_eleven
#print axioms Erdos128SmallGraphs.independent_set_bound_of_dense_triangle_free
#print axioms Erdos128SmallGraphs.edge_upper_bound_of_dense_triangle_free
#print axioms Erdos128SmallGraphs.density_interval_of_dense_triangle_free
#print axioms Erdos128SmallGraphs.edge_lower_bound_of_dense
#print axioms Erdos128SmallGraphs.twelve_vertex_edge_restriction

#print axioms Erdos128SmallGraphs.thinVertices_clique_at_twelve
#print axioms Erdos128SmallGraphs.twelve_degree_four_structure
#print axioms Erdos128SmallGraphs.not_floor_dense_of_card_eq_twelve
#print axioms Erdos128SmallGraphs.twelve_vertices_six_set_at_most_two_edges
#print axioms Erdos128SmallGraphs.exists_sparse_floor_half_of_card_le_twelve
#print axioms Erdos128SmallGraphs.statement_for_card_le_twelve
#print axioms Erdos128SmallGraphs.card_ge_thirteen_of_dense_triangle_free
#print axioms Erdos128SmallGraphs.thirteen_vertex_edge_restriction

#print axioms Erdos128SmallGraphs.thirteen_thin_card_le_one
#print axioms Erdos128SmallGraphs.not_floor_dense_of_card_eq_thirteen

#print axioms Erdos128SmallGraphs.sparse_floor_half_of_not_dense
#print axioms Erdos128SmallGraphs.exists_sparse_floor_half_of_card_le_thirteen
#print axioms Erdos128SmallGraphs.statement_for_card_le_thirteen
#print axioms Erdos128SmallGraphs.card_ge_fourteen_of_dense_triangle_free
#print axioms Erdos128SmallGraphs.fourteen_vertex_edge_restriction

#print axioms Erdos128SmallGraphs.indep_four_in_of_card_ge_nine
#print axioms Erdos128SmallGraphs.indep_five_of_card_ge_fourteen

#print axioms Erdos128SmallGraphs.fourteen_maximum_independent_set
#print axioms Erdos128SmallGraphs.fourteen_vertex_edge_restriction_strong
#print axioms Erdos128SmallGraphs.fourteen_maximum_degree_restriction

#print axioms Erdos128SmallGraphs.five_cycle_no_independent_triple
#print axioms Erdos128SmallGraphs.wagnerGraph_triangle_free
#print axioms Erdos128SmallGraphs.wagnerGraph_no_independent_four
#print axioms Erdos128SmallGraphs.thirteen_vertices_six_set_at_most_three_edges
