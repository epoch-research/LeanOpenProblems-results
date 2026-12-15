import Submission.SmallGraphs

/-!
# Neighborhood structure at order fourteen

This file does not import the problem specification.  It studies the hypothetical
triangle-free graph in which every floor-half set is too dense.
-/

namespace Erdos128Fourteen

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V]

/-- Vertices outside `A` having at most two neighbors in `A`. -/
noncomputable def lowVertices (G : SimpleGraph V) (A : Finset V) : Finset V := by
  classical
  exact (Finset.univ \ A).filter (fun v => LargeIndependence.degreeIn G A v ≤ 2)

@[simp] theorem mem_lowVertices (G : SimpleGraph V) (A : Finset V) (v : V) :
    v ∈ lowVertices G A ↔ v ∉ A ∧ LargeIndependence.degreeIn G A v ≤ 2 := by
  classical
  simp [lowVertices]

/-- In a fourteen-vertex floor-half-dense graph, at most one vertex outside an
independent five-set has at most one neighbor in that set.  Two such vertices,
even if adjacent, would add at most three edges to the five-set. -/
theorem thin_card_le_one (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5) :
    (Erdos128SmallGraphs.thinVertices G A).card ≤ 1 := by
  classical
  by_contra h
  have hlarge : 1 < (Erdos128SmallGraphs.thinVertices G A).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlarge
  have hx' := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
  have hy' := (Erdos128SmallGraphs.mem_thinVertices G A y).mp hy
  have hyB : y ∉ insert x A := by simp [hxy.symm, hy'.1]
  let B : Finset V := insert y (insert x A)
  have hB : B.card = 7 := by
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
    norm_num
  have he := hdense (B : Set V) hs
  rw [hV] at he
  norm_num at he
  omega

open Classical in
/-- For every `a` in an independent five-set, at most two low vertices can
be adjacent to `a`.  Three of them are independent by triangle-freeness; after
replacing `a` by these three, one gets a seven-set with at most three edges. -/
theorem low_neighbors_at_most_two (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5) (a : V) (ha : a ∈ A) :
    (lowVertices G A |>.filter (G.Adj a)).card ≤ 2 := by
  classical
  let R := (lowVertices G A).filter (G.Adj a)
  by_contra hn
  change ¬ R.card ≤ 2 at hn
  have hthree : 3 ≤ R.card := by omega
  obtain ⟨D, hDR, hD⟩ := Finset.exists_subset_card_eq hthree
  let B := A.erase a
  have hBcard : B.card = 4 := by
    dsimp [B]
    rw [Finset.card_erase_of_mem ha, hcard]
  have hBind : G.IsIndepSet (B : Set V) :=
    Set.Pairwise.mono (by simp [B]) hA
  have hRind : G.IsIndepSet (R : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree a)
    intro v hv
    exact (Finset.mem_filter.mp hv).2
  have hDind : G.IsIndepSet (D : Set V) :=
    Set.Pairwise.mono (by simpa using hDR) hRind
  have hDout (v : V) (hv : v ∈ D) : v ∉ A := by
    have hvR : v ∈ R := hDR hv
    exact ((mem_lowVertices G A v).mp (Finset.mem_filter.mp hvR).1).1
  have hdis : Disjoint B D := by
    apply Finset.disjoint_left.mpr
    intro v hvB hvD
    exact hDout v hvD (Finset.mem_of_mem_erase hvB)
  have hdeg (v : V) (hv : v ∈ D) : LargeIndependence.degreeIn G B v ≤ 1 := by
    have hvR : v ∈ R := hDR hv
    have hvl : LargeIndependence.degreeIn G A v ≤ 2 :=
      ((mem_lowVertices G A v).mp (Finset.mem_filter.mp hvR).1).2
    have hva : G.Adj a v := (Finset.mem_filter.mp hvR).2
    have hdecomp : LargeIndependence.degreeIn G A v =
        1 + LargeIndependence.degreeIn G B v := by
      calc
        LargeIndependence.degreeIn G A v =
            LargeIndependence.degreeIn G (insert a B) v := by simp [B, ha]
        _ = (if G.Adj v a then 1 else 0) + LargeIndependence.degreeIn G B v := by
          apply LargeIndependence.degreeIn_insert
          simp [B]
        _ = 1 + LargeIndependence.degreeIn G B v := by rw [if_pos hva.symm]
    omega
  have hcross : LargeIndependence.pairCount G B D ≤ 3 := by
    rw [LargeIndependence.pairCount_comm]
    unfold LargeIndependence.pairCount
    calc
      (∑ v ∈ D, LargeIndependence.degreeIn G B v) ≤ ∑ _v ∈ D, (1 : ℕ) :=
        Finset.sum_le_sum hdeg
      _ = 3 := by simp [hD]
  have hE : LargeIndependence.twiceEdges G (B ∪ D) ≤ 6 := by
    rw [LargeIndependence.twiceEdges_union G B D hdis,
      LargeIndependence.twiceEdges_eq_zero_of_indep G B hBind,
      LargeIndependence.twiceEdges_eq_zero_of_indep G D hDind]
    omega
  rw [LargeIndependence.twiceEdges_eq_two_mul_induced] at hE
  have hS : (B ∪ D).card = 7 := by
    rw [Finset.card_union_of_disjoint hdis, hBcard, hD]
  have hs : 2 * ((B ∪ D : Finset V) : Set V).ncard + 1 ≥ Fintype.card V := by
    rw [Set.ncard_coe_finset, hS, hV]
    norm_num
  have he := hdense ((B ∪ D : Finset V) : Set V) hs
  rw [hV] at he
  norm_num at he
  omega

/-- A maximum independent five-set in a putative counterexample has between
four and five outside vertices with at most two neighbors in the set. -/
theorem low_card_bounds (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5)
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card) :
    4 ≤ (lowVertices G A).card ∧ (lowVertices G A).card ≤ 5 := by
  classical
  let L := lowVertices G A
  have hlower : 4 ≤ L.card := by
    obtain ⟨D, hD, hdis, hlow⟩ :=
      LargeIndependence.exists_low_neighbor_set G hfree A A hmax 4 (by omega)
    have hsub : D ⊆ L := by
      intro v hvD
      have hvA : v ∉ A := by
        intro hvA
        exact Finset.disjoint_left.mp hdis hvA hvD
      apply (mem_lowVertices G A v).mpr
      refine ⟨hvA, ?_⟩
      have h := hlow v hvD
      omega
    have := Finset.card_le_card hsub
    omega
  have hthin := thin_card_le_one G hdense hV A hA hcard
  have hp (v : V) (hv : v ∈ L) :
      2 ≤ LargeIndependence.degreeIn G A v +
        (if LargeIndependence.degreeIn G A v ≤ 1 then 1 else 0) := by
    have hvA : v ∉ A := ((mem_lowVertices G A v).mp hv).1
    have hpos := Erdos128SmallGraphs.degreeIn_pos_of_max_independent G A hA hmax v hvA
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum hp
  have hthinSum :
      (∑ v ∈ L, if LargeIndependence.degreeIn G A v ≤ 1 then (1 : ℕ) else 0) ≤
        (Erdos128SmallGraphs.thinVertices G A).card := by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvL, hvdeg⟩ := Finset.mem_filter.mp hv
    exact (Erdos128SmallGraphs.mem_thinVertices G A v).mpr
      ⟨((mem_lowVertices G A v).mp hvL).1, hvdeg⟩
  have hsum' : 2 * L.card ≤ LargeIndependence.pairCount G L A +
      (∑ v ∈ L, if LargeIndependence.degreeIn G A v ≤ 1 then (1 : ℕ) else 0) := by
    simpa [Finset.sum_add_distrib, LargeIndependence.pairCount, Nat.mul_comm] using hsum
  have hcross : LargeIndependence.pairCount G L A ≤ 10 := by
    rw [LargeIndependence.pairCount_comm]
    unfold LargeIndependence.pairCount
    calc
      (∑ a ∈ A, LargeIndependence.degreeIn G L a) ≤ ∑ _a ∈ A, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro a ha
        simpa [LargeIndependence.degreeIn, L] using
          low_neighbors_at_most_two G hfree hdense hV A hA hcard a ha
      _ = 10 := by simp [hcard]
  constructor
  · exact hlower
  · change L.card ≤ 5
    omega

/-- The high-neighborhood set has size four or five.  Together with
`low_card_bounds`, this sharply restricts the trace structure on any maximum
independent five-set. -/
theorem high_card_bounds (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5)
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card) :
    4 ≤ (LargeIndependence.highNeighbors G A).card ∧
      (LargeIndependence.highNeighbors G A).card ≤ 5 := by
  classical
  have hhigh : LargeIndependence.highNeighbors G A =
      (Finset.univ \ A).filter (fun v => ¬ LargeIndependence.degreeIn G A v ≤ 2) := by
    ext v
    simp only [LargeIndependence.mem_highNeighbors, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, hcard]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨h₁, ?_⟩ <;> omega
  have hsplit : (lowVertices G A).card + (LargeIndependence.highNeighbors G A).card = 9 := by
    rw [hhigh]
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ \ A) (fun v => LargeIndependence.degreeIn G A v ≤ 2)
    change (lowVertices G A).card +
      ((Finset.univ \ A).filter (fun v => ¬ LargeIndependence.degreeIn G A v ≤ 2)).card = _ at h
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hV, hcard] at h
    exact h
  have hl := low_card_bounds G hfree hdense hV A hA hcard hmax
  omega


/-- Some low vertex with exactly two neighbors in `A` is adjacent to a high
vertex.  Otherwise the high set, together with an independent pair of such
low vertices, would give an independent set of at least six vertices. -/
theorem exists_high_low_edge (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5)
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card) :
    ∃ x y : V, x ∈ lowVertices G A ∧ LargeIndependence.degreeIn G A x = 2 ∧
      y ∈ LargeIndependence.highNeighbors G A ∧ G.Adj y x := by
  classical
  let L := lowVertices G A
  let T := Erdos128SmallGraphs.thinVertices G A
  let H := LargeIndependence.highNeighbors G A
  let R := L \ T
  have hTsub : T ⊆ L := by
    intro v hv
    have h := (Erdos128SmallGraphs.mem_thinVertices G A v).mp hv
    exact (mem_lowVertices G A v).mpr ⟨h.1, by omega⟩
  have hL := (low_card_bounds G hfree hdense hV A hA hcard hmax).1
  have hT := thin_card_le_one G hdense hV A hA hcard
  have hR : 3 ≤ R.card := by
    have heq := Finset.card_sdiff_of_subset hTsub
    change R.card = L.card - T.card at heq
    change 4 ≤ L.card at hL
    change T.card ≤ 1 at hT
    omega
  have hRdeg (v : V) (hv : v ∈ R) : LargeIndependence.degreeIn G A v = 2 := by
    have hvL : v ∈ L := (Finset.mem_sdiff.mp hv).1
    have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
    have hl := (mem_lowVertices G A v).mp hvL
    have hn : ¬ LargeIndependence.degreeIn G A v ≤ 1 := by
      intro h
      exact hvT ((Erdos128SmallGraphs.mem_thinVertices G A v).mpr ⟨hl.1, h⟩)
    omega
  obtain ⟨I, hIR, hI, hIind⟩ :=
    Erdos128SmallGraphs.indep_pair_in_of_card_ge_three G hfree R hR
  have hHind : G.IsIndepSet (H : Set V) :=
    LargeIndependence.highNeighbors_independent G hfree A
  have hHcard : 4 ≤ H.card := (high_card_bounds G hfree hdense hV A hA hcard hmax).1
  by_contra hn
  push Not at hn
  have hcross (y : V) (hy : y ∈ H) (x : V) (hx : x ∈ I) : ¬ G.Adj y x := by
    have hxR := hIR hx
    have hxL : x ∈ lowVertices G A := (Finset.mem_sdiff.mp hxR).1
    exact hn x y hxL (hRdeg x hxR) hy
  have hdis : Disjoint H I := by
    apply Finset.disjoint_left.mpr
    intro v hvH hvI
    have hvH' := (LargeIndependence.mem_highNeighbors G A v).mp hvH
    have hvR := hIR hvI
    have hdeg := hRdeg v hvR
    rw [hcard] at hvH'
    omega
  have hUind : G.IsIndepSet ((H ∪ I : Finset V) : Set V) := by
    intro x hx y hy hne hadj
    simp only [Finset.mem_coe, Finset.mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hHind hx hy hne hadj
    · exact hcross x hx y hy hadj
    · exact hcross y hy x hx hadj.symm
    · exact hIind hx hy hne hadj
  have hbound := hmax (H ∪ I) hUind
  rw [Finset.card_union_of_disjoint hdis, hI, hcard] at hbound
  omega

/-- Along an edge from a high vertex to a vertex with two `A`-neighbors,
the high vertex has exactly three `A`-neighbors. -/
theorem high_low_edge_degree (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (A : Finset V) (hcard : A.card = 5) {x y : V}
    (hy : y ∈ LargeIndependence.highNeighbors G A)
    (hx : LargeIndependence.degreeIn G A x = 2) (hyx : G.Adj y x) :
    LargeIndependence.degreeIn G A y = 3 := by
  have hhigh := (LargeIndependence.mem_highNeighbors G A y).mp hy
  have hsum := LargeIndependence.degreeIn_add_le_of_adj G hfree A hyx
  rw [hcard] at hhigh hsum
  omega


/-- Along such an edge, the traces on the independent five-set are
complements: each vertex of `A` is adjacent to exactly one endpoint. -/
theorem high_low_edge_complementary_traces (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (A : Finset V) (hcard : A.card = 5) {x y : V}
    (hy : y ∈ LargeIndependence.highNeighbors G A)
    (hx : LargeIndependence.degreeIn G A x = 2) (hyx : G.Adj y x) :
    ∀ a ∈ A, (G.Adj y a ↔ ¬ G.Adj x a) := by
  classical
  let P := A.filter (G.Adj x)
  let Q := A.filter (G.Adj y)
  have hP : P.card = 2 := by simpa [P, LargeIndependence.degreeIn] using hx
  have hdy := high_low_edge_degree G hfree A hcard hy hx hyx
  have hQ : Q.card = 3 := by simpa [Q, LargeIndependence.degreeIn] using hdy
  have hnotboth (a : V) (hxa : G.Adj x a) (hya : G.Adj y a) : False := by
    have hi := G.isIndepSet_neighborSet_of_triangleFree hfree a
    exact hi hya.symm hxa.symm hyx.ne hyx
  have hdis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro a haP haQ
    exact hnotboth a (Finset.mem_filter.mp haP).2 (Finset.mem_filter.mp haQ).2
  have hsub : P ∪ Q ⊆ A := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (Finset.mem_filter.mp ha).1
    · exact (Finset.mem_filter.mp ha).1
  have hU : P ∪ Q = A := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_union_of_disjoint hdis, hP, hQ, hcard]
  intro a ha
  constructor
  · intro hya hxa
    exact hnotboth a hxa hya
  · intro hxa
    have haU : a ∈ P ∪ Q := by simpa [hU] using ha
    rcases Finset.mem_union.mp haU with haP | haQ
    · exact (hxa (Finset.mem_filter.mp haP).2).elim
    · exact (Finset.mem_filter.mp haQ).2

open Classical in
/-- The high vertices improve the usual cross-edge lower bound by one each.
The bound is stated in integer, ordered-neighbor form. -/
theorem cross_lower_with_high_vertices (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5)
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card) :
    2 * (Finset.univ \ A).card + (LargeIndependence.highNeighbors G A).card ≤
      LargeIndependence.pairCount G (Finset.univ \ A) A +
        (Erdos128SmallGraphs.thinVertices G A).card := by
  classical
  let T : Finset V := Finset.univ \ A
  have hp (v : V) (hv : v ∈ T) :
      2 + (if A.card < 2 * LargeIndependence.degreeIn G A v then 1 else 0) ≤
        LargeIndependence.degreeIn G A v +
          (if LargeIndependence.degreeIn G A v ≤ 1 then 1 else 0) := by
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    have hpos := Erdos128SmallGraphs.degreeIn_pos_of_max_independent G A hA hmax v hvA
    rw [hcard]
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum hp
  have hh : (∑ v ∈ T, if A.card < 2 * LargeIndependence.degreeIn G A v then (1 : ℕ) else 0) =
      (LargeIndependence.highNeighbors G A).card := by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rfl
  have ht : (∑ v ∈ T, if LargeIndependence.degreeIn G A v ≤ 1 then (1 : ℕ) else 0) =
      (Erdos128SmallGraphs.thinVertices G A).card := by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rfl
  have hsum' : 2 * T.card +
      (∑ v ∈ T, if A.card < 2 * LargeIndependence.degreeIn G A v then (1 : ℕ) else 0) ≤
      (∑ v ∈ T, LargeIndependence.degreeIn G A v) +
      (∑ v ∈ T, if LargeIndependence.degreeIn G A v ≤ 1 then (1 : ℕ) else 0) := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using hsum
  rw [hh, ht] at hsum'
  exact hsum' 

open Classical in
/-- Every maximum independent five-set in a putative fourteen-vertex
counterexample has at least 21 edges leaving it. -/
theorem cross_edges_at_least_twenty_one (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5)
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card) :
    21 ≤ LargeIndependence.pairCount G (Finset.univ \ A) A := by
  classical
  have hout : (Finset.univ \ A).card = 9 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hV, hcard]
  have hc := cross_lower_with_high_vertices G A hA hcard hmax
  have hh := (high_card_bounds G hfree hdense hV A hA hcard hmax).1
  have ht := thin_card_le_one G hdense hV A hA hcard
  omega

open Classical in
/-- In fact maximum degree four is impossible: every maximum independent
five-set in the putative graph contains a vertex of degree exactly five. -/
theorem degree_five_in_every_maximum_independent_five_set (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5)
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card) :
    ∃ a ∈ A, G.degree a = 5 := by
  classical
  by_contra hn
  push Not at hn
  have hdeg (a : V) (ha : a ∈ A) : G.degree a ≤ 4 := by
    have h := Erdos128SmallGraphs.degree_bound_of_dense_triangle_free G hfree hdense a
    rw [hV] at h
    have hne := hn a ha
    omega
  have hsum : (∑ a ∈ A, G.degree a) ≤ 20 := by
    calc
      _ ≤ ∑ _a ∈ A, 4 := Finset.sum_le_sum hdeg
      _ = 20 := by simp [hcard]
  have hcross := cross_edges_at_least_twenty_one G hfree hdense hV A hA hcard hmax
  have hle := Erdos128SmallGraphs.pairCount_le_degree_sum G A (Finset.univ \ A)
  omega


/-- Outside vertices adjacent to `a` whose traces on `A` lie inside `T`. -/
noncomputable def traceCluster (G : SimpleGraph V) (A T : Finset V) (a : V) : Finset V := by
  classical
  exact (Finset.univ \ A).filter
    (fun v => G.Adj a v ∧ ∀ b ∈ A \ T, ¬ G.Adj v b)

open Classical in
@[simp] theorem mem_traceCluster (G : SimpleGraph V) (A T : Finset V) (a v : V) :
    v ∈ traceCluster G A T a ↔
      v ∉ A ∧ G.Adj a v ∧ ∀ b ∈ A \ T, ¬ G.Adj v b := by
  classical
  simp [traceCluster]

/-- A general trace-replacement principle: in a triangle-free graph, the
outside vertices with a fixed common neighbor and all traces contained in
`T ⊆ A` are at most `|T|`, whenever `A` is a maximum independent set.
Indeed, those vertices together with `A \ T` form an independent set. -/
theorem traceCluster_card_le (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (A T : Finset V) (a : V) (hTA : T ⊆ A)
    (hA : G.IsIndepSet (A : Set V))
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card) :
    (traceCluster G A T a).card ≤ T.card := by
  classical
  let B := A \ T
  let D := traceCluster G A T a
  have hBind : G.IsIndepSet (B : Set V) :=
    Set.Pairwise.mono (by simp [B]) hA
  have hDind : G.IsIndepSet (D : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree a)
    intro v hv
    exact ((mem_traceCluster G A T a v).mp hv).2.1
  have hdis : Disjoint B D := by
    apply Finset.disjoint_left.mpr
    intro v hvB hvD
    exact ((mem_traceCluster G A T a v).mp hvD).1 (Finset.mem_sdiff.mp hvB).1
  have hUnion : G.IsIndepSet ((B ∪ D : Finset V) : Set V) := by
    intro x hx y hy hne hadj
    simp only [Finset.mem_coe, Finset.mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hBind hx hy hne hadj
    · exact ((mem_traceCluster G A T a y).mp hy).2.2 x hx hadj.symm
    · exact ((mem_traceCluster G A T a x).mp hx).2.2 y hy hadj
    · exact hDind hx hy hne hadj
  have hbound := hmax (B ∪ D) hUnion
  rw [Finset.card_union_of_disjoint hdis] at hbound
  have hBcard : B.card = A.card - T.card := Finset.card_sdiff_of_subset hTA
  have hle := Finset.card_le_card hTA
  change D.card ≤ T.card
  omega

/-- If a thin vertex and a two-neighbor vertex lie outside an independent
five-set, the seven-set density forces them to be adjacent. -/
theorem thin_adjacent_to_two_neighbor_vertex (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5) {x y : V}
    (hx : x ∈ Erdos128SmallGraphs.thinVertices G A)
    (hy : y ∈ lowVertices G A) (hydeg : LargeIndependence.degreeIn G A y = 2) :
    G.Adj x y := by
  classical
  have hx' := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
  have hy' := (mem_lowVertices G A y).mp hy
  have hxy : x ≠ y := by
    intro heq
    subst y
    omega
  have hyB : y ∉ insert x A := by simp [hxy.symm, hy'.1]
  let B : Finset V := insert y (insert x A)
  have hB : B.card = 7 := by
    dsimp [B]
    rw [Finset.card_insert_of_notMem hyB, Finset.card_insert_of_notMem hx'.1, hcard]
  by_contra hn
  have hyx : ¬ G.Adj y x := fun h => hn h.symm
  have ht : LargeIndependence.twiceEdges G B ≤ 6 := by
    dsimp [B]
    rw [LargeIndependence.twiceEdges_insert G (insert x A) y hyB,
      LargeIndependence.twiceEdges_insert G A x hx'.1,
      LargeIndependence.twiceEdges_eq_zero_of_indep G A hA,
      LargeIndependence.degreeIn_insert G A x y hx'.1, if_neg hyx]
    omega
  rw [LargeIndependence.twiceEdges_eq_two_mul_induced] at ht
  have hs : 2 * (B : Set V).ncard + 1 ≥ Fintype.card V := by
    rw [Set.ncard_coe_finset, hB, hV]
    norm_num
  have he := hdense (B : Set V) hs
  rw [hV] at he
  norm_num at he
  omega

open Classical in
/-- In the thin-vertex case all vertices having exactly two neighbors in `A`
are independent: they are all neighbors of the same thin vertex. -/
theorem two_neighbor_vertices_independent_of_thin (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5) {x : V}
    (hx : x ∈ Erdos128SmallGraphs.thinVertices G A) :
    G.IsIndepSet (((lowVertices G A).filter
      (fun y => LargeIndependence.degreeIn G A y = 2) : Finset V) : Set V) := by
  classical
  apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree x)
  intro y hy
  have hy' := Finset.mem_filter.mp hy
  exact thin_adjacent_to_two_neighbor_vertex G hdense hV A hA hcard hx hy'.1 hy'.2


/-- At order fourteen the low and high vertices partition the nine vertices
outside a five-set. -/
theorem low_high_card_sum (G : SimpleGraph V) (hV : Fintype.card V = 14)
    (A : Finset V) (hcard : A.card = 5) :
    (lowVertices G A).card + (LargeIndependence.highNeighbors G A).card = 9 := by
  classical
  have hhigh : LargeIndependence.highNeighbors G A =
      (Finset.univ \ A).filter (fun v => ¬ LargeIndependence.degreeIn G A v ≤ 2) := by
    ext v
    simp only [LargeIndependence.mem_highNeighbors, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, hcard]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨h₁, ?_⟩ <;> omega
  rw [hhigh]
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ \ A) (fun v => LargeIndependence.degreeIn G A v ≤ 2)
  change (lowVertices G A).card +
    ((Finset.univ \ A).filter (fun v => ¬ LargeIndependence.degreeIn G A v ≤ 2)).card = _ at h
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hV, hcard] at h
  exact h

/-- A thin vertex is adjacent to every other low vertex. -/
theorem thin_adjacent_to_other_low (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5) {x y : V}
    (hx : x ∈ Erdos128SmallGraphs.thinVertices G A)
    (hy : y ∈ lowVertices G A) (hyx : y ≠ x) : G.Adj x y := by
  have hy' := (mem_lowVertices G A y).mp hy
  have hthin := thin_card_le_one G hdense hV A hA hcard
  have hnot : ¬ LargeIndependence.degreeIn G A y ≤ 1 := by
    intro hsmall
    have hyt : y ∈ Erdos128SmallGraphs.thinVertices G A :=
      (Erdos128SmallGraphs.mem_thinVertices G A y).mpr ⟨hy'.1, hsmall⟩
    exact hyx (Finset.card_le_one.mp hthin y hyt x hx)
  have hydeg : LargeIndependence.degreeIn G A y = 2 := by omega
  exact thin_adjacent_to_two_neighbor_vertex G hdense hV A hA hcard hx hy hydeg

open Classical in
/-- Exact degree decomposition for a thin vertex.  All the other low
vertices are its neighbors, it has one neighbor in `A`, and its remaining
neighbors are precisely its high neighbors. -/
theorem thin_degree_formula (G : SimpleGraph V) (_hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5)
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card)
    {x : V} (hx : x ∈ Erdos128SmallGraphs.thinVertices G A) :
    G.degree x = (lowVertices G A).card +
      LargeIndependence.degreeIn G (LargeIndependence.highNeighbors G A) x := by
  classical
  let L := lowVertices G A
  let H := LargeIndependence.highNeighbors G A
  let P := A.filter (G.Adj x)
  let D := L.erase x
  let Q := H.filter (G.Adj x)
  have hx' := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
  have hxL : x ∈ L := (mem_lowVertices G A x).mpr ⟨hx'.1, by omega⟩
  have hpos := Erdos128SmallGraphs.degreeIn_pos_of_max_independent G A hA hmax x hx'.1
  have hxone : LargeIndependence.degreeIn G A x = 1 := by omega
  have hP : P.card = 1 := by simpa [P, LargeIndependence.degreeIn] using hxone
  have hD : D.card + 1 = L.card := Finset.card_erase_add_one hxL
  have hQ : Q.card = LargeIndependence.degreeIn G H x := rfl
  have hPD : Disjoint P D := by
    apply Finset.disjoint_left.mpr
    intro z hzP hzD
    have hzA : z ∈ A := (Finset.mem_filter.mp hzP).1
    have hzL : z ∈ L := (Finset.mem_erase.mp hzD).2
    exact ((mem_lowVertices G A z).mp hzL).1 hzA
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hzP hzQ
    have hzA : z ∈ A := (Finset.mem_filter.mp hzP).1
    have hzH : z ∈ H := (Finset.mem_filter.mp hzQ).1
    exact ((LargeIndependence.mem_highNeighbors G A z).mp hzH).1 hzA
  have hDQ : Disjoint D Q := by
    apply Finset.disjoint_left.mpr
    intro z hzD hzQ
    have hzL : z ∈ L := (Finset.mem_erase.mp hzD).2
    have hzH : z ∈ H := (Finset.mem_filter.mp hzQ).1
    have hl := (mem_lowVertices G A z).mp hzL
    have hh := (LargeIndependence.mem_highNeighbors G A z).mp hzH
    rw [hcard] at hh
    omega
  have hUQ : Disjoint (P ∪ D) Q := Finset.disjoint_union_left.mpr ⟨hPQ, hDQ⟩
  have hN : G.neighborFinset x = (P ∪ D) ∪ Q := by
    ext z
    constructor
    · intro hz
      have hzadj : G.Adj x z := (G.mem_neighborFinset x z).mp hz
      by_cases hzA : z ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hzA, hzadj⟩))
      · by_cases hzL : z ∈ L
        · have hzx : z ≠ x := hzadj.ne.symm
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hzx, hzL⟩))
        · have hbig : ¬ LargeIndependence.degreeIn G A z ≤ 2 := by
            intro h
            exact hzL ((mem_lowVertices G A z).mpr ⟨hzA, h⟩)
          have hzH : z ∈ H := (LargeIndependence.mem_highNeighbors G A z).mpr
            ⟨hzA, by rw [hcard]; omega⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzH, hzadj⟩)
    · intro hz
      apply (G.mem_neighborFinset x z).mpr
      rcases Finset.mem_union.mp hz with hz | hz
      · rcases Finset.mem_union.mp hz with hz | hz
        · exact (Finset.mem_filter.mp hz).2
        · obtain ⟨hzx, hzL⟩ := Finset.mem_erase.mp hz
          exact thin_adjacent_to_other_low G hdense hV A hA hcard hx hzL hzx
      · exact (Finset.mem_filter.mp hz).2
  have hcardN := congrArg Finset.card hN
  rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hUQ,
    Finset.card_union_of_disjoint hPD, hP, hQ] at hcardN
  change G.degree x = L.card + LargeIndependence.degreeIn G H x
  omega

open Classical in
/-- Every thin vertex in a putative order-fourteen graph has degree five.
Its number of neighbors in the high set is exactly `5 - |lowVertices|`. -/
theorem thin_vertex_degree_five (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5)
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card)
    {x : V} (hx : x ∈ Erdos128SmallGraphs.thinVertices G A) :
    G.degree x = 5 ∧
      LargeIndependence.degreeIn G (LargeIndependence.highNeighbors G A) x =
        5 - (lowVertices G A).card := by
  classical
  let H := LargeIndependence.highNeighbors G A
  let L := lowVertices G A
  have hdeg := Erdos128SmallGraphs.degree_bound_of_dense_triangle_free G hfree hdense x
  rw [hV] at hdeg
  have hf := thin_degree_formula G hfree hdense hV A hA hcard hmax hx
  have hl := low_card_bounds G hfree hdense hV A hA hcard hmax
  have hsum := low_high_card_sum G hV A hcard
  change L.card + H.card = 9 at hsum
  change 4 ≤ L.card ∧ L.card ≤ 5 at hl
  change G.degree x = L.card + LargeIndependence.degreeIn G H x at hf
  have hfive : G.degree x = 5 := by
    by_cases hL : L.card = 5
    · omega
    · have hH : H.card = 5 := by omega
      have hHi : G.IsIndepSet (H : Set V) :=
        LargeIndependence.highNeighbors_independent G hfree A
      have hHmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ H.card := by
        intro I hi
        have h := hmax I hi
        omega
      have hxH : x ∉ H := by
        intro hxH
        have hh := (LargeIndependence.mem_highNeighbors G A x).mp hxH
        have ht := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
        rw [hcard] at hh
        omega
      have hpos := Erdos128SmallGraphs.degreeIn_pos_of_max_independent G H hHi hHmax x hxH
      omega
  constructor
  · exact hfive
  · change LargeIndependence.degreeIn G H x = 5 - L.card
    omega

open Classical in
/-- The earlier two-valued maximum-degree restriction sharpens to `Δ = 5`. -/
theorem maximum_degree_eq_five (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) : Erdos128MaxDegree.maximumDegree G = 5 := by
  classical
  obtain ⟨A, hcard, hA, hmax⟩ :=
    Erdos128SmallGraphs.fourteen_maximum_independent_set G hfree hdense hV
  obtain ⟨a, _, ha⟩ :=
    degree_five_in_every_maximum_independent_five_set G hfree hdense hV A hA hcard hmax
  have hle : G.degree a ≤ Erdos128MaxDegree.maximumDegree G := by
    simpa [Erdos128MaxDegree.maximumDegree] using G.degree_le_maxDegree a
  have hu := (Erdos128SmallGraphs.fourteen_maximum_degree_restriction G hfree hdense hV).2
  omega


open Classical in
/-- If an outside vertex sees all five vertices of a maximum independent
five-set, it supplies two further cross edges beyond the high-vertex baseline. -/
theorem cross_lower_with_full_trace (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5)
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card)
    (v : V) (hv : v ∉ A) (hdeg : LargeIndependence.degreeIn G A v = 5) :
    2 * (Finset.univ \ A).card + (LargeIndependence.highNeighbors G A).card + 2 ≤
      LargeIndependence.pairCount G (Finset.univ \ A) A +
        (Erdos128SmallGraphs.thinVertices G A).card := by
  classical
  let T : Finset V := Finset.univ \ A
  have hvT : v ∈ T := by simp [T, hv]
  have hp (w : V) (hw : w ∈ T) :
      2 + (if A.card < 2 * LargeIndependence.degreeIn G A w then 1 else 0) +
        (if w = v then 2 else 0) ≤
      LargeIndependence.degreeIn G A w +
        (if LargeIndependence.degreeIn G A w ≤ 1 then 1 else 0) := by
    by_cases hwv : w = v
    · subst w
      simp [hcard, hdeg]
    · have hwA : w ∉ A := (Finset.mem_sdiff.mp hw).2
      have hpos := Erdos128SmallGraphs.degreeIn_pos_of_max_independent G A hA hmax w hwA
      simp only [hwv, ↓reduceIte, add_zero]
      rw [hcard]
      split_ifs <;> omega
  have hsum := Finset.sum_le_sum hp
  have hh : (∑ w ∈ T, if A.card < 2 * LargeIndependence.degreeIn G A w then (1 : ℕ) else 0) =
      (LargeIndependence.highNeighbors G A).card := by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rfl
  have ht : (∑ w ∈ T, if LargeIndependence.degreeIn G A w ≤ 1 then (1 : ℕ) else 0) =
      (Erdos128SmallGraphs.thinVertices G A).card := by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rfl
  have hsum' : 2 * T.card +
      (∑ w ∈ T, if A.card < 2 * LargeIndependence.degreeIn G A w then (1 : ℕ) else 0) + 2 ≤
      (∑ w ∈ T, LargeIndependence.degreeIn G A w) +
      (∑ w ∈ T, if LargeIndependence.degreeIn G A w ≤ 1 then (1 : ℕ) else 0) := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm,
      Finset.sum_ite_eq', hvT, ↓reduceIte] using hsum
  rw [hh, ht] at hsum'
  exact hsum'

open Classical in
/-- The cross-edge count at a full-trace root is at least 23, or at least 24
when the high set has five vertices. -/
theorem full_trace_cross_bound (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hcard : A.card = 5)
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card)
    (v : V) (hv : v ∉ A) (hdeg : LargeIndependence.degreeIn G A v = 5) :
    23 ≤ LargeIndependence.pairCount G (Finset.univ \ A) A ∧
      ((LargeIndependence.highNeighbors G A).card = 5 →
        24 ≤ LargeIndependence.pairCount G (Finset.univ \ A) A) := by
  classical
  have hout : (Finset.univ \ A).card = 9 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hV, hcard]
  have hc := cross_lower_with_full_trace G A hA hcard hmax v hv hdeg
  have hh := (high_card_bounds G hfree hdense hV A hA hcard hmax).1
  have ht := thin_card_le_one G hdense hV A hA hcard
  constructor <;> omega


omit [Fintype V] in
/-- Ordered edge counts commute with injective pullback and finite-set image. -/
theorem twiceEdges_map {U : Type} (G : SimpleGraph V) (f : U ↪ V) (S : Finset U) :
    LargeIndependence.twiceEdges G (S.map f) =
      LargeIndependence.twiceEdges (G.comap f) S := by
  classical
  have hdeg (u : U) : LargeIndependence.degreeIn G (S.map f) (f u) =
      LargeIndependence.degreeIn (G.comap f) S u := by
    simp [LargeIndependence.degreeIn, Finset.filter_map]
  unfold LargeIndependence.twiceEdges LargeIndependence.pairCount
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl (fun u _ => hdeg u)

/-- If `W` has eight vertices and `v` is isolated from `W`, density of every
seven-set forces `G[W]` to have at least eight edges.  This is the exact
six-subset average `28·4 ≤ 15·e(G[W])`. -/
theorem eight_remainder_has_eight_edges (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (W : Finset V) (hW : W.card = 8)
    (v : V) (hv : v ∉ W) (hno : ∀ w ∈ W, ¬ G.Adj v w) :
    8 ≤ (G.induce (W : Set V)).edgeSet.ncard := by
  classical
  let J := G.induce (W : Set V)
  have hWtype : Fintype.card (W : Set V) = 8 := by simpa using hW
  obtain ⟨s, hs, havg⟩ := Erdos128LowDensity.exists_induced_edges_le_average J
    (k := 6) (by omega)
  let f : (W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S := s.map f
  have hScard : S.card = 6 := by simp [S, hs]
  have hSW : S ⊆ W := by
    intro w hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hw
    exact a.property
  have hvS : v ∉ S := fun hvS => hv (hSW hvS)
  have hdeg0 : LargeIndependence.degreeIn G S v = 0 := by
    unfold LargeIndependence.degreeIn
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro w hw hadj
    exact hno w (hSW hw) hadj
  have hEq : (G.induce (S : Set V)).edgeSet.ncard =
      (J.induce (s : Set (W : Set V))).edgeSet.ncard := by
    have h := twiceEdges_map G f s
    change LargeIndependence.twiceEdges G S = LargeIndependence.twiceEdges J s at h
    rw [LargeIndependence.twiceEdges_eq_two_mul_induced,
      LargeIndependence.twiceEdges_eq_two_mul_induced] at h
    omega
  have hAdd : (G.induce ((insert v S : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard := by
    have h := LargeIndependence.twiceEdges_insert G S v hvS
    rw [LargeIndependence.twiceEdges_eq_two_mul_induced,
      LargeIndependence.twiceEdges_eq_two_mul_induced, hdeg0] at h
    omega
  have hs7 : (insert v S).card = 7 := by rw [Finset.card_insert_of_notMem hvS, hScard]
  have hd := hdense ((insert v S : Finset V) : Set V) (by
    rw [Set.ncard_coe_finset, hs7, hV]; norm_num)
  rw [hV, hAdd, hEq] at hd
  norm_num at hd
  rw [hWtype] at havg
  norm_num [Nat.choose] at havg
  change 8 ≤ J.edgeSet.ncard
  omega



/-- Seven vertices disjoint from an isolated root must span at least six
edges: every six of them, together with the root, spans at least four. -/
theorem seven_remainder_has_six_edges (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (W : Finset V) (hW : W.card = 7)
    (v : V) (hv : v ∉ W) (hno : ∀ w ∈ W, ¬ G.Adj v w) :
    6 ≤ (G.induce (W : Set V)).edgeSet.ncard := by
  classical
  let J := G.induce (W : Set V)
  have hWtype : Fintype.card (W : Set V) = 7 := by simpa using hW
  obtain ⟨s, hs, havg⟩ := Erdos128LowDensity.exists_induced_edges_le_average J
    (k := 6) (by omega)
  let f : (W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S := s.map f
  have hScard : S.card = 6 := by simp [S, hs]
  have hSW : S ⊆ W := by
    intro w hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hw
    exact a.property
  have hvS : v ∉ S := fun hvS => hv (hSW hvS)
  have hdeg0 : LargeIndependence.degreeIn G S v = 0 := by
    unfold LargeIndependence.degreeIn
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro w hw hadj
    exact hno w (hSW hw) hadj
  have hEq : (G.induce (S : Set V)).edgeSet.ncard =
      (J.induce (s : Set (W : Set V))).edgeSet.ncard := by
    have h := twiceEdges_map G f s
    change LargeIndependence.twiceEdges G S = LargeIndependence.twiceEdges J s at h
    rw [LargeIndependence.twiceEdges_eq_two_mul_induced,
      LargeIndependence.twiceEdges_eq_two_mul_induced] at h
    omega
  have hAdd : (G.induce ((insert v S : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard := by
    have h := LargeIndependence.twiceEdges_insert G S v hvS
    rw [LargeIndependence.twiceEdges_eq_two_mul_induced,
      LargeIndependence.twiceEdges_eq_two_mul_induced, hdeg0] at h
    omega
  have hs7 : (insert v S).card = 7 := by rw [Finset.card_insert_of_notMem hvS, hScard]
  have hd := hdense ((insert v S : Finset V) : Set V) (by
    rw [Set.ncard_coe_finset, hs7, hV]; norm_num)
  rw [hV, hAdd, hEq] at hd
  norm_num at hd
  rw [hWtype] at havg
  norm_num [Nat.choose] at havg
  change 6 ≤ J.edgeSet.ncard
  omega

/-- In an eight-vertex remainder disjoint from an isolated root, deleting
any vertex leaves at least six edges.  Equivalently the remainder has at
least `degreeIn x + 6` edges for every one of its vertices. -/
theorem eight_remainder_degree_bound (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (W : Finset V) (hW : W.card = 8)
    (v : V) (hv : v ∉ W) (hno : ∀ w ∈ W, ¬ G.Adj v w)
    (x : V) (hx : x ∈ W) :
    6 + LargeIndependence.degreeIn G W x ≤ (G.induce (W : Set V)).edgeSet.ncard := by
  classical
  let R := W.erase x
  have hR : R.card = 7 := by simp [R, hx, hW]
  have hvR : v ∉ R := fun h => hv (Finset.mem_of_mem_erase h)
  have hnR : ∀ w ∈ R, ¬ G.Adj v w := fun w hw => hno w (Finset.mem_of_mem_erase hw)
  have h6 := seven_remainder_has_six_edges G hdense hV R hR v hvR hnR
  have hxR : x ∉ R := by simp [R]
  have hdegree : LargeIndependence.degreeIn G W x = LargeIndependence.degreeIn G R x := by
    have h := LargeIndependence.degreeIn_insert G R x x hxR
    rw [show insert x R = W by simp [R, hx]] at h
    simpa using h
  have h := LargeIndependence.twiceEdges_insert G R x hxR
  rw [show insert x R = W by simp [R, hx],
    LargeIndependence.twiceEdges_eq_two_mul_induced,
    LargeIndependence.twiceEdges_eq_two_mul_induced, ← hdegree] at h
  omega

theorem twiceEdges_univ (G : SimpleGraph V) :
    LargeIndependence.twiceEdges G Finset.univ = 2 * G.edgeSet.ncard := by
  classical
  have h := LargeIndependence.twiceEdges_eq_two_mul_induced G (Finset.univ : Finset V)
  rw [Erdos128Boundary.induced_edges_as_filter] at h
  simp only [Finset.subset_univ, Finset.filter_true] at h
  have hm : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  simpa only [hm] using h

/-- The order-fourteen edge interval improves from 24–35 to 32–35.
Root at a degree-five vertex.  The average over six-sets in its eight
nonneighbors gives eight edges; in the extremal remaining case, a thin
vertex forces a remainder vertex of degree four and hence at least ten. -/
theorem edge_restriction_thirty_two (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) :
    32 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 35 := by
  classical
  obtain ⟨A₀, hA₀c, hA₀, hmax₀⟩ :=
    Erdos128SmallGraphs.fourteen_maximum_independent_set G hfree hdense hV
  obtain ⟨v, _, hvdeg⟩ :=
    degree_five_in_every_maximum_independent_five_set G hfree hdense hV A₀ hA₀ hA₀c hmax₀
  let A := G.neighborFinset v
  have hAc : A.card = 5 := by simp [A, hvdeg]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
    intro I hi
    have h := Erdos128SmallGraphs.independent_set_bound_of_dense_triangle_free G hfree hdense I hi
    rw [hV] at h
    rw [hAc]
    omega
  have hvA : v ∉ A := by
    intro hvA
    exact G.irrefl ((G.mem_neighborFinset v v).mp hvA)
  have hfilter : A.filter (G.Adj v) = A := by
    apply Finset.filter_eq_self.mpr
    intro w hw
    exact (G.mem_neighborFinset v w).mp hw
  have htrace : LargeIndependence.degreeIn G A v = 5 := by
    simp [LargeIndependence.degreeIn, hfilter, hAc]
  have hcrossBounds := full_trace_cross_bound G hfree hdense hV A hAi hAc hmax v hvA htrace
  have hcross := hcrossBounds.1
  let B : Finset V := Finset.univ \ A
  let W : Finset V := Finset.univ \ insert v A
  have hW : W.card = 8 := by
    dsimp [W]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
      Finset.card_insert_of_notMem hvA, hAc]
  have hvW : v ∉ W := by simp [W]
  have hno : ∀ w ∈ W, ¬ G.Adj v w := by
    intro w hw hadj
    have hwA : w ∉ A := by
      have h := (Finset.mem_sdiff.mp hw).2
      simp only [Finset.mem_insert, not_or] at h
      exact h.2
    exact hwA ((G.mem_neighborFinset v w).mpr hadj)
  have hWedges := eight_remainder_has_eight_edges G hdense hV W hW v hvW hno
  have hB : B = insert v W := by
    ext w
    simp only [B, W, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hwv : w = v <;> simp [hwv, hvA]
  have hdegW : LargeIndependence.degreeIn G W v = 0 := by
    unfold LargeIndependence.degreeIn
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro w hw hadj
    exact hno w hw hadj
  have hBE : LargeIndependence.twiceEdges G B = LargeIndependence.twiceEdges G W := by
    rw [hB, LargeIndependence.twiceEdges_insert G W v hvW, hdegW]
    simp
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w hwA hwB
    exact (Finset.mem_sdiff.mp hwB).2 hwA
  have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hp := LargeIndependence.twiceEdges_union G A B hdis
  rw [hunion, twiceEdges_univ, LargeIndependence.twiceEdges_eq_zero_of_indep G A hAi,
    hBE, LargeIndependence.twiceEdges_eq_two_mul_induced,
    LargeIndependence.pairCount_comm G A B] at hp
  have hu := (Erdos128SmallGraphs.fourteen_vertex_edge_restriction G hfree hdense hV).2
  change 23 ≤ LargeIndependence.pairCount G B A at hcross
  have hlo : 32 ≤ G.edgeSet.ncard := by
    by_contra hn
    have hm : G.edgeSet.ncard ≤ 31 := by omega
    have hsmall : LargeIndependence.pairCount G B A ≤ 23 := by omega
    have hsmallW : (G.induce (W : Set V)).edgeSet.ncard ≤ 8 := by omega
    have hl := low_card_bounds G hfree hdense hV A hAi hAc hmax
    have hh := high_card_bounds G hfree hdense hV A hAi hAc hmax
    have hsplit := low_high_card_sum G hV A hAc
    have hL5 : (lowVertices G A).card = 5 := by
      by_contra hn5
      have hH5 : (LargeIndependence.highNeighbors G A).card = 5 := by omega
      have h24 := hcrossBounds.2 hH5
      change 24 ≤ LargeIndependence.pairCount G B A at h24
      omega
    have hBcard : B.card = 9 := by
      dsimp [B]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hV, hAc]
    have hfull := cross_lower_with_full_trace G A hAi hAc hmax v hvA htrace
    change 2 * B.card + (LargeIndependence.highNeighbors G A).card + 2 ≤
      LargeIndependence.pairCount G B A + (Erdos128SmallGraphs.thinVertices G A).card at hfull
    have hthinpos : 0 < (Erdos128SmallGraphs.thinVertices G A).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hthinpos
    have hxthin := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
    have hxL : x ∈ lowVertices G A := (mem_lowVertices G A x).mpr ⟨hxthin.1, by omega⟩
    have hvL : v ∉ lowVertices G A := by
      intro hvL
      have hvsmall := (mem_lowVertices G A v).mp hvL
      omega
    have hLW (w : V) (hw : w ∈ lowVertices G A) : w ∈ W := by
      have hwA := ((mem_lowVertices G A w).mp hw).1
      have hwv : w ≠ v := by
        intro heq
        subst w
        exact hvL hw
      simp [W, hwA, hwv]
    have hxW : x ∈ W := hLW x hxL
    let D := (lowVertices G A).erase x
    have hD : D.card = 4 := by simp [D, hxL, hL5]
    have hDsub : D ⊆ W.filter (G.Adj x) := by
      intro w hwD
      obtain ⟨hwx, hwL⟩ := Finset.mem_erase.mp hwD
      exact Finset.mem_filter.mpr ⟨hLW w hwL,
        thin_adjacent_to_other_low G hdense hV A hAi hAc hx hwL hwx⟩
    have hdeg4 : 4 ≤ LargeIndependence.degreeIn G W x := by
      have h := Finset.card_le_card hDsub
      simpa [LargeIndependence.degreeIn, hD] using h
    have hrem := eight_remainder_degree_bound G hdense hV W hW v hvW hno x hxW
    omega
  exact ⟨hlo, hu⟩

/-- The weaker 31-edge consequence, retained as a convenient corollary. -/
theorem edge_restriction_thirty_one (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) :
    31 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 35 := by
  have h := edge_restriction_thirty_two G hfree hdense hV
  omega


open Classical in
/-- For a triangle-free graph, the edges split into the cross-edges from a
vertex's neighborhood and the edges among its strict nonneighbors. -/
theorem neighbor_root_edge_partition (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (v : V) :
    LargeIndependence.pairCount G (Finset.univ \ G.neighborFinset v) (G.neighborFinset v) +
      (G.induce ((Finset.univ \ insert v (G.neighborFinset v) : Finset V) : Set V)).edgeSet.ncard =
      G.edgeSet.ncard := by
  classical
  let A := G.neighborFinset v
  let B : Finset V := Finset.univ \ A
  let W : Finset V := Finset.univ \ insert v A
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hvA : v ∉ A := by
    intro hvA
    exact G.irrefl ((G.mem_neighborFinset v v).mp hvA)
  have hvW : v ∉ W := by simp [W]
  have hno : ∀ w ∈ W, ¬ G.Adj v w := by
    intro w hw hadj
    have h := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, not_or] at h
    exact h.2 ((G.mem_neighborFinset v w).mpr hadj)
  have hB : B = insert v W := by
    ext w
    simp only [B, W, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hwv : w = v <;> simp [hwv, hvA]
  have hdegW : LargeIndependence.degreeIn G W v = 0 := by
    unfold LargeIndependence.degreeIn
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro w hw hadj
    exact hno w hw hadj
  have hBE : LargeIndependence.twiceEdges G B = LargeIndependence.twiceEdges G W := by
    rw [hB, LargeIndependence.twiceEdges_insert G W v hvW, hdegW]
    simp
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w hwA hwB
    exact (Finset.mem_sdiff.mp hwB).2 hwA
  have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hp := LargeIndependence.twiceEdges_union G A B hdis
  rw [hunion, twiceEdges_univ, LargeIndependence.twiceEdges_eq_zero_of_indep G A hAi,
    hBE, LargeIndependence.twiceEdges_eq_two_mul_induced,
    LargeIndependence.pairCount_comm G A B] at hp
  change LargeIndependence.pairCount G B A +
    (G.induce (W : Set V)).edgeSet.ncard = G.edgeSet.ncard
  omega

open Classical in
/-- A thin vertex relative to the neighborhood of a five-degree root forces
at least 33 edges.  It is adjacent to all other low vertices, and averaging
after deleting it supplies the remaining edge count. -/
theorem thin_at_degree_five_root_forces_thirty_three (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (v : V) (hvdeg : G.degree v = 5)
    (x : V) (hx : x ∈ Erdos128SmallGraphs.thinVertices G (G.neighborFinset v)) :
    33 ≤ G.edgeSet.ncard := by
  classical
  let A := G.neighborFinset v
  let B : Finset V := Finset.univ \ A
  let W : Finset V := Finset.univ \ insert v A
  let L := lowVertices G A
  let H := LargeIndependence.highNeighbors G A
  have hAc : A.card = 5 := by simp [A, hvdeg]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
    intro I hi
    have h := Erdos128SmallGraphs.independent_set_bound_of_dense_triangle_free G hfree hdense I hi
    rw [hV] at h
    rw [hAc]
    omega
  have hvA : v ∉ A := by
    intro h
    exact G.irrefl ((G.mem_neighborFinset v v).mp h)
  have hfilter : A.filter (G.Adj v) = A := by
    apply Finset.filter_eq_self.mpr
    intro w hw
    exact (G.mem_neighborFinset v w).mp hw
  have htrace : LargeIndependence.degreeIn G A v = 5 := by
    simp [LargeIndependence.degreeIn, hfilter, hAc]
  have hcross := full_trace_cross_bound G hfree hdense hV A hAi hAc hmax v hvA htrace
  change 23 ≤ LargeIndependence.pairCount G B A ∧
      (H.card = 5 → 24 ≤ LargeIndependence.pairCount G B A) at hcross
  have hW : W.card = 8 := by
    dsimp [W]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
      Finset.card_insert_of_notMem hvA, hAc]
  have hvW : v ∉ W := by simp [W]
  have hno : ∀ w ∈ W, ¬ G.Adj v w := by
    intro w hw hadj
    have h := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, not_or] at h
    exact h.2 ((G.mem_neighborFinset v w).mpr hadj)
  have hxthin := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
  have hxL : x ∈ L := (mem_lowVertices G A x).mpr ⟨hxthin.1, by omega⟩
  have hvL : v ∉ L := by
    intro hvL
    have hvsmall := (mem_lowVertices G A v).mp hvL
    omega
  have hLW (w : V) (hw : w ∈ L) : w ∈ W := by
    have hwA := ((mem_lowVertices G A w).mp hw).1
    have hwv : w ≠ v := by
      intro heq
      subst w
      exact hvL hw
    simp [W, hwA, hwv]
  have hxW : x ∈ W := hLW x hxL
  let D := L.erase x
  have hD : D.card + 1 = L.card := Finset.card_erase_add_one hxL
  have hDsub : D ⊆ W.filter (G.Adj x) := by
    intro w hwD
    obtain ⟨hwx, hwL⟩ := Finset.mem_erase.mp hwD
    exact Finset.mem_filter.mpr ⟨hLW w hwL,
      thin_adjacent_to_other_low G hdense hV A hAi hAc hx hwL hwx⟩
  have hdeg : L.card ≤ LargeIndependence.degreeIn G W x + 1 := by
    have h := Finset.card_le_card hDsub
    change D.card ≤ LargeIndependence.degreeIn G W x at h
    omega
  have hrem := eight_remainder_degree_bound G hdense hV W hW v hvW hno x hxW
  have hp := neighbor_root_edge_partition G hfree v
  change LargeIndependence.pairCount G B A +
    (G.induce (W : Set V)).edgeSet.ncard = G.edgeSet.ncard at hp
  have hl := low_card_bounds G hfree hdense hV A hAi hAc hmax
  have hsplit := low_high_card_sum G hV A hAc
  change L.card + H.card = 9 at hsplit
  change 4 ≤ L.card ∧ L.card ≤ 5 at hl
  by_cases hL5 : L.card = 5
  · omega
  · have hH5 : H.card = 5 := by omega
    have hc24 := hcross.2 hH5
    omega

open Classical in
/-- Thus a 32-edge candidate has no thin vertex around any five-degree
root; all its outside vertices have at least two root-neighborhood neighbors. -/
theorem no_thin_at_degree_five_root_of_edge_le_thirty_two (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (hE : G.edgeSet.ncard ≤ 32)
    (v : V) (hv : G.degree v = 5) :
    Erdos128SmallGraphs.thinVertices G (G.neighborFinset v) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := thin_at_degree_five_root_forces_thirty_three G hfree hdense hV v hv x hx
  omega


open Classical in
/-- Equality-case reduction: a 32-edge candidate rooted at any degree-five
vertex has four high vertices (including the root), five low vertices, and
an eight-vertex strict nonneighbor graph which is 2-regular. -/
theorem root_structure_at_thirty_two_edges (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (hE : G.edgeSet.ncard ≤ 32)
    (v : V) (hv : G.degree v = 5) :
    let A := G.neighborFinset v
    let W : Finset V := Finset.univ \ insert v A
    (Erdos128SmallGraphs.thinVertices G A = ∅) ∧
    (LargeIndependence.highNeighbors G A).card = 4 ∧ (lowVertices G A).card = 5 ∧
    LargeIndependence.pairCount G (Finset.univ \ A) A = 24 ∧
    (G.induce (W : Set V)).edgeSet.ncard = 8 ∧
    (∀ w ∈ W, LargeIndependence.degreeIn G W w = 2) ∧
    (∀ w ∈ lowVertices G A, LargeIndependence.degreeIn G A w = 2) := by
  classical
  let A := G.neighborFinset v
  let B : Finset V := Finset.univ \ A
  let W : Finset V := Finset.univ \ insert v A
  let H := LargeIndependence.highNeighbors G A
  let L := lowVertices G A
  change Erdos128SmallGraphs.thinVertices G A = ∅ ∧ H.card = 4 ∧ L.card = 5 ∧
    LargeIndependence.pairCount G B A = 24 ∧
    (G.induce (W : Set V)).edgeSet.ncard = 8 ∧
    (∀ w ∈ W, LargeIndependence.degreeIn G W w = 2) ∧
    (∀ w ∈ L, LargeIndependence.degreeIn G A w = 2)
  have hAc : A.card = 5 := by simp [A, hv]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
    intro I hi
    have h := Erdos128SmallGraphs.independent_set_bound_of_dense_triangle_free G hfree hdense I hi
    rw [hV] at h
    rw [hAc]
    omega
  have hvA : v ∉ A := by
    intro h
    exact G.irrefl ((G.mem_neighborFinset v v).mp h)
  have hfilter : A.filter (G.Adj v) = A := by
    apply Finset.filter_eq_self.mpr
    intro w hw
    exact (G.mem_neighborFinset v w).mp hw
  have htrace : LargeIndependence.degreeIn G A v = 5 := by
    simp [LargeIndependence.degreeIn, hfilter, hAc]
  have hThin : Erdos128SmallGraphs.thinVertices G A = ∅ :=
    no_thin_at_degree_five_root_of_edge_le_thirty_two G hfree hdense hV hE v hv
  have hW : W.card = 8 := by
    dsimp [W]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
      Finset.card_insert_of_notMem hvA, hAc]
  have hvW : v ∉ W := by simp [W]
  have hno : ∀ w ∈ W, ¬ G.Adj v w := by
    intro w hw hadj
    have h := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, not_or] at h
    exact h.2 ((G.mem_neighborFinset v w).mpr hadj)
  have h8 := eight_remainder_has_eight_edges G hdense hV W hW v hvW hno
  have hp := neighbor_root_edge_partition G hfree v
  change LargeIndependence.pairCount G B A +
    (G.induce (W : Set V)).edgeSet.ncard = G.edgeSet.ncard at hp
  have hB : B.card = 9 := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hV, hAc]
  have hcross := cross_lower_with_full_trace G A hAi hAc hmax v hvA htrace
  change 2 * B.card + H.card + 2 ≤
    LargeIndependence.pairCount G B A + (Erdos128SmallGraphs.thinVertices G A).card at hcross
  simp only [hThin, Finset.card_empty, add_zero, hB] at hcross
  have hh := high_card_bounds G hfree hdense hV A hAi hAc hmax
  have hsplit := low_high_card_sum G hV A hAc
  change 4 ≤ H.card ∧ H.card ≤ 5 at hh
  change L.card + H.card = 9 at hsplit
  have hH4 : H.card = 4 := by omega
  have hL5 : L.card = 5 := by omega
  have hCross24 : LargeIndependence.pairCount G B A = 24 := by omega
  have hW8 : (G.induce (W : Set V)).edgeSet.ncard = 8 := by omega
  have hsmall (w : V) (hw : w ∈ W) : LargeIndependence.degreeIn G W w ≤ 2 := by
    have h := eight_remainder_degree_bound G hdense hV W hW v hvW hno w hw
    omega
  have hreg (w : V) (hw : w ∈ W) : LargeIndependence.degreeIn G W w = 2 := by
    by_contra hn
    have hsmallw : LargeIndependence.degreeIn G W w ≤ 1 := by
      have h := hsmall w hw
      omega
    let R := W.erase w
    have hR : R.card = 7 := by simp [R, hw, hW]
    have hsum : (∑ z ∈ R, LargeIndependence.degreeIn G W z) ≤ 14 := by
      calc
        _ ≤ ∑ _z ∈ R, (2 : ℕ) := by
          apply Finset.sum_le_sum
          intro z hz
          exact hsmall z (Finset.mem_of_mem_erase hz)
        _ = 14 := by simp [hR]
    have hwR : w ∉ R := by simp [R]
    have hwhole : LargeIndependence.twiceEdges G W =
        LargeIndependence.degreeIn G W w + ∑ z ∈ R, LargeIndependence.degreeIn G W z := by
      unfold LargeIndependence.twiceEdges LargeIndependence.pairCount
      rw [← show insert w R = W by simp [R, hw], Finset.sum_insert hwR]
    have he := LargeIndependence.twiceEdges_eq_two_mul_induced G W
    rw [hW8] at he
    omega
  have hlow (w : V) (hw : w ∈ L) : LargeIndependence.degreeIn G A w = 2 := by
    have hw' := (mem_lowVertices G A w).mp hw
    have hnot : ¬ LargeIndependence.degreeIn G A w ≤ 1 := by
      intro h
      have hmem := (Erdos128SmallGraphs.mem_thinVertices G A w).mpr ⟨hw'.1, h⟩
      rw [hThin] at hmem
      exact Finset.notMem_empty w hmem
    omega
  exact ⟨hThin, hH4, hL5, hCross24, hW8, hreg, hlow⟩


open Classical in
omit [Fintype V] in
/-- In a 2-by-2 incidence system on two five-sets, two distinct low
vertices with the same two-element trace determine the unique repeated trace.
The cardinal argument uses only the five-set sizes and the local cap two. -/
theorem repeated_two_trace_pair_unique (G : SimpleGraph V) (A L : Finset V)
    (hA : A.card = 5) (hL : L.card = 5)
    (hdeg : ∀ x ∈ L, LargeIndependence.degreeIn G A x = 2)
    (hcap : ∀ a ∈ A, (L.filter (G.Adj a)).card ≤ 2)
    (X Y P Q : Finset V) (hXL : X ⊆ L) (hYL : Y ⊆ L)
    (hX : X.card = 2) (hY : Y.card = 2)
    (hXP : ∀ x ∈ X, A.filter (G.Adj x) = P)
    (hYQ : ∀ y ∈ Y, A.filter (G.Adj y) = Q) : X = Y := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  have hPsub : P ⊆ A := by
    rw [← hXP x hx]
    exact Finset.filter_subset _ _
  have hQsub : Q ⊆ A := by
    rw [← hYQ y hy]
    exact Finset.filter_subset _ _
  have hP : P.card = 2 := by
    have h := hdeg x (hXL hx)
    simpa [LargeIndependence.degreeIn, hXP x hx] using h
  have hQ : Q.card = 2 := by
    have h := hdeg y (hYL hy)
    simpa [LargeIndependence.degreeIn, hYQ y hy] using h
  have hsatX (a : V) (ha : a ∈ P) : X = L.filter (G.Adj a) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      have haz : a ∈ A.filter (G.Adj z) := by rw [hXP z hz]; exact ha
      exact Finset.mem_filter.mpr ⟨hXL hz, (Finset.mem_filter.mp haz).2.symm⟩
    · have h := hcap a (hPsub ha)
      omega
  have hsatY (a : V) (ha : a ∈ Q) : Y = L.filter (G.Adj a) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      have haz : a ∈ A.filter (G.Adj z) := by rw [hYQ z hz]; exact ha
      exact Finset.mem_filter.mpr ⟨hYL hz, (Finset.mem_filter.mp haz).2.symm⟩
    · have h := hcap a (hQsub ha)
      omega
  by_cases hPQ : Disjoint P Q
  · have hXY : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro z hzX hzY
      have heq : P = Q := (hXP z hzX).symm.trans (hYQ z hzY)
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      have haQ : a ∈ Q := heq ▸ ha
      exact Finset.disjoint_left.mp hPQ ha haQ
    have hsub : X ∪ Y ⊆ L := Finset.union_subset hXL hYL
    have hUC : (X ∪ Y).card = 4 := by
      rw [Finset.card_union_of_disjoint hXY, hX, hY]
    have hRest : (L \ (X ∪ Y)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hL, hUC]
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (L \ (X ∪ Y)).card)
    have hzL : z ∈ L := (Finset.mem_sdiff.mp hz).1
    have hzout : z ∉ X ∪ Y := (Finset.mem_sdiff.mp hz).2
    have hPQsub : P ∪ Q ⊆ A := Finset.union_subset hPsub hQsub
    have hPQcard : (P ∪ Q).card = 4 := by
      rw [Finset.card_union_of_disjoint hPQ, hP, hQ]
    have hRcard : (A \ (P ∪ Q)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hPQsub, hA, hPQcard]
    have htrace : A.filter (G.Adj z) ⊆ A \ (P ∪ Q) := by
      intro a ha
      obtain ⟨haA, hza⟩ := Finset.mem_filter.mp ha
      apply Finset.mem_sdiff.mpr
      refine ⟨haA, ?_⟩
      intro haU
      rcases Finset.mem_union.mp haU with haP | haQ
      · have hzF : z ∈ L.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hzL, hza.symm⟩
        have hzX : z ∈ X := (hsatX a haP).symm ▸ hzF
        exact hzout (Finset.mem_union_left _ hzX)
      · have hzF : z ∈ L.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hzL, hza.symm⟩
        have hzY : z ∈ Y := (hsatY a haQ).symm ▸ hzF
        exact hzout (Finset.mem_union_right _ hzY)
    have hcard := Finset.card_le_card htrace
    have htwo := hdeg z hzL
    unfold LargeIndependence.degreeIn at htwo
    omega
  · obtain ⟨a, haP, haQ⟩ := Finset.not_disjoint_iff.mp hPQ
    exact (hsatX a haP).trans (hsatY a haQ).symm


/-- The equality case at 32 edges is impossible.  Its 2-regular remainder
would make each of the three non-root high vertices adjacent to the same
pair of low vertices, contradicting degree two in the remainder. -/
theorem not_edge_le_thirty_two (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) : ¬ G.edgeSet.ncard ≤ 32 := by
  classical
  intro hE
  obtain ⟨A₀, hA₀c, hA₀, hmax₀⟩ :=
    Erdos128SmallGraphs.fourteen_maximum_independent_set G hfree hdense hV
  obtain ⟨v, _, hv⟩ :=
    degree_five_in_every_maximum_independent_five_set G hfree hdense hV A₀ hA₀ hA₀c hmax₀
  let A := G.neighborFinset v
  let W : Finset V := Finset.univ \ insert v A
  let H := LargeIndependence.highNeighbors G A
  let L := lowVertices G A
  let H₀ := H.erase v
  have hAc : A.card = 5 := by simp [A, hv]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hvA : v ∉ A := by
    intro h
    exact G.irrefl ((G.mem_neighborFinset v v).mp h)
  have hfilter : A.filter (G.Adj v) = A := by
    apply Finset.filter_eq_self.mpr
    intro w hw
    exact (G.mem_neighborFinset v w).mp hw
  have htrace : LargeIndependence.degreeIn G A v = 5 := by
    simp [LargeIndependence.degreeIn, hfilter, hAc]
  have hvH : v ∈ H := (LargeIndependence.mem_highNeighbors G A v).mpr
    ⟨hvA, by rw [hAc, htrace]; norm_num⟩
  have hstructure := root_structure_at_thirty_two_edges G hfree hdense hV hE v hv
  change Erdos128SmallGraphs.thinVertices G A = ∅ ∧ H.card = 4 ∧ L.card = 5 ∧
    LargeIndependence.pairCount G (Finset.univ \ A) A = 24 ∧
    (G.induce (W : Set V)).edgeSet.ncard = 8 ∧
    (∀ w ∈ W, LargeIndependence.degreeIn G W w = 2) ∧
    (∀ w ∈ L, LargeIndependence.degreeIn G A w = 2) at hstructure
  obtain ⟨_, hH, hL, _, _, hreg, hlow⟩ := hstructure
  have hH₀ : H₀.card = 3 := by simp [H₀, hvH, hH]
  have hLsubW : L ⊆ W := by
    intro z hzL
    have hz' := (mem_lowVertices G A z).mp hzL
    have hzv : z ≠ v := by
      intro heq
      subst z
      omega
    simp [W, hz'.1, hzv]
  have hH₀subW : H₀ ⊆ W := by
    intro z hz
    obtain ⟨hzv, hzH⟩ := Finset.mem_erase.mp hz
    have hzA := ((LargeIndependence.mem_highNeighbors G A z).mp hzH).1
    simp [W, hzA, hzv]
  have hWpart : W = L ∪ H₀ := by
    ext z
    constructor
    · intro hz
      have hznot := (Finset.mem_sdiff.mp hz).2
      simp only [Finset.mem_insert, not_or] at hznot
      by_cases hzlow : LargeIndependence.degreeIn G A z ≤ 2
      · exact Finset.mem_union_left _ ((mem_lowVertices G A z).mpr ⟨hznot.2, hzlow⟩)
      · have hzH : z ∈ H := (LargeIndependence.mem_highNeighbors G A z).mpr
          ⟨hznot.2, by rw [hAc]; omega⟩
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hznot.1, hzH⟩)
    · intro hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hLsubW hz
      · exact hH₀subW hz
  have hHind : G.IsIndepSet (H : Set V) :=
    LargeIndependence.highNeighbors_independent G hfree A
  let X : V → Finset V := fun u => L.filter (G.Adj u)
  let P : V → Finset V := fun u => A.filter (fun a => ¬ G.Adj u a)
  have hXL (u : V) : X u ⊆ L := Finset.filter_subset _ _
  have hXcard (u : V) (hu : u ∈ H₀) : (X u).card = 2 := by
    have huH : u ∈ H := (Finset.mem_erase.mp hu).2
    have hEq : X u = W.filter (G.Adj u) := by
      apply Finset.Subset.antisymm
      · intro z hz
        exact Finset.mem_filter.mpr ⟨hLsubW (Finset.mem_filter.mp hz).1,
          (Finset.mem_filter.mp hz).2⟩
      · intro z hz
        obtain ⟨hzW, huz⟩ := Finset.mem_filter.mp hz
        rw [hWpart] at hzW
        rcases Finset.mem_union.mp hzW with hzL | hzH₀
        · exact Finset.mem_filter.mpr ⟨hzL, huz⟩
        · have hzH : z ∈ H := (Finset.mem_erase.mp hzH₀).2
          exact (hHind huH hzH huz.ne huz).elim
    have h := hreg u (hH₀subW hu)
    unfold LargeIndependence.degreeIn at h
    rw [← hEq] at h
    exact h
  have hXP (u : V) (hu : u ∈ H₀) (x : V) (hx : x ∈ X u) :
      A.filter (G.Adj x) = P u := by
    have huH : u ∈ H := (Finset.mem_erase.mp hu).2
    have hxL : x ∈ L := (Finset.mem_filter.mp hx).1
    have hux : G.Adj u x := (Finset.mem_filter.mp hx).2
    have hcomp := high_low_edge_complementary_traces G hfree A hAc huH (hlow x hxL) hux
    ext a
    simp only [Finset.mem_filter, P]
    constructor
    · rintro ⟨ha, hxa⟩
      refine ⟨ha, ?_⟩
      intro hua
      exact ((hcomp a ha).mp hua) hxa
    · rintro ⟨ha, hn⟩
      refine ⟨ha, ?_⟩
      by_contra hxa
      exact hn ((hcomp a ha).mpr hxa)
  have hcap (a : V) (ha : a ∈ A) : (L.filter (G.Adj a)).card ≤ 2 :=
    low_neighbors_at_most_two G hfree hdense hV A hAi hAc a ha
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < H₀.card)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by have h := hXcard u₀ hu₀; omega : 0 < (X u₀).card)
  have hsame (u : V) (hu : u ∈ H₀) : X u = X u₀ :=
    repeated_two_trace_pair_unique G A L hAc hL hlow hcap (X u) (X u₀) (P u) (P u₀)
      (hXL u) (hXL u₀) (hXcard u hu) (hXcard u₀ hu₀) (hXP u hu) (hXP u₀ hu₀)
  have hx₀L : x₀ ∈ L := (Finset.mem_filter.mp hx₀).1
  have hsub : H₀ ⊆ W.filter (G.Adj x₀) := by
    intro u hu
    have hxu : x₀ ∈ X u := by rw [hsame u hu]; exact hx₀
    have hux : G.Adj u x₀ := (Finset.mem_filter.mp hxu).2
    exact Finset.mem_filter.mpr ⟨hH₀subW hu, hux.symm⟩
  have hdegree : 3 ≤ LargeIndependence.degreeIn G W x₀ := by
    have h := Finset.card_le_card hsub
    change H₀.card ≤ LargeIndependence.degreeIn G W x₀ at h
    omega
  have hregular := hreg x₀ (hLsubW hx₀L)
  omega

/-- Any hypothetical order-fourteen counterexample has 33, 34, or 35 edges. -/
theorem edge_restriction_thirty_three (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) :
    33 ≤ G.edgeSet.ncard ∧ G.edgeSet.ncard ≤ 35 := by
  have hnot := not_edge_le_thirty_two G hfree hdense hV
  have hu := (Erdos128SmallGraphs.fourteen_vertex_edge_restriction G hfree hdense hV).2
  omega

open Classical in
/-- For a five-degree root, a thin vertex cannot coexist with five high
outside vertices. -/
theorem no_thin_if_five_high_at_degree_five_root (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (v : V) (hvdeg : G.degree v = 5)
    (hfive : (LargeIndependence.highNeighbors G (G.neighborFinset v)).card = 5) :
    Erdos128SmallGraphs.thinVertices G (G.neighborFinset v) = ∅ := by
  classical
  let A := G.neighborFinset v
  let L := lowVertices G A
  let H := LargeIndependence.highNeighbors G A
  have hAc : A.card = 5 := by simp [A, hvdeg]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
    intro I hi
    have h := Erdos128SmallGraphs.independent_set_bound_of_dense_triangle_free G hfree hdense I hi
    rw [hV] at h
    rw [hAc]
    omega
  change H.card = 5 at hfive
  have hL : L.card = 4 := by
    have h := low_high_card_sum G hV A hAc
    change L.card + H.card = 9 at h
    omega
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxt := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
  have hxL : x ∈ L := (mem_lowVertices G A x).mpr ⟨hxt.1, by omega⟩
  have hxH : x ∉ H := by
    intro hh
    have hh' := (LargeIndependence.mem_highNeighbors G A x).mp hh
    rw [hAc] at hh'
    omega
  have hxv : ¬ G.Adj x v := by
    intro h
    exact hxt.1 ((G.mem_neighborFinset v x).mpr h.symm)
  have hvA : v ∉ A := by simp [A]
  have hvdegA : LargeIndependence.degreeIn G A v = 5 := by
    unfold LargeIndependence.degreeIn
    have hfil : A.filter (G.Adj v) = A := by
      apply Finset.filter_eq_self.mpr
      intro a ha
      exact (G.mem_neighborFinset v a).mp ha
    rw [hfil, hAc]
  have hvH : v ∈ H := (LargeIndependence.mem_highNeighbors G A v).mpr
    ⟨hvA, by rw [hAc, hvdegA]; omega⟩
  have hHi : G.IsIndepSet (H : Set V) :=
    LargeIndependence.highNeighbors_independent G hfree A
  let R := L.erase x
  have hR : R.card = 3 := by simp [R, hxL, hL]
  have hRx : ∀ z ∈ R, G.Adj x z := by
    intro z hz
    obtain ⟨hzx, hzL⟩ := Finset.mem_erase.mp hz
    exact thin_adjacent_to_other_low G hdense hV A hAi hAc hx hzL hzx
  have hRi : G.IsIndepSet (R : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree x)
    intro z hz
    exact hRx z hz
  have hRdeg (z : V) (hz : z ∈ R) : LargeIndependence.degreeIn G A z = 2 := by
    have hzL := (Finset.mem_erase.mp hz).2
    have hzl := (mem_lowVertices G A z).mp hzL
    have hzT : z ∉ Erdos128SmallGraphs.thinVertices G A := by
      intro hzT
      have hcard := thin_card_le_one G hdense hV A hAi hAc
      have hsub : ({x,z} : Finset V) ⊆ Erdos128SmallGraphs.thinVertices G A := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hh := Finset.card_le_card hsub
      have hzx := (Finset.mem_erase.mp hz).1
      simp [hzx.symm] at hh
      omega
    have hnot : ¬ LargeIndependence.degreeIn G A z ≤ 1 := by
      intro h
      exact hzT ((Erdos128SmallGraphs.mem_thinVertices G A z).mpr ⟨hzl.1, h⟩)
    omega
  let H' := H.erase v
  let H₀ := H'.filter (fun u => ¬ G.Adj x u)
  have hH' : H'.card = 4 := by simp [H', hvH, hfive]
  have hxdegH : LargeIndependence.degreeIn G H x = 1 := by
    have hh := (thin_vertex_degree_five G hfree hdense hV A hAi hAc hmax hx).2
    change LargeIndependence.degreeIn G H x = 5 - L.card at hh
    omega
  have hxdegH' : LargeIndependence.degreeIn G H' x = 1 := by
    have hh := LargeIndependence.degreeIn_insert G H' v x (by simp [H'])
    rw [show insert v H' = H by simp [H', hvH], if_neg hxv, zero_add] at hh
    omega
  have hH₀ : H₀.card = 3 := by
    have h := Finset.card_filter_add_card_filter_not (s := H') (fun u => G.Adj x u)
    change LargeIndependence.degreeIn G H' x + H₀.card = H'.card at h
    omega
  have hHR : Disjoint H' R := by
    apply Finset.disjoint_left.mpr
    intro z hzH hzR
    have hzH' := (LargeIndependence.mem_highNeighbors G A z).mp (Finset.mem_erase.mp hzH).2
    have hzL := (mem_lowVertices G A z).mp (Finset.mem_erase.mp hzR).2
    rw [hAc] at hzH'
    omega
  have hW : (H' ∪ R).card = 7 := by rw [Finset.card_union_of_disjoint hHR, hH', hR]
  have hvW : v ∉ H' ∪ R := by
    simp only [Finset.mem_union, not_or]
    refine ⟨by simp [H'], ?_⟩
    intro hvR
    have h := (mem_lowVertices G A v).mp (Finset.mem_erase.mp hvR).2
    omega
  have hno (z : V) (hz : z ∈ H' ∪ R) : ¬ G.Adj v z := by
    rcases Finset.mem_union.mp hz with hzH | hzR
    · have hz' : z ∈ H := (Finset.mem_erase.mp hzH).2
      exact fun hvz => hHi hvH hz' hvz.ne hvz
    · have hzl := (mem_lowVertices G A z).mp (Finset.mem_erase.mp hzR).2
      exact fun hvz => hzl.1 ((G.mem_neighborFinset v z).mpr hvz)
  have h6 := seven_remainder_has_six_edges G hdense hV (H' ∪ R) hW v hvW hno
  have hcross : 6 ≤ LargeIndependence.pairCount G H' R := by
    have h := LargeIndependence.twiceEdges_union G H' R hHR
    have hH'i : G.IsIndepSet (H' : Set V) :=
      Set.Pairwise.mono (by simp [H']) hHi
    rw [LargeIndependence.twiceEdges_eq_two_mul_induced,
      LargeIndependence.twiceEdges_eq_zero_of_indep G H' hH'i,
      LargeIndependence.twiceEdges_eq_zero_of_indep G R hRi] at h
    omega
  have hcrossEq : LargeIndependence.pairCount G H' R =
      LargeIndependence.pairCount G H₀ R := by
    unfold LargeIndependence.pairCount
    dsimp [H₀]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hxu : G.Adj x u
    · have hzero : LargeIndependence.degreeIn G R u = 0 := by
        unfold LargeIndependence.degreeIn
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro z hz huz
        exact (G.isIndepSet_neighborSet_of_triangleFree hfree x) hxu (hRx z hz) huz.ne huz
      simp [hxu, hzero]
    · simp [hxu]
  have hA_R : Disjoint A R := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzR
    exact ((mem_lowVertices G A z).mp (Finset.mem_erase.mp hzR).2).1 hzA
  have hcapR (u : V) (hu : u ∈ H₀) : LargeIndependence.degreeIn G R u ≤ 2 := by
    have huH : u ∈ H := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2
    have hhigh := (LargeIndependence.mem_highNeighbors G A u).mp huH
    have hg := Erdos128SmallGraphs.degreeIn_le_degree G (A ∪ R) u
    rw [LargeIndependence.degreeIn_union G A R u hA_R] at hg
    have hd := Erdos128SmallGraphs.degree_bound_of_dense_triangle_free G hfree hdense u
    rw [hV] at hd
    rw [hAc] at hhigh
    omega
  have hdegR (u : V) (hu : u ∈ H₀) : LargeIndependence.degreeIn G R u = 2 := by
    have hsum : 6 ≤ ∑ w ∈ H₀, LargeIndependence.degreeIn G R w := by
      rw [hcrossEq] at hcross
      simpa [LargeIndependence.pairCount] using hcross
    have herase : (H₀.erase u).card = 2 := by simp [hu, hH₀]
    have hsumrest : (∑ w ∈ H₀.erase u, LargeIndependence.degreeIn G R w) ≤ 4 := by
      calc
        _ ≤ ∑ _w ∈ H₀.erase u, (2 : ℕ) :=
          Finset.sum_le_sum (fun w hw => hcapR w (Finset.mem_of_mem_erase hw))
        _ = 4 := by simp [herase]
    have hsplit : (∑ w ∈ H₀, LargeIndependence.degreeIn G R w) =
        LargeIndependence.degreeIn G R u +
          ∑ w ∈ H₀.erase u, LargeIndependence.degreeIn G R w := by
      nth_rw 1 [← Finset.insert_erase hu]
      rw [Finset.sum_insert (by simp)]
    have hupp := hcapR u hu
    omega
  let X : V → Finset V := fun u => R.filter (G.Adj u)
  let P : V → Finset V := fun u => A.filter (fun a => ¬ G.Adj u a)
  have hXL (u : V) : X u ⊆ L := by
    exact Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset x L)
  have hXR (u : V) : X u ⊆ R := Finset.filter_subset _ _
  have hXcard (u : V) (hu : u ∈ H₀) : (X u).card = 2 := hdegR u hu
  have hXP (u : V) (hu : u ∈ H₀) (z : V) (hz : z ∈ X u) :
      A.filter (G.Adj z) = P u := by
    have huH : u ∈ H := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2
    have hzR : z ∈ R := (Finset.mem_filter.mp hz).1
    have huz : G.Adj u z := (Finset.mem_filter.mp hz).2
    have hcomp := high_low_edge_complementary_traces G hfree A hAc huH (hRdeg z hzR) huz
    ext a
    simp only [Finset.mem_filter, P]
    constructor
    · rintro ⟨ha, hza⟩
      refine ⟨ha, ?_⟩
      intro hua
      exact ((hcomp a ha).mp hua) hza
    · rintro ⟨ha, hn⟩
      refine ⟨ha, ?_⟩
      by_contra hza
      exact hn ((hcomp a ha).mpr hza)
  have hsame (u w : V) (hu : u ∈ H₀) (hw : w ∈ H₀) : X u = X w := by
    have hint : ¬ Disjoint (X u) (X w) := by
      intro hdis
      have hc := Finset.card_le_card (Finset.union_subset (hXR u) (hXR w))
      rw [Finset.card_union_of_disjoint hdis, hXcard u hu, hXcard w hw, hR] at hc
      omega
    obtain ⟨z, hzu, hzw⟩ := Finset.not_disjoint_iff.mp hint
    have heq : P u = P w := (hXP u hu z hzu).symm.trans (hXP w hw z hzw)
    have hPcard : (P u).card = 2 := by
      have h := hRdeg z (hXR u hzu)
      simpa [LargeIndependence.degreeIn, hXP u hu z hzu] using h
    obtain ⟨a, haP⟩ := Finset.card_pos.mp (by omega : 0 < (P u).card)
    have haA : a ∈ A := (Finset.mem_filter.mp haP).1
    have hcap := low_neighbors_at_most_two G hfree hdense hV A hAi hAc a haA
    have hsat (t : V) (ht : t ∈ H₀) (hpt : P t = P u) : X t = L.filter (G.Adj a) := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        have hay : a ∈ A.filter (G.Adj y) := by rw [hXP t ht y hy, hpt]; exact haP
        exact Finset.mem_filter.mpr ⟨hXL t hy, (Finset.mem_filter.mp hay).2.symm⟩
      · rw [hXcard t ht]
        exact hcap
    exact (hsat u hu rfl).trans (hsat w hw heq.symm).symm
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < H₀.card)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by have hh := hXcard u hu; omega : 0 < (X u).card)
  have hzR : z ∈ R := hXR u hz
  have hzHlow : 3 ≤ LargeIndependence.degreeIn G H z := by
    have hsub : H₀ ⊆ H.filter (G.Adj z) := by
      intro w hw
      have hzw : z ∈ X w := by rw [hsame w u hw hu]; exact hz
      have hwz : G.Adj w z := (Finset.mem_filter.mp hzw).2
      have hwH : w ∈ H := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
      exact Finset.mem_filter.mpr ⟨hwH, hwz.symm⟩
    have hh := Finset.card_le_card hsub
    change H₀.card ≤ LargeIndependence.degreeIn G H z at hh
    omega
  have hAHx : Disjoint A (insert x H) := by
    apply Finset.disjoint_left.mpr
    intro a haA ha
    rcases Finset.mem_insert.mp ha with rfl | haH
    · exact hxt.1 haA
    · exact ((LargeIndependence.mem_highNeighbors G A a).mp haH).1 haA
  have htot := Erdos128SmallGraphs.degreeIn_le_degree G (A ∪ insert x H) z
  rw [LargeIndependence.degreeIn_union G A (insert x H) z hAHx,
    LargeIndependence.degreeIn_insert G H x z hxH, if_pos (hRx z hzR).symm,
    hRdeg z hzR] at htot
  have hd := Erdos128SmallGraphs.degree_bound_of_dense_triangle_free G hfree hdense z
  rw [hV] at hd
  omega


open Classical in
/-- No thin vertex exists around a degree-five root. -/
theorem no_thin_at_any_degree_five_root (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (v : V) (hvdeg : G.degree v = 5)
    : Erdos128SmallGraphs.thinVertices G (G.neighborFinset v) = ∅ := by
  classical
  let A := G.neighborFinset v
  let L := lowVertices G A
  let H := LargeIndependence.highNeighbors G A
  have hAc : A.card = 5 := by simp [A, hvdeg]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
    intro I hi
    have h := Erdos128SmallGraphs.independent_set_bound_of_dense_triangle_free G hfree hdense I hi
    rw [hV] at h
    rw [hAc]
    omega
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hb := high_card_bounds G hfree hdense hV A hAi hAc hmax
  change 4 ≤ H.card ∧ H.card ≤ 5 at hb
  have hH : H.card = 4 := by
    by_contra hn
    have hfive : H.card = 5 := by omega
    have hempty := no_thin_if_five_high_at_degree_five_root G hfree hdense hV v hvdeg hfive
    rw [hempty] at hx
    simp at hx
  have hL : L.card = 5 := by
    have h := low_high_card_sum G hV A hAc
    change L.card + H.card = 9 at h
    omega
  have hxt := (Erdos128SmallGraphs.mem_thinVertices G A x).mp hx
  have hxL : x ∈ L := (mem_lowVertices G A x).mpr ⟨hxt.1, by omega⟩
  have hxH : x ∉ H := by
    intro hh
    have hh' := (LargeIndependence.mem_highNeighbors G A x).mp hh
    rw [hAc] at hh'
    omega
  have hxv : ¬ G.Adj x v := by
    intro h
    exact hxt.1 ((G.mem_neighborFinset v x).mpr h.symm)
  have hvA : v ∉ A := by simp [A]
  have hvdegA : LargeIndependence.degreeIn G A v = 5 := by
    unfold LargeIndependence.degreeIn
    have hfil : A.filter (G.Adj v) = A := by
      apply Finset.filter_eq_self.mpr
      intro a ha
      exact (G.mem_neighborFinset v a).mp ha
    rw [hfil, hAc]
  have hvH : v ∈ H := (LargeIndependence.mem_highNeighbors G A v).mpr
    ⟨hvA, by rw [hAc, hvdegA]; omega⟩
  have hHi : G.IsIndepSet (H : Set V) :=
    LargeIndependence.highNeighbors_independent G hfree A
  let R := L.erase x
  have hR : R.card = 4 := by simp [R, hxL, hL]
  have hRx : ∀ z ∈ R, G.Adj x z := by
    intro z hz
    obtain ⟨hzx, hzL⟩ := Finset.mem_erase.mp hz
    exact thin_adjacent_to_other_low G hdense hV A hAi hAc hx hzL hzx
  have hRi : G.IsIndepSet (R : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree x)
    intro z hz
    exact hRx z hz
  have hRdeg (z : V) (hz : z ∈ R) : LargeIndependence.degreeIn G A z = 2 := by
    have hzL := (Finset.mem_erase.mp hz).2
    have hzl := (mem_lowVertices G A z).mp hzL
    have hzT : z ∉ Erdos128SmallGraphs.thinVertices G A := by
      intro hzT
      have hcard := thin_card_le_one G hdense hV A hAi hAc
      have hsub : ({x,z} : Finset V) ⊆ Erdos128SmallGraphs.thinVertices G A := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hh := Finset.card_le_card hsub
      have hzx := (Finset.mem_erase.mp hz).1
      simp [hzx.symm] at hh
      omega
    have hnot : ¬ LargeIndependence.degreeIn G A z ≤ 1 := by
      intro h
      exact hzT ((Erdos128SmallGraphs.mem_thinVertices G A z).mpr ⟨hzl.1, h⟩)
    omega
  let H' := H.erase v
  let H₀ := H'.filter (fun u => ¬ G.Adj x u)
  have hH' : H'.card = 3 := by simp [H', hvH, hH]
  have hxdegH : LargeIndependence.degreeIn G H x = 0 := by
    have hh := (thin_vertex_degree_five G hfree hdense hV A hAi hAc hmax hx).2
    change LargeIndependence.degreeIn G H x = 5 - L.card at hh
    omega
  have hxdegH' : LargeIndependence.degreeIn G H' x = 0 := by
    have hh := LargeIndependence.degreeIn_insert G H' v x (by simp [H'])
    rw [show insert v H' = H by simp [H', hvH], if_neg hxv, zero_add] at hh
    omega
  have hH₀ : H₀.card = 3 := by
    have h := Finset.card_filter_add_card_filter_not (s := H') (fun u => G.Adj x u)
    change LargeIndependence.degreeIn G H' x + H₀.card = H'.card at h
    omega
  have hHR : Disjoint H' R := by
    apply Finset.disjoint_left.mpr
    intro z hzH hzR
    have hzH' := (LargeIndependence.mem_highNeighbors G A z).mp (Finset.mem_erase.mp hzH).2
    have hzL := (mem_lowVertices G A z).mp (Finset.mem_erase.mp hzR).2
    rw [hAc] at hzH'
    omega
  have hW : (H' ∪ R).card = 7 := by rw [Finset.card_union_of_disjoint hHR, hH', hR]
  have hvW : v ∉ H' ∪ R := by
    simp only [Finset.mem_union, not_or]
    refine ⟨by simp [H'], ?_⟩
    intro hvR
    have h := (mem_lowVertices G A v).mp (Finset.mem_erase.mp hvR).2
    omega
  have hno (z : V) (hz : z ∈ H' ∪ R) : ¬ G.Adj v z := by
    rcases Finset.mem_union.mp hz with hzH | hzR
    · have hz' : z ∈ H := (Finset.mem_erase.mp hzH).2
      exact fun hvz => hHi hvH hz' hvz.ne hvz
    · have hzl := (mem_lowVertices G A z).mp (Finset.mem_erase.mp hzR).2
      exact fun hvz => hzl.1 ((G.mem_neighborFinset v z).mpr hvz)
  have h6 := seven_remainder_has_six_edges G hdense hV (H' ∪ R) hW v hvW hno
  have hcross : 6 ≤ LargeIndependence.pairCount G H' R := by
    have h := LargeIndependence.twiceEdges_union G H' R hHR
    have hH'i : G.IsIndepSet (H' : Set V) :=
      Set.Pairwise.mono (by simp [H']) hHi
    rw [LargeIndependence.twiceEdges_eq_two_mul_induced,
      LargeIndependence.twiceEdges_eq_zero_of_indep G H' hH'i,
      LargeIndependence.twiceEdges_eq_zero_of_indep G R hRi] at h
    omega
  have hcrossEq : LargeIndependence.pairCount G H' R =
      LargeIndependence.pairCount G H₀ R := by
    unfold LargeIndependence.pairCount
    dsimp [H₀]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hxu : G.Adj x u
    · have hzero : LargeIndependence.degreeIn G R u = 0 := by
        unfold LargeIndependence.degreeIn
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro z hz huz
        exact (G.isIndepSet_neighborSet_of_triangleFree hfree x) hxu (hRx z hz) huz.ne huz
      simp [hxu, hzero]
    · simp [hxu]
  have hA_R : Disjoint A R := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzR
    exact ((mem_lowVertices G A z).mp (Finset.mem_erase.mp hzR).2).1 hzA
  have hcapR (u : V) (hu : u ∈ H₀) : LargeIndependence.degreeIn G R u ≤ 2 := by
    have huH : u ∈ H := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2
    have hhigh := (LargeIndependence.mem_highNeighbors G A u).mp huH
    have hg := Erdos128SmallGraphs.degreeIn_le_degree G (A ∪ R) u
    rw [LargeIndependence.degreeIn_union G A R u hA_R] at hg
    have hd := Erdos128SmallGraphs.degree_bound_of_dense_triangle_free G hfree hdense u
    rw [hV] at hd
    rw [hAc] at hhigh
    omega
  have hdegR (u : V) (hu : u ∈ H₀) : LargeIndependence.degreeIn G R u = 2 := by
    have hsum : 6 ≤ ∑ w ∈ H₀, LargeIndependence.degreeIn G R w := by
      rw [hcrossEq] at hcross
      simpa [LargeIndependence.pairCount] using hcross
    have herase : (H₀.erase u).card = 2 := by simp [hu, hH₀]
    have hsumrest : (∑ w ∈ H₀.erase u, LargeIndependence.degreeIn G R w) ≤ 4 := by
      calc
        _ ≤ ∑ _w ∈ H₀.erase u, (2 : ℕ) :=
          Finset.sum_le_sum (fun w hw => hcapR w (Finset.mem_of_mem_erase hw))
        _ = 4 := by simp [herase]
    have hsplit : (∑ w ∈ H₀, LargeIndependence.degreeIn G R w) =
        LargeIndependence.degreeIn G R u +
          ∑ w ∈ H₀.erase u, LargeIndependence.degreeIn G R w := by
      nth_rw 1 [← Finset.insert_erase hu]
      rw [Finset.sum_insert (by simp)]
    have hupp := hcapR u hu
    omega

  have hno_xH (u : V) (hu : u ∈ H) : ¬ G.Adj x u := by
    intro hxu
    have hpos : 0 < LargeIndependence.degreeIn G H x := by
      unfold LargeIndependence.degreeIn
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hxu⟩⟩
    omega
  have hH₀eq : H₀ = H' := by
    dsimp [H₀]
    apply Finset.filter_eq_self.mpr
    intro u hu
    exact hno_xH u (Finset.mem_erase.mp hu).2
  have hdegR' (u : V) (hu : u ∈ H') : LargeIndependence.degreeIn G R u = 2 := by
    apply hdegR u
    rwa [hH₀eq]
  let X : V → Finset V := fun u => R.filter (G.Adj u)
  let P : V → Finset V := fun u => A.filter (fun a => ¬ G.Adj u a)
  have hXR (u : V) : X u ⊆ R := Finset.filter_subset _ _
  have hXL (u : V) : X u ⊆ L := (hXR u).trans (Finset.erase_subset x L)
  have hXcard (u : V) (hu : u ∈ H') : (X u).card = 2 := hdegR' u hu
  have hXP (u : V) (hu : u ∈ H') (z : V) (hz : z ∈ X u) :
      A.filter (G.Adj z) = P u := by
    have huH : u ∈ H := Finset.mem_of_mem_erase hu
    have hzR : z ∈ R := (Finset.mem_filter.mp hz).1
    have huz : G.Adj u z := (Finset.mem_filter.mp hz).2
    have hc := high_low_edge_complementary_traces G hfree A hAc huH (hRdeg z hzR) huz
    ext a
    simp only [Finset.mem_filter, P]
    constructor
    · rintro ⟨ha, hza⟩
      exact ⟨ha, fun hua => ((hc a ha).mp hua) hza⟩
    · rintro ⟨ha, hn⟩
      refine ⟨ha, ?_⟩
      by_contra hza
      exact hn ((hc a ha).mpr hza)
  have hoverlap : ∃ u ∈ H', ∃ w ∈ H', u ≠ w ∧ ¬ Disjoint (X u) (X w) := by
    by_contra hn
    push Not at hn
    obtain ⟨u, w, t, huw, hut, hwt, hlist⟩ := Finset.card_eq_three.mp hH'
    have hu : u ∈ H' := by rw [hlist]; simp
    have hw : w ∈ H' := by rw [hlist]; simp
    have ht : t ∈ H' := by rw [hlist]; simp
    have h1 : Disjoint (X u) (X w) := hn u hu w hw huw
    have h2 : Disjoint (X u) (X t) := hn u hu t ht hut
    have h3 : Disjoint (X w) (X t) := hn w hw t ht hwt
    have hsub : X u ∪ X w ∪ X t ⊆ R :=
      Finset.union_subset (Finset.union_subset (hXR u) (hXR w)) (hXR t)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h2, h3⟩),
      Finset.card_union_of_disjoint h1, hXcard u hu, hXcard w hw, hXcard t ht, hR] at hc
    omega
  obtain ⟨u, hu, w, hw, huw, hint⟩ := hoverlap
  obtain ⟨z, hzu, hzw⟩ := Finset.not_disjoint_iff.mp hint
  have hPeq : P u = P w := (hXP u hu z hzu).symm.trans (hXP w hw z hzw)
  let B := A.filter (G.Adj z)
  have hBcard : B.card = 2 := by
    have hd := hRdeg z (hXR u hzu)
    exact hd
  have hBPu : B = P u := hXP u hu z hzu
  have hBPw : B = P w := hBPu.trans hPeq
  have hBsub : B ⊆ A := Finset.filter_subset _ _
  have hsat (t : V) (ht : t ∈ H') (hpt : B = P t) (a : V) (ha : a ∈ B) :
      X t = L.filter (G.Adj a) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      have hay : a ∈ A.filter (G.Adj y) := by rw [hXP t ht y hy, ← hpt]; exact ha
      exact Finset.mem_filter.mpr ⟨hXL t hy, (Finset.mem_filter.mp hay).2.symm⟩
    · rw [hXcard t ht]
      exact low_neighbors_at_most_two G hfree hdense hV A hAi hAc a (hBsub ha)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hXsame : X u = X w := (hsat u hu hBPu a ha).trans (hsat w hw hBPw a ha).symm
  let U : Finset V := {u, w}
  let Y := R \ X u
  have hUcard : U.card = 2 := by simp [U, huw]
  have hYcard : Y.card = 2 := by
    dsimp [Y]
    rw [Finset.card_sdiff_of_subset (hXR u), hR, hXcard u hu]
  have hUsubH : U ⊆ H := by
    intro t ht
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Finset.mem_of_mem_erase hu
    · exact Finset.mem_of_mem_erase hw
  have hYsubR : Y ⊆ R := Finset.sdiff_subset
  have hYsubL : Y ⊆ L := hYsubR.trans (Finset.erase_subset x L)
  have hBU : Disjoint B U := by
    apply Finset.disjoint_left.mpr
    intro t htB htU
    exact ((LargeIndependence.mem_highNeighbors G A t).mp (hUsubH htU)).1 (hBsub htB)
  have hBY : Disjoint B Y := by
    apply Finset.disjoint_left.mpr
    intro t htB htY
    exact ((mem_lowVertices G A t).mp (hYsubL htY)).1 (hBsub htB)
  have hUY : Disjoint U Y := by
    apply Finset.disjoint_left.mpr
    intro t htU htY
    have hh := (LargeIndependence.mem_highNeighbors G A t).mp (hUsubH htU)
    have hl := (mem_lowVertices G A t).mp (hYsubL htY)
    rw [hAc] at hh
    omega
  have hBi : G.IsIndepSet (B : Set V) := Set.Pairwise.mono (by simpa using hBsub) hAi
  have hUi : G.IsIndepSet (U : Set V) := Set.Pairwise.mono (by simpa using hUsubH) hHi
  have hYi : G.IsIndepSet (Y : Set V) := Set.Pairwise.mono (by simpa using hYsubR) hRi
  have hBUno (b : V) (hb : b ∈ B) (t : V) (ht : t ∈ U) : ¬ G.Adj b t := by
    have hzb : G.Adj z b := (Finset.mem_filter.mp hb).2
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with htu | htw
    · subst t
      have huz : G.Adj u z := (Finset.mem_filter.mp hzu).2
      intro h
      exact (G.isIndepSet_neighborSet_of_triangleFree hfree z) hzb huz.symm h.ne h
    · subst t
      have hwz : G.Adj w z := (Finset.mem_filter.mp hzw).2
      intro h
      exact (G.isIndepSet_neighborSet_of_triangleFree hfree z) hzb hwz.symm h.ne h
  have hBYno (b : V) (hb : b ∈ B) (t : V) (ht : t ∈ Y) : ¬ G.Adj b t := by
    intro h
    have htX : t ∈ X u := by
      rw [hsat u hu hBPu b hb]
      exact Finset.mem_filter.mpr ⟨hYsubL ht, h⟩
    exact (Finset.mem_sdiff.mp ht).2 htX
  have hUYno (t : V) (ht : t ∈ U) (y : V) (hy : y ∈ Y) : ¬ G.Adj t y := by
    intro h
    have hyR := hYsubR hy
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with htu | htw
    · subst t
      have hyX : y ∈ X u := Finset.mem_filter.mpr ⟨hyR, h⟩
      exact (Finset.mem_sdiff.mp hy).2 hyX
    · subst t
      have hyX : y ∈ X w := Finset.mem_filter.mpr ⟨hyR, h⟩
      rw [← hXsame] at hyX
      exact (Finset.mem_sdiff.mp hy).2 hyX
  have hI : G.IsIndepSet (((B ∪ U) ∪ Y : Finset V) : Set V) := by
    intro p hp q hq hpq hadj
    simp only [Finset.mem_coe, Finset.mem_union] at hp hq
    rcases hp with (hp | hp) | hp <;> rcases hq with (hq | hq) | hq
    · exact hBi hp hq hpq hadj
    · exact hBUno p hp q hq hadj
    · exact hBYno p hp q hq hadj
    · exact hBUno q hq p hp hadj.symm
    · exact hUi hp hq hpq hadj
    · exact hUYno p hp q hq hadj
    · exact hBYno q hq p hp hadj.symm
    · exact hUYno q hq p hp hadj.symm
    · exact hYi hp hq hpq hadj
  have hcard : ((B ∪ U) ∪ Y).card = 6 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBY, hUY⟩),
      Finset.card_union_of_disjoint hBU, hBcard, hUcard, hYcard]
  have hbound := hmax ((B ∪ U) ∪ Y) hI
  rw [hcard, hAc] at hbound
  omega


open Classical in
/-- With no thin trace at a five-degree root, the cross-edge count is at least
24; if the high set has size five then it is at least 25. -/
theorem degree_five_root_cross_restriction (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (v : V) (hvdeg : G.degree v = 5) :
    let A := G.neighborFinset v
    24 ≤ LargeIndependence.pairCount G (Finset.univ \ A) A ∧
      ((LargeIndependence.highNeighbors G A).card = 5 →
        LargeIndependence.pairCount G (Finset.univ \ A) A = 25) := by
  classical
  let A := G.neighborFinset v
  have hAc : A.card = 5 := by simp [A, hvdeg]
  have hAi : G.IsIndepSet (A : Set V) := by
    rw [show (A : Set V) = G.neighborSet v from SimpleGraph.coe_neighborFinset G v]
    exact G.isIndepSet_neighborSet_of_triangleFree hfree v
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
    intro I hi
    have h := Erdos128SmallGraphs.independent_set_bound_of_dense_triangle_free G hfree hdense I hi
    rw [hV] at h
    rw [hAc]
    omega
  have hvA : v ∉ A := by simp [A]
  have hvtrace : LargeIndependence.degreeIn G A v = 5 := by
    unfold LargeIndependence.degreeIn
    have hf : A.filter (G.Adj v) = A := Finset.filter_eq_self.mpr
      (fun a ha => (G.mem_neighborFinset v a).mp ha)
    rw [hf, hAc]
  have hout : (Finset.univ \ A).card = 9 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hV, hAc]
  have hc := cross_lower_with_full_trace G A hAi hAc hmax v hvA hvtrace
  have hh := (high_card_bounds G hfree hdense hV A hAi hAc hmax).1
  have ht := no_thin_at_any_degree_five_root G hfree hdense hV v hvdeg
  change Erdos128SmallGraphs.thinVertices G A = ∅ at ht
  rw [ht, Finset.card_empty] at hc
  have hUpper : LargeIndependence.pairCount G (Finset.univ \ A) A ≤ 25 := by
    have hle := Erdos128SmallGraphs.pairCount_le_degree_sum G A (Finset.univ \ A)
    have hsum : (∑ a ∈ A, G.degree a) ≤ 25 := by
      calc
        _ ≤ ∑ _a ∈ A, (5 : ℕ) := by
          apply Finset.sum_le_sum
          intro a ha
          have h := Erdos128SmallGraphs.degree_bound_of_dense_triangle_free G hfree hdense a
          rw [hV] at h
          omega
        _ = 25 := by simp [hAc]
    omega
  change 24 ≤ LargeIndependence.pairCount G (Finset.univ \ A) A ∧
    ((LargeIndependence.highNeighbors G A).card = 5 →
      LargeIndependence.pairCount G (Finset.univ \ A) A = 25)
  constructor
  · omega
  · intro hfive
    omega

open Classical in
/-- If the high set at a five-degree root has size five, every neighbor
of the root must itself have degree five. -/
theorem five_high_root_has_all_degree_five_neighbors (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (v : V) (hvdeg : G.degree v = 5)
    (hfive : (LargeIndependence.highNeighbors G (G.neighborFinset v)).card = 5) :
    ∀ a ∈ G.neighborFinset v, G.degree a = 5 := by
  classical
  let A := G.neighborFinset v
  have hAc : A.card = 5 := by simp [A, hvdeg]
  have hcross := (degree_five_root_cross_restriction G hfree hdense hV v hvdeg).2 hfive
  change LargeIndependence.pairCount G (Finset.univ \ A) A = 25 at hcross
  have hle := Erdos128SmallGraphs.pairCount_le_degree_sum G A (Finset.univ \ A)
  intro a ha
  change a ∈ A at ha
  have hdeg (z : V) : G.degree z ≤ 5 := by
    have h := Erdos128SmallGraphs.degree_bound_of_dense_triangle_free G hfree hdense z
    rw [hV] at h
    omega
  have herase : (A.erase a).card = 4 := by simp [ha, hAc]
  have hs : (∑ z ∈ A.erase a, G.degree z) ≤ 20 := by
    calc
      _ ≤ ∑ _z ∈ A.erase a, (5 : ℕ) := Finset.sum_le_sum (fun z _ => hdeg z)
      _ = 20 := by simp [herase]
  have heq : (∑ z ∈ A, G.degree z) = G.degree a +
      ∑ z ∈ A.erase a, G.degree z := by
    nth_rw 1 [← Finset.insert_erase ha]
    rw [Finset.sum_insert (by simp)]
  have ha5 := hdeg a
  omega


open Classical in
/-- Every vertex outside the neighborhood of a five-degree root sees at
least two vertices of that neighborhood. -/
theorem degree_five_root_outside_trace_at_least_two (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (v : V) (hvdeg : G.degree v = 5)
    (w : V) (hw : w ∉ G.neighborFinset v) :
    2 ≤ LargeIndependence.degreeIn G (G.neighborFinset v) w := by
  classical
  by_contra hn
  have hthin : w ∈ Erdos128SmallGraphs.thinVertices G (G.neighborFinset v) :=
    (Erdos128SmallGraphs.mem_thinVertices G (G.neighborFinset v) w).mpr ⟨hw, by omega⟩
  have hempty := no_thin_at_any_degree_five_root G hfree hdense hV v hvdeg
  rw [hempty] at hthin
  exact Finset.notMem_empty w hthin

open Classical in
/-- The low traces at a five-degree root all have cardinality exactly two. -/
theorem degree_five_root_low_traces_exactly_two (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hV : Fintype.card V = 14) (v : V) (hvdeg : G.degree v = 5)
    (w : V) (hw : w ∈ lowVertices G (G.neighborFinset v)) :
    LargeIndependence.degreeIn G (G.neighborFinset v) w = 2 := by
  have hw' := (mem_lowVertices G (G.neighborFinset v) w).mp hw
  have hlower := degree_five_root_outside_trace_at_least_two G hfree hdense hV v hvdeg w hw'.1
  omega


end Erdos128Fourteen
