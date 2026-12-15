import Submission.FractionalRounding

/-!
# Sparse halves from a large independent set

Finite, unnormalized versions of the greedy and averaging arguments for
triangle-free graphs.  No problem specification is imported.
-/

namespace LargeIndependence

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- The number of neighbors of `v` in a finite set. -/
noncomputable def degreeIn (G : SimpleGraph V) (B : Finset V) (v : V) : ℕ := by
  classical
  exact (B.filter (G.Adj v)).card

/-- Ordered adjacent pairs with first end in `B` and second in `D`. -/
noncomputable def pairCount (G : SimpleGraph V) (B D : Finset V) : ℕ :=
  ∑ v ∈ B, degreeIn G D v

/-- Twice the number of edges induced by `B`, written as an ordered sum. -/
noncomputable def twiceEdges (G : SimpleGraph V) (B : Finset V) : ℕ :=
  pairCount G B B

omit [Fintype V] in
@[simp] theorem degreeIn_empty (G : SimpleGraph V) (v : V) : degreeIn G ∅ v = 0 := by
  classical
  simp [degreeIn]

omit [Fintype V] in
theorem degreeIn_le_card (G : SimpleGraph V) (B : Finset V) (v : V) :
    degreeIn G B v ≤ B.card := by
  classical
  exact Finset.card_filter_le _ _

open Classical in
omit [Fintype V] in
theorem degreeIn_insert (G : SimpleGraph V) (B : Finset V) (v x : V) (hv : v ∉ B) :
    degreeIn G (insert v B) x = (if G.Adj x v then 1 else 0) + degreeIn G B x := by
  classical
  by_cases h : G.Adj x v <;> simp [degreeIn, Finset.filter_insert, h, hv, Finset.card_insert_of_notMem, Nat.add_comm]

omit [Fintype V] in
theorem pairCount_comm (G : SimpleGraph V) (B D : Finset V) :
    pairCount G B D = pairCount G D B := by
  classical
  unfold pairCount degreeIn
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [G.adj_comm]

open Classical in
omit [Fintype V] in
theorem twiceEdges_insert (G : SimpleGraph V) (B : Finset V) (v : V) (hv : v ∉ B) :
    twiceEdges G (insert v B) = twiceEdges G B + 2 * degreeIn G B v := by
  classical
  unfold twiceEdges pairCount
  rw [Finset.sum_insert hv]
  simp only [degreeIn_insert G B v _ hv, G.irrefl, ↓reduceIte, zero_add]
  rw [Finset.sum_add_distrib]
  have hsum : (∑ x ∈ B, if G.Adj x v then 1 else 0) = degreeIn G B v := by
    simp only [degreeIn, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    rw [G.adj_comm]
  rw [hsum]
  omega

omit [Fintype V] in
theorem twiceEdges_eq_zero_of_indep (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) : twiceEdges G A = 0 := by
  classical
  unfold twiceEdges pairCount
  apply Finset.sum_eq_zero
  intro x hx
  unfold degreeIn
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro y hy hxy
  exact hA hx hy hxy.ne hxy

omit [Fintype V] in
/-- The ordered-pair count is exactly twice the usual induced edge count. -/
theorem twiceEdges_eq_two_mul_induced (G : SimpleGraph V) (B : Finset V) :
    twiceEdges G B = 2 * (G.induce (B : Set V)).edgeSet.ncard := by
  classical
  have hdeg (x : ↥(B : Set V)) :
      (G.induce (B : Set V)).degree x = degreeIn G B x := by
    have h := (G.induce (B : Set V)).degree_eq_sum_if_adj (R := ℕ) x
    simp only [Nat.cast_id, SimpleGraph.induce_adj] at h
    have hs : (∑ y : ↥(B : Set V), if G.Adj x y then (1 : ℕ) else 0) =
        ∑ y ∈ B, if G.Adj x y then (1 : ℕ) else 0 := by
      exact (Finset.sum_subtype (F := inferInstanceAs (Fintype ↥(B : Set V))) B
        (fun _ => Iff.rfl) (fun y => if G.Adj x y then (1 : ℕ) else 0)).symm
    rw [hs] at h
    simpa only [degreeIn, Finset.card_eq_sum_ones, Finset.sum_filter] using h
  calc
    twiceEdges G B = ∑ x : ↥(B : Set V), degreeIn G B x := by
      unfold twiceEdges pairCount
      exact Finset.sum_subtype B (fun _ => Iff.rfl) _
    _ = ∑ x : ↥(B : Set V), (G.induce (B : Set V)).degree x := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (hdeg x).symm
    _ = 2 * (G.induce (B : Set V)).edgeSet.ncard := by
      simpa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using
        (G.induce (B : Set V)).sum_degrees_eq_twice_card_edges


/-- Greedily extend an independent set until either `k` vertices have been
reached, or every outside vertex contributes more than `t` edges.  The
invariant is stated in ordered-edge counts so it is integral for all orders. -/
theorem greedy_extension (G : SimpleGraph V) (A : Finset V) (k t : ℕ)
    (hA : G.IsIndepSet (A : Set V)) (ha : A.card ≤ k) :
    ∃ B : Finset V, A ⊆ B ∧ B.card ≤ k ∧
      twiceEdges G B ≤ 2 * t * (B.card - A.card) ∧
      (B.card = k ∨ ∀ v ∉ B, t < degreeIn G B v) := by
  classical
  let ℱ : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter fun B =>
    A ⊆ B ∧ B.card ≤ k ∧ twiceEdges G B ≤ 2 * t * (B.card - A.card)
  have hmemA : A ∈ ℱ := by
    simp [ℱ, ha, twiceEdges_eq_zero_of_indep G A hA]
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨A, hmemA⟩
  have hdata : A ⊆ B ∧ B.card ≤ k ∧
      twiceEdges G B ≤ 2 * t * (B.card - A.card) := by
    simpa [ℱ] using hB
  obtain ⟨hsub, hcard, hbound⟩ := hdata
  refine ⟨B, hsub, hcard, hbound, ?_⟩
  by_cases hk : B.card = k
  · exact Or.inl hk
  · right
    intro v hv
    by_contra hn
    have hdeg : degreeIn G B v ≤ t := by omega
    have hAB : A.card ≤ B.card := Finset.card_le_card hsub
    have hbound' : twiceEdges G (insert v B) ≤
        2 * t * ((insert v B).card - A.card) := by
      rw [twiceEdges_insert G B v hv, Finset.card_insert_of_notMem hv]
      have heq : B.card + 1 - A.card = (B.card - A.card) + 1 := by omega
      rw [heq, mul_add, mul_one]
      nlinarith
    have hmem : insert v B ∈ ℱ := by
      simp only [ℱ, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      refine ⟨Finset.Subset.trans hsub (Finset.subset_insert v B), ?_, hbound'⟩
      rw [Finset.card_insert_of_notMem hv]
      omega
    have hmax' := hmax (insert v B) hmem
    rw [Finset.card_insert_of_notMem hv] at hmax'
    omega

/-- Vertices outside `B` joined to more than half of `B`. -/
noncomputable def highNeighbors (G : SimpleGraph V) (B : Finset V) : Finset V := by
  classical
  exact (Finset.univ \ B).filter (fun v => B.card < 2 * degreeIn G B v)

@[simp] theorem mem_highNeighbors (G : SimpleGraph V) (B : Finset V) (v : V) :
    v ∈ highNeighbors G B ↔ v ∉ B ∧ B.card < 2 * degreeIn G B v := by
  classical
  simp [highNeighbors]

omit [Fintype V] in
/-- If two vertices are adjacent in a triangle-free graph, their neighborhoods
inside any fixed set are disjoint. -/
theorem degreeIn_add_le_of_adj (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (B : Finset V) {v w : V} (hvw : G.Adj v w) :
    degreeIn G B v + degreeIn G B w ≤ B.card := by
  classical
  let P := B.filter (G.Adj v)
  let Q := B.filter (G.Adj w)
  have hdis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxQ
    have hvx : G.Adj v x := (Finset.mem_filter.mp hxP).2
    have hwx : G.Adj w x := (Finset.mem_filter.mp hxQ).2
    have hi := G.isIndepSet_neighborSet_of_triangleFree hfree x
    exact hi hvx.symm hwx.symm hvw.ne hvw
  have hsub : P ∪ Q ⊆ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx <;> exact (Finset.mem_filter.mp hx).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hcard
  simpa [P, Q, degreeIn] using hcard

/-- The high-neighborhood set is independent: two of its vertices would share
a neighbor in `B`, producing a triangle. -/
theorem highNeighbors_independent (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (B : Finset V) : G.IsIndepSet (highNeighbors G B : Set V) := by
  classical
  intro v hv w hw hvw_ne hvw
  have hv' := (mem_highNeighbors G B v).mp hv
  have hw' := (mem_highNeighbors G B w).mp hw
  have hsum := degreeIn_add_le_of_adj G hfree B hvw
  omega

/-- A maximum-cardinality independent set exists, even for the empty graph. -/
theorem exists_maximum_independent_set (G : SimpleGraph V) :
    ∃ A : Finset V, G.IsIndepSet (A : Set V) ∧
      ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card := by
  classical
  let ℱ : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter
    (fun A => G.IsIndepSet (A : Set V))
  have hempty : (∅ : Finset V) ∈ ℱ := by simp [ℱ, SimpleGraph.IsIndepSet]
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨∅, hempty⟩
  refine ⟨A, ?_, ?_⟩
  · simpa [ℱ] using hA
  · intro I hI
    exact hmax I (by simp [ℱ, hI])

open Classical in
omit [Fintype V] in
/-- Neighborhood counts add over disjoint vertex sets. -/
theorem degreeIn_union (G : SimpleGraph V) (B D : Finset V) (v : V)
    (hdis : Disjoint B D) :
    degreeIn G (B ∪ D) v = degreeIn G B v + degreeIn G D v := by
  classical
  unfold degreeIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

open Classical in
omit [Fintype V] in
theorem pairCount_union_left (G : SimpleGraph V) (B C D : Finset V)
    (hdis : Disjoint B C) :
    pairCount G (B ∪ C) D = pairCount G B D + pairCount G C D := by
  classical
  exact Finset.sum_union hdis

open Classical in
omit [Fintype V] in
theorem pairCount_union_right (G : SimpleGraph V) (B C D : Finset V)
    (hdis : Disjoint C D) :
    pairCount G B (C ∪ D) = pairCount G B C + pairCount G B D := by
  classical
  unfold pairCount
  simp only [degreeIn_union G C D _ hdis, Finset.sum_add_distrib]

open Classical in
omit [Fintype V] in
/-- Ordered-edge decomposition for disjoint sets. -/
theorem twiceEdges_union (G : SimpleGraph V) (B D : Finset V)
    (hdis : Disjoint B D) :
    twiceEdges G (B ∪ D) = twiceEdges G B + twiceEdges G D + 2 * pairCount G B D := by
  unfold twiceEdges
  rw [pairCount_union_left G B D (B ∪ D) hdis,
    pairCount_union_right G B B D hdis,
    pairCount_union_right G D B D hdis,
    pairCount_comm G D B]
  omega

omit [Fintype V] in
/-- If each vertex of `D` sees at most half of `B`, then there are at most
`|B| |D| / 2` edges across the two sets. -/
theorem pairCount_le_half_mul (G : SimpleGraph V) (B D : Finset V)
    (hdeg : ∀ v ∈ D, 2 * degreeIn G B v ≤ B.card) :
    2 * pairCount G B D ≤ B.card * D.card := by
  classical
  rw [pairCount_comm G B D]
  unfold pairCount
  rw [Finset.mul_sum]
  calc
    (∑ v ∈ D, 2 * degreeIn G B v) ≤ ∑ _v ∈ D, B.card := by
      exact Finset.sum_le_sum hdeg
    _ = B.card * D.card := by simp [Nat.mul_comm]

/-- From a maximum independent set one can choose a prescribed set disjoint
from `B` and its high-neighborhood set. -/
theorem exists_low_neighbor_set (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (A B : Finset V) (hmax : ∀ I : Finset V,
      G.IsIndepSet (I : Set V) → I.card ≤ A.card)
    (d : ℕ) (hd : d + A.card + B.card ≤ Fintype.card V) :
    ∃ D : Finset V, D.card = d ∧ Disjoint B D ∧
      ∀ v ∈ D, 2 * degreeIn G B v ≤ B.card := by
  classical
  let C := highNeighbors G B
  have hC : C.card ≤ A.card := hmax C (highNeighbors_independent G hfree B)
  have hdis : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro v hvB hvC
    exact ((mem_highNeighbors G B v).mp hvC).1 hvB
  let T : Finset V := (B ∪ C)ᶜ
  have hcard : d ≤ T.card := by
    have hBC : (B ∪ C).card = B.card + C.card := Finset.card_union_of_disjoint hdis
    have hT : T.card = Fintype.card V - (B ∪ C).card := Finset.card_compl _
    have hle : (B ∪ C).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  obtain ⟨D, hDT, hD⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨D, hD, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hvB hvD
    have hvT := hDT hvD
    simp only [T, Finset.mem_compl, Finset.mem_union, not_or] at hvT
    exact hvT.1 hvB
  · intro v hvD
    have hvT := hDT hvD
    simp only [T, Finset.mem_compl, Finset.mem_union, not_or] at hvT
    have hvC : v ∉ highNeighbors G B := hvT.2
    rw [mem_highNeighbors] at hvC
    push Not at hvC
    exact hvC hvT.1

/-- The concave quadratic in the first case is maximized at the left endpoint
when `a ≥ 3k/4`.  This is an exact integer form, with no rounding losses. -/
theorem case_one_arithmetic {a b k : ℕ} (hab : a ≤ b) (hbk : b ≤ k)
    (hlarge : 3 * k ≤ 4 * a) :
    2 * (k - a) * (b - a) + b * (k - b) ≤ a * (k - a) := by
  have hak : a ≤ k := le_trans hab hbk
  have hka := Nat.sub_add_cancel hak
  have hba := Nat.sub_add_cancel hab
  have hkb := Nat.sub_add_cancel hbk
  have hmul := Nat.mul_le_mul_left (b - a) hlarge
  have hsquare : 0 ≤ (b - a) ^ 2 := Nat.zero_le _
  nlinarith

omit [Fintype V] in
/-- First case of the large-independence proof: if one vertex has enough
neighbors among the low-neighborhood vertices, those neighbors can be added
as an independent set, giving the sharp `a(k-a)/2` edge bound. -/
theorem case_one_half (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (B D : Finset V) (a k : ℕ)
    (hab : a ≤ B.card) (hbk : B.card ≤ k) (hlarge : 3 * k ≤ 4 * a)
    (hB : twiceEdges G B ≤ 2 * (k - a) * (B.card - a))
    (hdis : Disjoint B D)
    (hdeg : ∀ v ∈ D, 2 * degreeIn G B v ≤ B.card)
    (v : V) (hv : k - B.card ≤ degreeIn G D v) :
    ∃ S : Finset V, S.card = k ∧ twiceEdges G S ≤ a * (k - a) := by
  classical
  let N := D.filter (G.Adj v)
  have hN : k - B.card ≤ N.card := by simpa [N, degreeIn] using hv
  obtain ⟨E, hEN, hE⟩ := Finset.exists_subset_card_eq hN
  have hED : E ⊆ D := hEN.trans (Finset.filter_subset _ _)
  have hBE : Disjoint B E := hdis.mono_right hED
  have hi : G.IsIndepSet (E : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree v)
    intro x hx
    exact (Finset.mem_filter.mp (hEN hx)).2
  have hcross := pairCount_le_half_mul G B E (fun x hx => hdeg x (hED hx))
  refine ⟨B ∪ E, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hBE, hE, Nat.add_sub_of_le hbk]
  · rw [twiceEdges_union G B E hBE, twiceEdges_eq_zero_of_indep G E hi]
    have hn := case_one_arithmetic hab hbk hlarge
    rw [hE] at hcross
    omega

omit [Fintype V] in
/-- If greedy extension reaches its target size, the desired quadratic bound
already follows, without any triangle-free assumption. -/
theorem greedy_reaches_target (G : SimpleGraph V) (A : Finset V) (k : ℕ)
    (ha : A.card ≤ k)
    (hlarge : 3 * k ≤ 4 * A.card)
    (hreach : ∃ B : Finset V, A ⊆ B ∧ B.card = k ∧
      twiceEdges G B ≤ 2 * (k - A.card) * (B.card - A.card)) :
    ∃ S : Finset V, S.card = k ∧ twiceEdges G S ≤ A.card * (k - A.card) := by
  obtain ⟨B, _, hcard, hbound⟩ := hreach
  refine ⟨B, hcard, ?_⟩
  have htwice : 2 * (k - A.card) ≤ A.card := by omega
  have hm := Nat.mul_le_mul_right (k - A.card) htwice
  rw [hcard] at hbound
  nlinarith

omit [Fintype V] in
/-- Mantel's bound, in terms of the ordered edge count of an arbitrary induced
subgraph of a triangle-free graph. -/
theorem triangleFree_twiceEdges_le (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (F : Finset V) : 2 * twiceEdges G F ≤ F.card ^ 2 := by
  classical
  have hF : (G.induce (F : Set V)).CliqueFree 3 :=
    (G.cliqueFree_induce_iff _ _).2 (SimpleGraph.CliqueFree.cliqueFreeOn G hfree)
  have ht := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) hF
  have hc : Fintype.card ↥(F : Set V) = F.card := Fintype.card_coe F
  rw [hc] at ht
  have hchoose : (F.card % 2).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
  norm_num [hchoose] at ht
  have hmul := Nat.mul_div_le (F.card ^ 2 - (F.card % 2) ^ 2) 4
  have hs : (G.induce (F : Set V)).edgeFinset.card =
      (G.induce (F : Set V)).edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hs] at ht
  rw [twiceEdges_eq_two_mul_induced]
  omega

open Classical in
/-- The quadratic cost counted over all ordered adjacent pairs. -/
noncomputable def orderedCost (G : SimpleGraph V) (f : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * f y else 0

open Classical in
/-- Each unordered edge contributes the same product for its two darts. -/
theorem sum_darts_eq_twice_edgeCost (G : SimpleGraph V) (f : V → ℝ) :
    (∑ d : G.Dart, f d.fst * f d.snd) = 2 * FractionalRounding.edgeCost G f := by
  classical
  calc
    (∑ d : G.Dart, f d.fst * f d.snd) =
        ∑ e ∈ G.edgeFinset, ∑ d ∈ (Finset.univ : Finset G.Dart) with d.edge = e,
          f d.fst * f d.snd := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro d hd
      simp
    _ = ∑ e ∈ G.edgeFinset, 2 * FractionalRounding.edgeProduct f e := by
      apply Finset.sum_congr rfl
      intro e he
      induction e using Sym2.ind with
      | h x y =>
        have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
        let d : G.Dart := ⟨(x, y), hxy⟩
        have hfib : (Finset.univ.filter fun d' : G.Dart => d'.edge = s(x, y)) =
            {d, d.symm} := by
          simpa [d, SimpleGraph.Dart.edge] using d.edge_fiber
        rw [hfib, Finset.sum_pair (Ne.symm d.symm_ne)]
        simp only [FractionalRounding.edgeProduct_mk]
        change f x * f y + f y * f x = 2 * (f x * f y)
        ring
    _ = 2 * FractionalRounding.edgeCost G f := by
      simp only [FractionalRounding.edgeCost, Finset.mul_sum]

open Classical in
/-- Counting darts by their ordered endpoints gives the ordered quadratic cost. -/
theorem sum_darts_eq_orderedCost (G : SimpleGraph V) (f : V → ℝ) :
    (∑ d : G.Dart, f d.fst * f d.snd) = orderedCost G f := by
  classical
  let P : Finset (V × V) := Finset.univ.filter (fun xy : V × V => G.Adj xy.1 xy.2)
  have hbij : (∑ d : G.Dart, f d.fst * f d.snd) =
      ∑ xy ∈ P, f xy.1 * f xy.2 := by
    apply Finset.sum_bij (fun d _ => d.toProd)
    · intro d hd
      simp [P]
    · intro d hd d' hd' heq
      exact SimpleGraph.Dart.ext d d' heq
    · intro xy hxy
      have ha : G.Adj xy.1 xy.2 := (Finset.mem_filter.mp hxy).2
      exact ⟨⟨xy, ha⟩, Finset.mem_univ _, rfl⟩
    · intro d hd
      rfl
  rw [hbij]
  unfold orderedCost P
  rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]

/-- The ordered-adjacency objective is exactly twice the unordered-edge cost
used by the generic rounding theorem. -/
theorem orderedCost_eq_two_mul_edgeCost (G : SimpleGraph V) (f : V → ℝ) :
    orderedCost G f = 2 * FractionalRounding.edgeCost G f :=
  (sum_darts_eq_orderedCost G f).symm.trans (sum_darts_eq_twice_edgeCost G f)

open Classical in
/-- A bilinear version of the ordered adjacency objective. -/
noncomputable def orderedBilinear (G : SimpleGraph V) (f g : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * g y else 0

theorem orderedBilinear_add_left (G : SimpleGraph V) (f g h : V → ℝ) :
    orderedBilinear G (fun x => f x + g x) h =
      orderedBilinear G f h + orderedBilinear G g h := by
  classical
  unfold orderedBilinear
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases ha : G.Adj x y <;> simp [ha, add_mul]

theorem orderedBilinear_add_right (G : SimpleGraph V) (f g h : V → ℝ) :
    orderedBilinear G f (fun x => g x + h x) =
      orderedBilinear G f g + orderedBilinear G f h := by
  classical
  unfold orderedBilinear
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases ha : G.Adj x y <;> simp [ha, mul_add]

theorem orderedBilinear_scale_left (G : SimpleGraph V) (c : ℝ) (f g : V → ℝ) :
    orderedBilinear G (fun x => c * f x) g = c * orderedBilinear G f g := by
  classical
  unfold orderedBilinear
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases ha : G.Adj x y <;> simp [ha, mul_assoc]

theorem orderedBilinear_scale_right (G : SimpleGraph V) (c : ℝ) (f g : V → ℝ) :
    orderedBilinear G f (fun x => c * g x) = c * orderedBilinear G f g := by
  classical
  unfold orderedBilinear
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases ha : G.Adj x y <;> simp [ha, mul_left_comm]

/-- Indicators turn the ordered bilinear objective into the natural cross-edge
count.  The sets need not be disjoint. -/
theorem orderedBilinear_characteristic (G : SimpleGraph V) (B D : Finset V) :
    orderedBilinear G (FractionalRounding.characteristic B)
      (FractionalRounding.characteristic D) = (pairCount G B D : ℝ) := by
  classical
  unfold orderedBilinear pairCount degreeIn
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  calc
    (∑ x, ∑ y, if G.Adj x y then FractionalRounding.characteristic B x *
        FractionalRounding.characteristic D y else 0) =
        ∑ x ∈ B, ∑ y, if G.Adj x y then FractionalRounding.characteristic B x *
          FractionalRounding.characteristic D y else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ B)
      intro x _ hx
      simp [FractionalRounding.characteristic, hx]
    _ = ∑ x ∈ B, ∑ y ∈ D, if G.Adj x y then
        FractionalRounding.characteristic B x * FractionalRounding.characteristic D y else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      symm
      apply Finset.sum_subset (Finset.subset_univ D)
      intro y _ hy
      simp [FractionalRounding.characteristic, hy]
    _ = ∑ x ∈ B, ∑ y ∈ D, if G.Adj x y then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      by_cases ha : G.Adj x y <;> simp [FractionalRounding.characteristic, hx, hy, ha]

/-- Put weight one on `S`, weight `p` on `F`, and zero elsewhere, when
`S` and `F` are disjoint. -/
noncomputable def twoLevelVector (S F : Finset V) (p : ℝ) : V → ℝ :=
  fun x => FractionalRounding.characteristic S x + p * FractionalRounding.characteristic F x

omit [Fintype V] in
theorem twoLevelVector_cube (S F : Finset V) (p : ℝ)
    (hdis : Disjoint S F) (hp : 0 ≤ p ∧ p ≤ 1) :
    FractionalRounding.InUnitCube (twoLevelVector S F p) := by
  classical
  intro x
  have hn : ¬ (x ∈ S ∧ x ∈ F) := by
    intro h
    exact Finset.disjoint_left.mp hdis h.1 h.2
  by_cases hs : x ∈ S <;> by_cases hf : x ∈ F <;>
    simp_all [twoLevelVector, FractionalRounding.characteristic]

theorem twoLevelVector_sum (S F : Finset V) (p : ℝ) :
    (∑ x, twoLevelVector S F p x) = (S.card : ℝ) + p * F.card := by
  classical
  simp [twoLevelVector, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact edge-cost decomposition for a two-level vector. -/
theorem twoLevelVector_orderedCost (G : SimpleGraph V) (S F : Finset V) (p : ℝ) :
    orderedCost G (twoLevelVector S F p) =
      (twiceEdges G S : ℝ) + 2 * p * (pairCount G S F : ℝ) +
        p ^ 2 * (twiceEdges G F : ℝ) := by
  have h : orderedCost G (twoLevelVector S F p) =
      orderedBilinear G (twoLevelVector S F p) (twoLevelVector S F p) := rfl
  rw [h]
  unfold twoLevelVector
  rw [orderedBilinear_add_left, orderedBilinear_add_right, orderedBilinear_add_right,
      orderedBilinear_scale_right, orderedBilinear_scale_left, orderedBilinear_scale_left,
      orderedBilinear_scale_right]
  simp only [orderedBilinear_characteristic, twiceEdges, pairCount_comm G F S]
  ring

/-- Algebraic core of the second case.  `X` is the number of `B`--`D` edges;
`Y` is the sum of squares of the degrees from `B` into `D`; and `Z` is the
sum of squares of the degrees from `D` into `B`.  The hypotheses record the
Jensen, second-moment, and cross-edge bounds. -/
theorem case_two_arithmetic {a b k X Y Z C : ℝ}
    (hb : 0 < b) (hab : a ≤ b) (hlarge : 3 * k ≤ 4 * a)
    (hX : 2 * X ≤ b * (2 * k - a - b))
    (hY : X ^ 2 ≤ b * Y)
    (hZ : 2 * Z ≤ (2 * (k - a) + b) * X -
      (k - a) * b * (2 * k - a - b))
    (hC : C ≤ 2 * (k - a) * b * (b - a) + 2 * Z +
      b * (k ^ 2 - b ^ 2) / 2 + (k - 2 * b) * X - 3 * Y / 2) :
    C ≤ b * a * (k - a) := by
  have hg : 0 ≤ b * (2 * k - a - b) - 2 * X := by linarith
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hl : 0 ≤ 21 * a + 3 * b - 16 * k := by linarith
  have h1 : 0 ≤ b ^ 2 * (b - a) * (21 * a + 3 * b - 16 * k) := by positivity
  have h2 : 0 ≤ 2 * b * (b * (2 * k - a - b) - 2 * X) * (b - a) := by positivity
  have h3 : 0 ≤ 3 * (b * (2 * k - a - b) - 2 * X) ^ 2 := by positivity
  have hcx := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2 * b by positivity)
  have hzx := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2 * b by positivity)
  have hCbound : 2 * b * C ≤
      4 * (k - a) * b ^ 2 * (b - a) -
      2 * (k - a) * b ^ 2 * (2 * k - a - b) + b ^ 2 * (k ^ 2 - b ^ 2) +
      2 * b * (2 * (k - a) + k - b) * X - 3 * X ^ 2 := by
    nlinarith only [hcx, hzx, hY]
  have hpoly :
      4 * (2 * b ^ 2 * a * (k - a) -
        (4 * (k - a) * b ^ 2 * (b - a) -
         2 * (k - a) * b ^ 2 * (2 * k - a - b) + b ^ 2 * (k ^ 2 - b ^ 2) +
         2 * b * (2 * (k - a) + k - b) * X - 3 * X ^ 2)) =
      b ^ 2 * (b - a) * (21 * a + 3 * b - 16 * k) +
        2 * b * (b * (2 * k - a - b) - 2 * X) * (b - a) +
        3 * (b * (2 * k - a - b) - 2 * X) ^ 2 := by ring
  have hmain : 2 * b * C ≤ 2 * b * (b * a * (k - a)) := by
    nlinarith only [hCbound, hpoly, h1, h2, h3]
  exact le_of_mul_le_mul_left hmain (by positivity)

omit [Fintype V] in
/-- The number of cross-adjacencies is at most the product of the set sizes. -/
theorem pairCount_le_mul (G : SimpleGraph V) (B D : Finset V) :
    pairCount G B D ≤ B.card * D.card := by
  unfold pairCount
  calc
    (∑ v ∈ B, degreeIn G D v) ≤ ∑ _v ∈ B, D.card := by
      exact Finset.sum_le_sum (fun v _ => degreeIn_le_card G D v)
    _ = B.card * D.card := by simp

open Classical in
/-- Quantitative two-level completion estimate, before averaging over the
choice of an independent neighborhood `E`. -/
theorem completion_cost_bound (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (B E F : Finset V) (hBE : Disjoint B E)
    (hi : G.IsIndepSet (E : Set V))
    (hdeg : ∀ v ∈ F, 2 * degreeIn G B v ≤ B.card)
    (p : ℝ) (hp : 0 ≤ p) :
    orderedCost G (twoLevelVector (B ∪ E) F p) ≤
      (twiceEdges G B : ℝ) + 2 * (pairCount G B E : ℝ) +
      B.card * (p * F.card) + 2 * E.card * (p * F.card) +
      (p * F.card) ^ 2 / 2 := by
  have hs := twiceEdges_union G B E hBE
  rw [twiceEdges_eq_zero_of_indep G E hi] at hs
  have hcNat := pairCount_le_half_mul G B F hdeg
  have heNat := pairCount_le_mul G E F
  have hfNat := triangleFree_twiceEdges_le G hfree F
  have hc : (2 : ℝ) * (pairCount G B F : ℝ) ≤ (B.card : ℝ) * F.card := by
    exact_mod_cast hcNat
  have he : (pairCount G E F : ℝ) ≤ (E.card : ℝ) * F.card := by exact_mod_cast heNat
  have hf : (2 : ℝ) * (twiceEdges G F : ℝ) ≤ (F.card : ℝ) ^ 2 := by
    exact_mod_cast hfNat
  have hc' := mul_le_mul_of_nonneg_left hc hp
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * p by positivity)
  have hf' := mul_le_mul_of_nonneg_left hf (sq_nonneg p)
  rw [twoLevelVector_orderedCost, hs, pairCount_union_left G B E F hBE]
  push_cast
  nlinarith only [hc', he', hf']

open Classical in
omit [Fintype V] in
/-- Summing over choices of a center in `B`, the `B`--neighborhood edge count
is the second moment of the degrees from `D` into `B`. -/
theorem sum_neighborhood_pairCount (G : SimpleGraph V) (B D : Finset V) :
    (∑ v ∈ B, pairCount G B (D.filter (G.Adj v))) =
      ∑ w ∈ D, (degreeIn G B w) ^ 2 := by
  classical
  calc
    (∑ v ∈ B, pairCount G B (D.filter (G.Adj v))) =
        ∑ v ∈ B, ∑ w ∈ D, if G.Adj v w then degreeIn G B w else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [pairCount_comm]
      unfold pairCount
      rw [Finset.sum_filter]
    _ = ∑ w ∈ D, ∑ v ∈ B, if G.Adj v w then degreeIn G B w else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ w ∈ D, (degreeIn G B w) ^ 2 := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [← Finset.sum_filter]
      have hf : B.filter (fun v => G.Adj v w) = B.filter (G.Adj w) := by
        ext v
        simp only [Finset.mem_filter, G.adj_comm]
      rw [hf]
      simp [degreeIn, pow_two]

omit [Fintype V] in
/-- Secant bound on a bounded second moment, expressed without division. -/
theorem bounded_second_moment (G : SimpleGraph V) (B D : Finset V) (t : ℕ)
    (hlow : ∀ w ∈ D, t ≤ degreeIn G B w)
    (hhigh : ∀ w ∈ D, 2 * degreeIn G B w ≤ B.card) :
    2 * (∑ w ∈ D, (degreeIn G B w : ℝ) ^ 2) ≤
      (2 * (t : ℝ) + B.card) * (pairCount G B D : ℝ) -
        (t : ℝ) * B.card * D.card := by
  classical
  have hterm (w : V) (hw : w ∈ D) :
      2 * (degreeIn G B w : ℝ) ^ 2 ≤
        (2 * (t : ℝ) + B.card) * (degreeIn G B w : ℝ) - (t : ℝ) * B.card := by
    have hlo : (t : ℝ) ≤ degreeIn G B w := by exact_mod_cast hlow w hw
    have hhi : (2 : ℝ) * degreeIn G B w ≤ B.card := by exact_mod_cast hhigh w hw
    have hprod : 0 ≤ ((degreeIn G B w : ℝ) - t) *
        ((B.card : ℝ) - 2 * degreeIn G B w) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hprod]
  have hsum := Finset.sum_le_sum hterm
  have hcross : (∑ w ∈ D, (degreeIn G B w : ℝ)) = (pairCount G B D : ℝ) := by
    rw [pairCount_comm G B D]
    simp [pairCount]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hsum
  rw [hcross] at hsum
  nlinarith

omit [Fintype V] in
/-- The Jensen/Cauchy bound for degrees from `B` into `D`. -/
theorem degree_sum_sq_le (G : SimpleGraph V) (B D : Finset V) :
    (pairCount G B D : ℝ) ^ 2 ≤
      (B.card : ℝ) * ∑ v ∈ B, (degreeIn G D v : ℝ) ^ 2 := by
  classical
  have h := sq_sum_le_card_mul_sum_sq (s := B) (f := fun v => (degreeIn G D v : ℝ))
  have heq : (∑ v ∈ B, (degreeIn G D v : ℝ)) = (pairCount G B D : ℝ) := by
    simp [pairCount]
  simpa only [heq] using h

open Classical in
/-- The explicit local upper bound used for averaging in the second case. -/
noncomputable def localBound (G : SimpleGraph V) (B D : Finset V) (k : ℕ) (v : V) : ℝ :=
    (twiceEdges G B : ℝ) + 2 * (pairCount G B (D.filter (G.Adj v)) : ℝ) +
      ((k : ℝ) ^ 2 - (B.card : ℝ) ^ 2) / 2 +
      ((k : ℝ) - 2 * B.card) * (degreeIn G D v : ℝ) -
      3 * (degreeIn G D v : ℝ) ^ 2 / 2

/-- For a center whose neighborhood in `D` fits in the remaining capacity,
construct the fractional completion used in the second case. -/
theorem local_fractional_completion (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (B D : Finset V) (k : ℕ) (v : V)
    (hdis : Disjoint B D) (hbk : B.card ≤ k)
    (hcap : degreeIn G D v ≤ k - B.card)
    (hsize : k < B.card + D.card)
    (hdeg : ∀ w ∈ D, 2 * degreeIn G B w ≤ B.card) :
    ∃ f : V → ℝ, FractionalRounding.InUnitCube f ∧
      (∑ x, f x) = (k : ℝ) ∧ orderedCost G f ≤ localBound G B D k v := by
  classical
  let E := D.filter (G.Adj v)
  let F := D \ E
  have hED : E ⊆ D := Finset.filter_subset _ _
  have hFD : F ⊆ D := Finset.sdiff_subset
  have hBE : Disjoint B E := hdis.mono_right hED
  have hBF : Disjoint B F := hdis.mono_right hFD
  have hEF : Disjoint E F := by
    apply Finset.disjoint_left.mpr
    intro x hxE hxF
    exact (Finset.mem_sdiff.mp hxF).2 hxE
  have hSF : Disjoint (B ∪ E) F := Finset.disjoint_union_left.mpr ⟨hBF, hEF⟩
  have hEcard : E.card = degreeIn G D v := rfl
  have hFcard : F.card + E.card = D.card := by
    dsimp [F]
    rw [Finset.card_sdiff_of_subset hED]
    omega
  have hcapacity : B.card + E.card ≤ k := by rw [hEcard]; omega
  have hfpos : 0 < F.card := by omega
  have hfposR : (0 : ℝ) < F.card := by exact_mod_cast hfpos
  have hq0 : 0 ≤ (k : ℝ) - B.card - E.card := by
    have hh : (B.card : ℝ) + E.card ≤ k := by exact_mod_cast hcapacity
    linarith
  have hqle : (k : ℝ) - B.card - E.card ≤ F.card := by
    have hi : k ≤ B.card + E.card + F.card := by omega
    have hh : (k : ℝ) ≤ (B.card : ℝ) + E.card + F.card := by exact_mod_cast hi
    linarith
  let p : ℝ := ((k : ℝ) - B.card - E.card) / F.card
  have hp0 : 0 ≤ p := div_nonneg hq0 hfposR.le
  have hp1 : p ≤ 1 := (div_le_one hfposR).2 hqle
  have hpf : p * F.card = (k : ℝ) - B.card - E.card := by
    dsimp [p]
    field_simp
  have hi : G.IsIndepSet (E : Set V) := by
    apply Set.Pairwise.mono ?_ (G.isIndepSet_neighborSet_of_triangleFree hfree v)
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hdegF : ∀ w ∈ F, 2 * degreeIn G B w ≤ B.card := fun w hw => hdeg w (hFD hw)
  let f := twoLevelVector (B ∪ E) F p
  refine ⟨f, twoLevelVector_cube _ _ _ hSF ⟨hp0, hp1⟩, ?_, ?_⟩
  · dsimp [f]
    rw [twoLevelVector_sum, Finset.card_union_of_disjoint hBE, Nat.cast_add, hpf]
    ring
  · have hc := completion_cost_bound G hfree B E F hBE hi hdegF p hp0
    rw [hpf] at hc
    have hid : (B.card : ℝ) * ((k : ℝ) - B.card - E.card) +
        2 * E.card * ((k : ℝ) - B.card - E.card) +
        ((k : ℝ) - B.card - E.card) ^ 2 / 2 =
        ((k : ℝ) ^ 2 - (B.card : ℝ) ^ 2) / 2 +
          ((k : ℝ) - 2 * B.card) * E.card - 3 * (E.card : ℝ) ^ 2 / 2 := by ring
    dsimp [f, localBound]
    rw [← hEcard]
    dsimp [E] at *
    linarith

omit [Fintype V] in
/-- Exact averaged local estimate: the first variable cross-term becomes a
second moment by double counting, and the last term is Jensen's variance term. -/
theorem sum_localBound (G : SimpleGraph V) (B D : Finset V) (k : ℕ) :
    (∑ v ∈ B, localBound G B D k v) =
      (B.card : ℝ) * (twiceEdges G B : ℝ) +
      2 * (∑ w ∈ D, (degreeIn G B w : ℝ) ^ 2) +
      (B.card : ℝ) * (((k : ℝ) ^ 2 - (B.card : ℝ) ^ 2) / 2) +
      ((k : ℝ) - 2 * B.card) * (pairCount G B D : ℝ) -
      3 * (∑ v ∈ B, (degreeIn G D v : ℝ) ^ 2) / 2 := by
  classical
  have hsecond : (∑ v ∈ B, (pairCount G B (D.filter (G.Adj v)) : ℝ)) =
      ∑ w ∈ D, (degreeIn G B w : ℝ) ^ 2 := by
    have hnat := sum_neighborhood_pairCount G B D
    exact_mod_cast hnat
  have hfirst : (∑ v ∈ B, (degreeIn G D v : ℝ)) = (pairCount G B D : ℝ) := by
    simp [pairCount]
  simp only [localBound, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
  rw [hsecond, hfirst]
  ring

/-- Second case: all vertices of `B` have at most the remaining capacity in
`D`.  Averaging the explicit completions, bounding both second moments, and
rounding yields a `k`-set with at most `a(k-a)/2` induced edges. -/
theorem case_two_half (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (B D : Finset V) (a k : ℕ) (hab : a ≤ B.card) (hak : a < k)
    (hbk : B.card ≤ k) (hlarge : 3 * k ≤ 4 * a)
    (hDcard : D.card + a + B.card = 2 * k)
    (hB : twiceEdges G B ≤ 2 * (k - a) * (B.card - a))
    (hdis : Disjoint B D)
    (hlow : ∀ w ∈ D, k - a ≤ degreeIn G B w)
    (hhigh : ∀ w ∈ D, 2 * degreeIn G B w ≤ B.card)
    (hcap : ∀ v ∈ B, degreeIn G D v ≤ k - B.card) :
    ∃ S : Finset V, S.card = k ∧ twiceEdges G S ≤ a * (k - a) := by
  classical
  have hbpos : 0 < B.card := by omega
  have hbposR : (0 : ℝ) < B.card := by exact_mod_cast hbpos
  have habR : (a : ℝ) ≤ B.card := by exact_mod_cast hab
  have hlargeR : (3 : ℝ) * k ≤ 4 * a := by exact_mod_cast hlarge
  have hsize : k < B.card + D.card := by omega
  have hDcardR : (D.card : ℝ) = 2 * (k : ℝ) - a - B.card := by
    have hh : (D.card : ℝ) + a + B.card = 2 * k := by exact_mod_cast hDcard
    linarith
  let X : ℝ := pairCount G B D
  let Y : ℝ := ∑ v ∈ B, (degreeIn G D v : ℝ) ^ 2
  let Z : ℝ := ∑ w ∈ D, (degreeIn G B w : ℝ) ^ 2
  let C : ℝ := ∑ v ∈ B, localBound G B D k v
  have hX : 2 * X ≤ (B.card : ℝ) * (2 * (k : ℝ) - a - B.card) := by
    have hh : (2 : ℝ) * (pairCount G B D : ℝ) ≤ (B.card : ℝ) * D.card := by
      exact_mod_cast pairCount_le_half_mul G B D hhigh
    simpa only [X, hDcardR] using hh
  have hY : X ^ 2 ≤ (B.card : ℝ) * Y := degree_sum_sq_le G B D
  have hZ : 2 * Z ≤ (2 * ((k : ℝ) - a) + B.card) * X -
      ((k : ℝ) - a) * B.card * (2 * (k : ℝ) - a - B.card) := by
    have hh := bounded_second_moment G B D (k - a) hlow hhigh
    rw [Nat.cast_sub (le_of_lt hak), hDcardR] at hh
    exact hh
  have hBR : (twiceEdges G B : ℝ) ≤
      2 * ((k : ℝ) - a) * ((B.card : ℝ) - a) := by
    have hh : (twiceEdges G B : ℝ) ≤
        (2 : ℝ) * ((k - a : ℕ) : ℝ) * ((B.card - a : ℕ) : ℝ) := by exact_mod_cast hB
    rw [Nat.cast_sub (le_of_lt hak), Nat.cast_sub hab] at hh
    exact hh
  have hC : C ≤ 2 * ((k : ℝ) - a) * B.card * ((B.card : ℝ) - a) + 2 * Z +
      B.card * ((k : ℝ) ^ 2 - (B.card : ℝ) ^ 2) / 2 +
      ((k : ℝ) - 2 * B.card) * X - 3 * Y / 2 := by
    dsimp [C, X, Y, Z]
    rw [sum_localBound]
    have hh := mul_le_mul_of_nonneg_left hBR (show (0 : ℝ) ≤ B.card by positivity)
    nlinarith only [hh]
  have hsum := case_two_arithmetic hbposR habR hlargeR hX hY hZ hC
  have hsum' : (∑ v ∈ B, localBound G B D k v) ≤
      ∑ _v ∈ B, (a : ℝ) * ((k : ℝ) - a) := by
    simpa [C, mul_assoc] using hsum
  obtain ⟨v, hvB, hvbound⟩ :=
    Finset.exists_le_of_sum_le (Finset.card_pos.mp hbpos) hsum'
  obtain ⟨f, hf, hmass, hcost⟩ :=
    local_fractional_completion G hfree B D k v hdis hbk (hcap v hvB) hsize hhigh
  obtain ⟨S, hS, hround⟩ := FractionalRounding.exists_set_of_integer_mass G f hf k hmass
  refine ⟨S, hS, ?_⟩
  have hreal : (2 : ℝ) * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
      (a : ℝ) * ((k : ℝ) - a) := by
    rw [orderedCost_eq_two_mul_edgeCost] at hcost
    nlinarith
  rw [twiceEdges_eq_two_mul_induced]
  have hreal' : (2 : ℝ) * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
      ((a * (k - a) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hak)]
    exact hreal
  exact_mod_cast hreal'

/-- The complete greedy-and-two-cases argument, for any target size at most
half the graph.  `A` is a maximum independent set and `3k ≤ 4|A|`. -/
theorem exists_k_set_of_large_max_independent (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V))
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card)
    (k : ℕ) (hk : 2 * k ≤ Fintype.card V) (ha : A.card < k)
    (hlarge : 3 * k ≤ 4 * A.card) :
    ∃ S : Finset V, S.card = k ∧ twiceEdges G S ≤ A.card * (k - A.card) := by
  obtain ⟨B, hAB, hbk, hB, hstop⟩ :=
    greedy_extension G A k (k - A.card) hA (le_of_lt ha)
  have hab : A.card ≤ B.card := Finset.card_le_card hAB
  rcases hstop with hreach | hstop
  · apply greedy_reaches_target G A k (le_of_lt ha) hlarge
    exact ⟨B, hAB, hreach, hB⟩
  · let d := 2 * k - A.card - B.card
    have hdcard : d + A.card + B.card = 2 * k := by dsimp [d]; omega
    have hd : d + A.card + B.card ≤ Fintype.card V := by omega
    obtain ⟨D, hD, hdis, hhigh⟩ := exists_low_neighbor_set G hfree A B hmax d hd
    have hDcard : D.card + A.card + B.card = 2 * k := by omega
    have hlow : ∀ w ∈ D, k - A.card ≤ degreeIn G B w := by
      intro w hw
      have hwB : w ∉ B := by
        intro hwB
        exact Finset.disjoint_left.mp hdis hwB hw
      exact le_of_lt (hstop w hwB)
    by_cases hcase : ∃ v ∈ B, k - B.card ≤ degreeIn G D v
    · obtain ⟨v, _, hv⟩ := hcase
      exact case_one_half G hfree B D A.card k hab hbk hlarge hB hdis hhigh v hv
    · have hcap : ∀ v ∈ B, degreeIn G D v ≤ k - B.card := by
        intro v hv
        have hnot : ¬ k - B.card ≤ degreeIn G D v := fun h => hcase ⟨v, hv, h⟩
        omega
      exact case_two_half G hfree B D A.card k hab ha hbk hlarge hDcard hB hdis
        hlow hhigh hcap

/-- For a maximum independent set of size at least `3/8` of the order, a
floor half has at most `|A|(⌊n/2⌋-|A|)/2` edges.  When `|A|` is at least
`⌊n/2⌋`, the chosen half is independent.  This is an exact integer bound,
including odd orders. -/
theorem floor_half_bound_of_max_independence (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V))
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ A.card)
    (hlarge : 3 * Fintype.card V ≤ 8 * A.card) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      2 * (G.induce S).edgeSet.ncard ≤ A.card * (Fintype.card V / 2 - A.card) := by
  classical
  let k := Fintype.card V / 2
  have hk : 2 * k ≤ Fintype.card V := by dsimp [k]; omega
  by_cases ha : k ≤ A.card
  · obtain ⟨S, hSA, hS⟩ := Finset.exists_subset_card_eq ha
    have hSI : G.IsIndepSet (S : Set V) :=
      Set.Pairwise.mono (by simpa using hSA) hA
    have hzero : twiceEdges G S = 0 := twiceEdges_eq_zero_of_indep G S hSI
    refine ⟨(S : Set V), by simpa [k] using hS, ?_⟩
    rw [← twiceEdges_eq_two_mul_induced G S, hzero]
    exact Nat.zero_le _
  · have hak : A.card < k := by omega
    have hlarge' : 3 * k ≤ 4 * A.card := by omega
    obtain ⟨S, hS, hbound⟩ :=
      exists_k_set_of_large_max_independent G hfree A hA hmax k hk hak hlarge'
    refine ⟨(S : Set V), by simpa [k] using hS, ?_⟩
    rw [← twiceEdges_eq_two_mul_induced G S]
    simpa [k] using hbound

/-- The `2/5` threshold turns the sharp quadratic bound into `n²/50`, with
no parity assumption and with all arithmetic in natural numbers. -/
theorem two_fifths_arithmetic {n a k : ℕ} (hk : 2 * k ≤ n)
    (ha : 2 * n ≤ 5 * a) : 25 * a * (k - a) ≤ n ^ 2 := by
  by_cases hak : a ≤ k
  · have hkn : (2 : ℝ) * k ≤ n := by exact_mod_cast hk
    have har : (2 : ℝ) * n ≤ 5 * a := by exact_mod_cast ha
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hprod : 0 ≤ (5 * (a : ℝ) - 2 * n) * (10 * (a : ℝ) - n) :=
      mul_nonneg (by linarith) (by linarith)
    have hgap : 0 ≤ (a : ℝ) * ((n : ℝ) - 2 * k) := mul_nonneg ha0 (by linarith)
    have hreal : (25 : ℝ) * a * ((k : ℝ) - a) ≤ (n : ℝ) ^ 2 := by
      nlinarith only [hprod, hgap]
    have hreal' : ((25 * a * (k - a) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hak]
      exact hreal
    exact_mod_cast hreal'
  · have hzero : k - a = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [hzero]

/-- Every finite triangle-free graph with an independent set of size at least
`2n/5` has a `⌊n/2⌋`-vertex induced subgraph with at most `n²/50` edges.
The theorem is stated using integer inequalities and covers all parities and
the empty graph. -/
theorem exists_sparse_floor_half_of_large_independence (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (A₀ : Finset V) (hA₀ : G.IsIndepSet (A₀ : Set V))
    (hlarge : 2 * Fintype.card V ≤ 5 * A₀.card) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨A, hA, hmax⟩ := exists_maximum_independent_set G
  have hmaxA : A₀.card ≤ A.card := hmax A₀ hA₀
  have hlargeA : 2 * Fintype.card V ≤ 5 * A.card := by omega
  have hthree : 3 * Fintype.card V ≤ 8 * A.card := by omega
  obtain ⟨S, hS, hbound⟩ := floor_half_bound_of_max_independence G hfree A hA hmax hthree
  have harith := two_fifths_arithmetic (n := Fintype.card V) (a := A.card)
    (k := Fintype.card V / 2) (by omega) hlargeA
  refine ⟨S, hS, ?_⟩
  nlinarith

/-- On the upper half of `[0,k]`, the quadratic `x(k-x)` is antitone;
natural subtraction also makes the claim valid for `b ≥ k`. -/
theorem card_quadratic_antitone {a b k : ℕ} (hab : a ≤ b) (hhalf : k ≤ 2 * a) :
    b * (k - b) ≤ a * (k - a) := by
  by_cases hbk : k ≤ b
  · simp [Nat.sub_eq_zero_of_le hbk]
  · have hbk' : b ≤ k := by omega
    have hak : a ≤ k := le_trans hab hbk'
    have hka := Nat.sub_add_cancel hak
    have hkb := Nat.sub_add_cancel hbk'
    have hba := Nat.sub_add_cancel hab
    have hp := Nat.mul_le_mul_left (b - a) (show k ≤ a + b by omega)
    nlinarith

/-- The `3/8` quadratic bound stated directly in terms of any supplied
independent set, not just one already known to be maximum. -/
theorem floor_half_bound_of_independent_set (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (A₀ : Finset V)
    (hA₀ : G.IsIndepSet (A₀ : Set V))
    (hlarge : 3 * Fintype.card V ≤ 8 * A₀.card) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      2 * (G.induce S).edgeSet.ncard ≤ A₀.card * (Fintype.card V / 2 - A₀.card) := by
  obtain ⟨A, hA, hmax⟩ := exists_maximum_independent_set G
  have hmaxA := hmax A₀ hA₀
  have hlargeA : 3 * Fintype.card V ≤ 8 * A.card := by omega
  obtain ⟨S, hS, hbound⟩ := floor_half_bound_of_max_independence G hfree A hA hmax hlargeA
  have hhalf : Fintype.card V / 2 ≤ 2 * A₀.card := by omega
  have hmono := card_quadratic_antitone hmaxA hhalf
  exact ⟨S, hS, hbound.trans hmono⟩

/-- Contrapositive in the same shape as the floor-half density hypothesis. -/
theorem not_floor_half_dense_of_large_independence (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (A : Finset V) (hA : G.IsIndepSet (A : Set V))
    (hlarge : 2 * Fintype.card V ≤ 5 * A.card) :
    ¬ (∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) := by
  obtain ⟨S, hS, hedges⟩ := exists_sparse_floor_half_of_large_independence G hfree A hA hlarge
  intro hdense
  have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
  have h := hdense S hsize
  omega

/-- The two-twin blow-up of a simple graph; twins of the same vertex are
nonadjacent. -/
noncomputable def twinGraph (G : SimpleGraph V) : SimpleGraph (V × Fin 2) :=
  G.comap Prod.fst

omit [Fintype V] in
/-- A triangle in the twin blow-up would project to a triangle in `G`. -/
theorem twinGraph_triangleFree (G : SimpleGraph V) (hfree : G.CliqueFree 3) :
    (twinGraph G).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  have hxy' : G.Adj x.1 y.1 := hxy
  have hxz' : G.Adj x.1 z.1 := hxz
  have hyz' : G.Adj y.1 z.1 := hyz
  exact hfree {x.1, y.1, z.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy', hxz', hyz'⟩)

omit [Fintype V] in
/-- Duplicating an independent set gives an independent set of twice the size. -/
theorem twinGraph_independent (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) :
    (twinGraph G).IsIndepSet ((A ×ˢ (Finset.univ : Finset (Fin 2))) : Set (V × Fin 2)) := by
  classical
  intro x hx y hy hxy ha
  have hxA : x.1 ∈ A := hx.1
  have hyA : y.1 ∈ A := hy.1
  have ha' : G.Adj x.1 y.1 := ha
  exact hA hxA hyA ha'.ne ha'

/-- The fraction of the two twins of `x` contained in a set. -/
noncomputable def twinWeight (T : Finset (V × Fin 2)) : V → ℝ :=
  fun x => (∑ i : Fin 2, FractionalRounding.characteristic T (x, i)) / 2

omit [Fintype V] in
theorem twinWeight_cube (T : Finset (V × Fin 2)) :
    FractionalRounding.InUnitCube (twinWeight T) := by
  classical
  intro x
  simp only [twinWeight, Fin.sum_univ_two, FractionalRounding.characteristic]
  split_ifs <;> norm_num

theorem twinWeight_sum (T : Finset (V × Fin 2)) :
    (∑ x, twinWeight T x) = (T.card : ℝ) / 2 := by
  classical
  unfold twinWeight
  rw [← Finset.sum_div, ← Fintype.sum_prod_type]
  rw [FractionalRounding.sum_characteristic]

/-- Projecting a twin subset to fractional weights divides the ordered edge
cost by four. -/
theorem twinWeight_orderedCost (G : SimpleGraph V) (T : Finset (V × Fin 2)) :
    4 * orderedCost G (twinWeight T) =
      orderedCost (twinGraph G) (FractionalRounding.characteristic T) := by
  classical
  have hpair (x y : V) :
      4 * (twinWeight T x * twinWeight T y) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          FractionalRounding.characteristic T (x, i) *
            FractionalRounding.characteristic T (y, j) := by
    simp only [twinWeight, Fin.sum_univ_two]
    ring
  calc
    4 * orderedCost G (twinWeight T) =
        ∑ x, ∑ y, 4 * (if G.Adj x y then twinWeight T x * twinWeight T y else 0) := by
      simp [orderedCost, Finset.mul_sum]
    _ = ∑ x, ∑ y, ∑ i : Fin 2, ∑ j : Fin 2,
        if G.Adj x y then FractionalRounding.characteristic T (x, i) *
          FractionalRounding.characteristic T (y, j) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hxy : G.Adj x y
      · simp only [hxy, ↓reduceIte]
        exact hpair x y
      · simp [hxy]
    _ = orderedCost (twinGraph G) (FractionalRounding.characteristic T) := by
      simp only [orderedCost, Fintype.sum_prod_type, twinGraph, SimpleGraph.comap_adj]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]

/-- The usual unordered fractional edge cost is exactly a quarter of the
number of edges induced by the selected twins. -/
theorem twinWeight_edgeCost (G : SimpleGraph V) (T : Finset (V × Fin 2)) :
    FractionalRounding.edgeCost G (twinWeight T) =
      ((twinGraph G).induce (T : Set (V × Fin 2))).edgeSet.ncard / 4 := by
  have h := twinWeight_orderedCost G T
  rw [orderedCost_eq_two_mul_edgeCost, orderedCost_eq_two_mul_edgeCost,
    FractionalRounding.edgeCost_characteristic] at h
  linarith

/-- The fractional form of the `3/8` theorem from the paper.  For an
independent set `A` with `3n ≤ 8|A| ≤ 4n`, there is a half-mass vector of
edge cost at most `|A| (n/2 - |A|) / 2`.  The upper-size assumption is
necessary because this quadratic is negative for `|A| > n/2`. -/
theorem fractional_half_bound_of_independent_set (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (A : Finset V) (hA : G.IsIndepSet (A : Set V))
    (hlarge : 3 * Fintype.card V ≤ 8 * A.card)
    (hsmall : 2 * A.card ≤ Fintype.card V) :
    ∃ f : V → ℝ, FractionalRounding.InUnitCube f ∧
      (∑ x, f x) = (Fintype.card V : ℝ) / 2 ∧
      FractionalRounding.edgeCost G f ≤
        (A.card : ℝ) / 2 * ((Fintype.card V : ℝ) / 2 - A.card) := by
  classical
  let A₂ : Finset (V × Fin 2) := A ×ˢ Finset.univ
  have hAc : A₂.card = 2 * A.card := by simp [A₂, Finset.card_product, Nat.mul_comm]
  have hn₂ : Fintype.card (V × Fin 2) = 2 * Fintype.card V := by
    simp [Fintype.card_prod, Nat.mul_comm]
  have hlarge₂ : 3 * Fintype.card (V × Fin 2) ≤ 8 * A₂.card := by
    rw [hn₂, hAc]
    omega
  have hA₂ : (twinGraph G).IsIndepSet (A₂ : Set (V × Fin 2)) := by
    simpa [A₂] using twinGraph_independent G A hA
  obtain ⟨S, hS, hcost⟩ :=
    floor_half_bound_of_independent_set (twinGraph G) (twinGraph_triangleFree G hfree)
      A₂ hA₂ hlarge₂
  rw [hn₂] at hS hcost
  rw [hAc] at hcost
  have hhalf : 2 * Fintype.card V / 2 = Fintype.card V := by omega
  rw [hhalf] at hS hcost
  let T : Finset (V × Fin 2) := S.toFinset
  have hTS : (T : Set (V × Fin 2)) = S := by simp [T]
  have hT : T.card = Fintype.card V := by
    have hh : (T : Set (V × Fin 2)).ncard = Fintype.card V := by rw [hTS]; exact hS
    simpa using hh
  have hcost' : 2 * ((twinGraph G).induce (T : Set (V × Fin 2))).edgeSet.ncard ≤
      2 * A.card * (Fintype.card V - 2 * A.card) := by
    rw [hTS]
    exact hcost
  refine ⟨twinWeight T, twinWeight_cube T, ?_, ?_⟩
  · rw [twinWeight_sum, hT]
  · rw [twinWeight_edgeCost]
    have hr : (2 : ℝ) *
        (((twinGraph G).induce (T : Set (V × Fin 2))).edgeSet.ncard : ℝ) ≤
          2 * (A.card : ℝ) * ((Fintype.card V : ℝ) - 2 * A.card) := by
      have hh : (2 : ℝ) *
          (((twinGraph G).induce (T : Set (V × Fin 2))).edgeSet.ncard : ℝ) ≤
          ((2 * A.card : ℕ) : ℝ) * ((Fintype.card V - 2 * A.card : ℕ) : ℝ) := by
        exact_mod_cast hcost'
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hsmall, Nat.cast_mul, Nat.cast_ofNat] at hh
      exact hh
    nlinarith


/-- Set-valued version of the main theorem, using the independence number
hypothesis in the form in which it is often stated. -/
theorem exists_sparse_floor_half_of_large_independent_set (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (A : Set V) (hA : G.IsIndepSet A)
    (hlarge : 2 * Fintype.card V ≤ 5 * A.ncard) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  let T : Finset V := A.toFinset
  have hT : (T : Set V) = A := by simp [T]
  have hTc : T.card = A.ncard := by
    rw [← Set.ncard_coe_finset T, hT]
  apply exists_sparse_floor_half_of_large_independence G hfree T
  · simpa only [hT] using hA
  · simpa only [hTc] using hlarge

/-- Existential form: it is enough that *some* independent set has at least
`2n/5` vertices. -/
theorem exists_sparse_floor_half_of_independence_two_fifths (G : SimpleGraph V)
    (hfree : G.CliqueFree 3)
    (hlarge : ∃ A : Set V, G.IsIndepSet A ∧ 2 * Fintype.card V ≤ 5 * A.ncard) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨A, hA, hsize⟩ := hlarge
  exact exists_sparse_floor_half_of_large_independent_set G hfree A hA hsize


/-- In particular, a graph with such a large independent set and with every
floor-half set denser than `n²/50` must contain a triangle. -/
theorem triangle_of_floor_half_dense_of_independence_two_fifths (G : SimpleGraph V)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hlarge : ∃ A : Set V, G.IsIndepSet A ∧ 2 * Fintype.card V ≤ 5 * A.ncard) :
    ¬ G.CliqueFree 3 := by
  intro hfree
  obtain ⟨S, hS, hedge⟩ := exists_sparse_floor_half_of_independence_two_fifths G hfree hlarge
  have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
  have hcontradiction := hdense S hsize
  omega

/-- The fractional `3/8` estimate in the paper's normalized notation:
with `α = |A|/n` and `3/8 ≤ α ≤ 1/2`, a fractional half has
`β(G, f) ≤ (α/2)(1/2-α)`. -/
theorem normalized_fractional_half_bound (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (A : Finset V) (hA : G.IsIndepSet (A : Set V))
    (hn : 0 < Fintype.card V)
    (hlarge : 3 * Fintype.card V ≤ 8 * A.card)
    (hsmall : 2 * A.card ≤ Fintype.card V) :
    ∃ f : V → ℝ, FractionalRounding.InUnitCube f ∧
      (∑ x, f x) = (Fintype.card V : ℝ) / 2 ∧
      FractionalRounding.edgeCost G f / (Fintype.card V : ℝ) ^ 2 ≤
        (((A.card : ℝ) / Fintype.card V) / 2) *
          (1 / 2 - (A.card : ℝ) / Fintype.card V) := by
  obtain ⟨f, hf, hmass, hcost⟩ :=
    fractional_half_bound_of_independent_set G hfree A hA hlarge hsmall
  refine ⟨f, hf, hmass, ?_⟩
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hnormal : ((A.card : ℝ) / 2 * ((Fintype.card V : ℝ) / 2 - A.card)) /
        (Fintype.card V : ℝ) ^ 2 =
      (((A.card : ℝ) / Fintype.card V) / 2) *
        (1 / 2 - (A.card : ℝ) / Fintype.card V) := by
    field_simp
  rw [← hnormal]
  exact div_le_div_of_nonneg_right hcost (sq_nonneg _)

end LargeIndependence

#print axioms LargeIndependence.greedy_extension
#print axioms LargeIndependence.highNeighbors_independent
#print axioms LargeIndependence.case_one_half
#print axioms LargeIndependence.case_two_half
#print axioms LargeIndependence.exists_k_set_of_large_max_independent
#print axioms LargeIndependence.floor_half_bound_of_max_independence
#print axioms LargeIndependence.floor_half_bound_of_independent_set
#print axioms LargeIndependence.fractional_half_bound_of_independent_set
#print axioms LargeIndependence.exists_sparse_floor_half_of_large_independence
#print axioms LargeIndependence.not_floor_half_dense_of_large_independence
#print axioms LargeIndependence.exists_sparse_floor_half_of_large_independent_set
#print axioms LargeIndependence.exists_sparse_floor_half_of_independence_two_fifths
#print axioms LargeIndependence.normalized_fractional_half_bound
#print axioms LargeIndependence.triangle_of_floor_half_dense_of_independence_two_fifths
