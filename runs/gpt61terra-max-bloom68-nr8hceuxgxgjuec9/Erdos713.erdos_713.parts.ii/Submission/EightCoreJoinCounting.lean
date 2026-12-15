import Submission.EightCoreJoinLocal

/-!
# Four-cycle counting for the path join

The local P6-free graphs from `EightCoreJoinLocal` give a bound on rooted
four-cycles. Double-counting the same ordered four-cycles by their opposite
vertices then bounds the square-sum of codegrees.
-/
open SimpleGraph Filter Asymptotics
open scoped BigOperators
namespace Erdos713EightCoreJoin
open Erdos713EightCore

open scoped Classical in
/-- Ordered cross edges in the rooted link. -/
noncomputable def linkPairs {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    Finset (V × V) :=
  Finset.univ.filter fun xy => xy.1 ∈ linkLeft G u v ∧ xy.2 ∈ linkRight G u v ∧
    G.Adj xy.1 xy.2

open scoped Classical in
/-- An ordered cross edge is a distinct edge in the local graph. -/
theorem linkPairs_card_le_edges {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    (linkPairs G u v).card ≤ (linkGraph G u v).edgeFinset.card := by
  classical
  let f : (linkPairs G u v) → (linkGraph G u v).edgeSet := fun p => by
    have hp : p.val.1 ∈ linkLeft G u v ∧ p.val.2 ∈ linkRight G u v ∧
        G.Adj p.val.1 p.val.2 := (Finset.mem_filter.mp p.property).2
    exact ⟨s(Sum.inl ⟨p.val.1, hp.1⟩, Sum.inr ⟨p.val.2, hp.2.1⟩), hp.2.2⟩
  have hf : Function.Injective f := by
    intro p q h
    have he := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · apply Subtype.ext
      apply Prod.ext
      · exact congrArg Subtype.val (Sum.inl.inj ha)
      · exact congrArg Subtype.val (Sum.inr.inj hb)
    · cases ha
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, ← SimpleGraph.edgeFinset_card] using h

open scoped Classical in
/-- Each local side has at most the appropriate root degree. -/
theorem linkLeft_card_le_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V) : Fintype.card (linkLeft G u v) ≤ G.degree v := by
  classical
  let f : linkLeft G u v → G.neighborSet v := fun x => ⟨x.val, x.property.1⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : G.neighborSet v => z.val) h)
  have h := Fintype.card_le_of_injective f hf
  simpa only [G.card_neighborSet_eq_degree] using h

open scoped Classical in
theorem linkRight_card_le_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V) : Fintype.card (linkRight G u v) ≤ G.degree u := by
  classical
  let f : linkRight G u v → G.neighborSet u := fun x => ⟨x.val, x.property.1⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : G.neighborSet u => z.val) h)
  have h := Fintype.card_le_of_injective f hf
  simpa only [G.card_neighborSet_eq_degree] using h

open scoped Classical in
/-- The number of ordered four-cycles rooted at an oriented edge is at most
four times the sum of its endpoint degrees. -/
theorem linkPairs_card_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V)
    (hbip : G.IsBipartite) (huv : G.Adj u v) (hfree : JoinP6.Free G) :
    (linkPairs G u v).card ≤ 4 * (G.degree u + G.degree v) := by
  classical
  have h₁ := linkPairs_card_le_edges G u v
  have h₂ := linkGraph_edge_bound G u v hbip huv hfree
  have h₃ := linkLeft_card_le_degree G u v
  have h₄ := linkRight_card_le_degree G u v
  omega

open scoped Classical in
/-- The number of ordered rooted four-cycles, counted over all directed
root edges. -/
noncomputable def fourCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ u : V, ∑ v : V, if G.Adj u v then (linkPairs G u v).card else 0

open scoped Classical in
/-- Expand rooted cross edges as an ordered double sum. -/
theorem linkPairs_card_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    (linkPairs G u v).card =
      ∑ x : V, ∑ y : V, if G.Adj v x ∧ x ≠ u ∧ G.Adj u y ∧ y ≠ v ∧ G.Adj x y
        then 1 else 0 := by
  classical
  rw [linkPairs, Finset.card_filter, Fintype.sum_prod_type]
  simp only [linkLeft, linkRight, Set.mem_ofPred_eq, and_assoc]


open scoped Classical in
/-- An off-diagonal pair of common neighbors is an ordered pair of distinct
vertices satisfying the four adjacency requirements. -/
theorem common_offDiag_card_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (u x : V) :
    (Erdos713SixVertex.commonNeighbors G u x).offDiag.card =
      ∑ v : V, ∑ y : V,
        if G.Adj u v ∧ G.Adj x v ∧ G.Adj u y ∧ G.Adj x y ∧ v ≠ y then 1 else 0 := by
  classical
  have hset : (Erdos713SixVertex.commonNeighbors G u x).offDiag =
      (Finset.univ : Finset (V × V)).filter (fun z =>
        G.Adj u z.1 ∧ G.Adj x z.1 ∧ G.Adj u z.2 ∧ G.Adj x z.2 ∧ z.1 ≠ z.2) := by
    ext ⟨v, y⟩
    simp [Finset.mem_offDiag, Erdos713SixVertex.mem_commonNeighbors, and_assoc]
  rw [hset, Finset.card_filter, Fintype.sum_prod_type]

open scoped Classical in
/-- Double counting: an ordered rooted four-cycle is equivalently a pair of
distinct opposite vertices and an ordered pair of their distinct common
neighbors. -/
theorem fourCount_eq_common_offDiag {V : Type*} [Fintype V] (G : SimpleGraph V) :
    fourCount G = ∑ u : V, ∑ x : V,
      if u ≠ x then (Erdos713SixVertex.commonNeighbors G u x).offDiag.card else 0 := by
  classical
  have hp (u v x y : V) :
      (G.Adj u v ∧ G.Adj v x ∧ x ≠ u ∧ G.Adj u y ∧ y ≠ v ∧ G.Adj x y) ↔
      (u ≠ x ∧ G.Adj u v ∧ G.Adj x v ∧ G.Adj u y ∧ G.Adj x y ∧ v ≠ y) := by
    constructor
    · rintro ⟨huv, hvx, hxu, huy, hyv, hxy⟩
      exact ⟨hxu.symm, huv, hvx.symm, huy, hxy, hyv.symm⟩
    · rintro ⟨hux, huv, hxv, huy, hxy, hvy⟩
      exact ⟨huv, hxv.symm, hux.symm, huy, hvy.symm, hxy⟩
  calc
    fourCount G = ∑ u : V, ∑ v : V, ∑ x : V, ∑ y : V,
        if G.Adj u v ∧ G.Adj v x ∧ x ≠ u ∧ G.Adj u y ∧ y ≠ v ∧ G.Adj x y
          then 1 else 0 := by
      simp only [fourCount, linkPairs_card_eq_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : G.Adj u v <;> simp [h]
    _ = ∑ u : V, ∑ x : V, ∑ v : V, ∑ y : V,
        if u ≠ x ∧ G.Adj u v ∧ G.Adj x v ∧ G.Adj u y ∧ G.Adj x y ∧ v ≠ y
          then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : G.Adj u v ∧ G.Adj v x ∧ x ≠ u ∧ G.Adj u y ∧ y ≠ v ∧ G.Adj x y
      · have h' := (hp u v x y).mp h
        simp only [if_pos h, if_pos h']
      · have h' : ¬ (u ≠ x ∧ G.Adj u v ∧ G.Adj x v ∧ G.Adj u y ∧ G.Adj x y ∧ v ≠ y) :=
          fun hh => h ((hp u v x y).mpr hh)
        simp only [if_neg h, if_neg h']
    _ = ∑ u : V, ∑ x : V,
        if u ≠ x then (Erdos713SixVertex.commonNeighbors G u x).offDiag.card else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : u ≠ x
      · rw [if_pos h, common_offDiag_card_eq_sum]
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro y _
        by_cases hh : G.Adj u v ∧ G.Adj x v ∧ G.Adj u y ∧ G.Adj x y ∧ v ≠ y <;>
          simp [h, hh]
      · rw [if_neg h]
        simp [h]


open scoped Classical in
/-- Summing the degree at the initial end over all directed edges counts
    each vertex degree squared. -/
theorem sum_adj_degree_first {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ u : V, ∑ v : V, if G.Adj u v then G.degree u else 0) =
      ∑ u : V, G.degree u ^ 2 := by
  classical
  apply Finset.sum_congr rfl
  intro u _
  have hd : (∑ v : V, if G.Adj u v then (1 : ℕ) else 0) = G.degree u := by
    simpa using (G.degree_eq_sum_if_adj (R := ℕ) u).symm
  calc
    (∑ v : V, if G.Adj u v then G.degree u else 0) =
        ∑ v : V, G.degree u * (if G.Adj u v then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : G.Adj u v <;> simp [h]
    _ = G.degree u * (∑ v : V, if G.Adj u v then 1 else 0) := by
      rw [Finset.mul_sum]
    _ = G.degree u ^ 2 := by rw [hd]; ring

open scoped Classical in
/-- A rooted-cycle bound summed over the directed edges. -/
theorem fourCount_le_degree_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : JoinP6.Free G) :
    fourCount G ≤ 8 * (∑ u : V, G.degree u ^ 2) := by
  classical
  have hsecond : (∑ u : V, ∑ v : V, if G.Adj u v then G.degree v else 0) =
      ∑ u : V, G.degree u ^ 2 := by
    calc
      (∑ u : V, ∑ v : V, if G.Adj u v then G.degree v else 0) =
          ∑ v : V, ∑ u : V, if G.Adj v u then G.degree v else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : G.Adj u v
        · simp [h, h.symm]
        · have h' : ¬ G.Adj v u := fun hv => h hv.symm
          simp [h, h']
      _ = _ := sum_adj_degree_first G
  calc
    fourCount G ≤ ∑ u : V, ∑ v : V,
        if G.Adj u v then 4 * (G.degree u + G.degree v) else 0 := by
      unfold fourCount
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      by_cases h : G.Adj u v
      · simpa only [if_pos h] using linkPairs_card_bound G u v hbip h hfree
      · simp [h]
    _ = 4 * ((∑ u : V, ∑ v : V, if G.Adj u v then G.degree u else 0) +
        (∑ u : V, ∑ v : V, if G.Adj u v then G.degree v else 0)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : G.Adj u v <;> simp [h, mul_add]
    _ = 8 * (∑ u : V, G.degree u ^ 2) := by
      rw [sum_adj_degree_first G, hsecond]
      ring

open scoped Classical in
/-- The square of a finite-set cardinality counts its diagonal and off-diagonal
    ordered pairs. -/
theorem card_sq_eq_offDiag_add_card {V : Type*} (s : Finset V) :
    s.card ^ 2 = s.offDiag.card + s.card := by
  classical
  rw [Finset.offDiag_card, pow_two]
  have hd : s.card ≤ s.card * s.card := by
    cases h : s.card with
    | zero => simp
    | succ k => nlinarith
  exact (Nat.sub_add_cancel hd).symm

open scoped Classical in
/-- The sum of squared codegrees is at most the rooted four-cycle count
    plus two copies of the degree-square sum. The diagonal is handled
    separately, so no girth assumption is needed. -/
theorem sum_codegree_sq_le_fourCount {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ u : V, ∑ x : V, (Erdos713SixVertex.commonNeighbors G u x).card ^ 2) ≤
      fourCount G + 2 * (∑ u : V, G.degree u ^ 2) := by
  classical
  let d (u x : V) : ℕ := (Erdos713SixVertex.commonNeighbors G u x).card
  have hpoint (u x : V) : d u x ^ 2 ≤
      (if u ≠ x then (Erdos713SixVertex.commonNeighbors G u x).offDiag.card else 0) +
        d u x + (if x = u then G.degree u ^ 2 else 0) := by
    by_cases h : u = x
    · subst x
      have hd : d u u = G.degree u := by
        simp [d, Erdos713SixVertex.commonNeighbors, G.card_neighborFinset_eq_degree]
      simp [hd]
    · have hoff := card_sq_eq_offDiag_add_card (Erdos713SixVertex.commonNeighbors G u x)
      have h' : x ≠ u := Ne.symm h
      rw [if_pos h, if_neg h', add_zero]
      exact hoff.le
  have hsum : (∑ u : V, ∑ x : V, d u x ^ 2) ≤
      ∑ u : V, ∑ x : V,
        ((if u ≠ x then (Erdos713SixVertex.commonNeighbors G u x).offDiag.card else 0) +
          d u x + (if x = u then G.degree u ^ 2 else 0)) := by
    exact Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun x _ => hpoint u x))
  have hdeg : (∑ u : V, ∑ x : V, d u x) = ∑ u : V, G.degree u ^ 2 := by
    simpa only [d, Erdos713SixVertex.commonNeighbors] using
      Erdos713C4Upper.sum_common_neighbors_eq_sum_degree_sq G
  have hdiag : (∑ u : V, ∑ x : V, if x = u then G.degree u ^ 2 else 0) =
      ∑ u : V, G.degree u ^ 2 := by simp
  have heq : (∑ u : V, ∑ x : V,
        ((if u ≠ x then (Erdos713SixVertex.commonNeighbors G u x).offDiag.card else 0) +
          d u x + (if x = u then G.degree u ^ 2 else 0))) =
      fourCount G + 2 * (∑ u : V, G.degree u ^ 2) := by
    simp only [Finset.sum_add_distrib]
    rw [← fourCount_eq_common_offDiag G, hdeg, hdiag]
    ring
  change (∑ u : V, ∑ x : V, d u x ^ 2) ≤ _
  exact hsum.trans_eq heq


open scoped Classical in
/-- The square-sum of degrees is at most ten times the square of the order
    for a bipartite `JoinP6`-free graph. This is the main Cauchy--Schwarz step. -/
theorem bipartite_sum_degree_sq_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : JoinP6.Free G) :
    (∑ u : V, G.degree u ^ 2) ≤ 10 * (Fintype.card V) ^ 2 := by
  classical
  let S : ℕ := ∑ u : V, G.degree u ^ 2
  let d : V × V → ℕ := fun z => (Erdos713SixVertex.commonNeighbors G z.1 z.2).card
  have hcount : (∑ z : V × V, d z) = S := by
    rw [Fintype.sum_prod_type]
    change (∑ u : V, ∑ x : V, (G.neighborFinset u ∩ G.neighborFinset x).card) = _
    exact Erdos713C4Upper.sum_common_neighbors_eq_sum_degree_sq G
  have hsquares : (∑ z : V × V, d z ^ 2) ≤ 10 * S := by
    rw [Fintype.sum_prod_type]
    have hq := sum_codegree_sq_le_fourCount G
    have hf := fourCount_le_degree_sq G hbip hfree
    change (∑ u : V, ∑ x : V, d (u,x) ^ 2) ≤ _ at hq
    change fourCount G ≤ 8 * S at hf
    change _ ≤ fourCount G + 2 * S at hq
    omega
  have hcauchy : S ^ 2 ≤ (Fintype.card V) ^ 2 * (∑ z : V × V, d z ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d)
    simpa only [Finset.card_univ, Fintype.card_prod, ← pow_two, hcount, Nat.cast_id] using h
  have hprod : S * S ≤ (10 * (Fintype.card V) ^ 2) * S := by
    calc
      S * S = S ^ 2 := by ring
      _ ≤ (Fintype.card V) ^ 2 * (∑ z : V × V, d z ^ 2) := hcauchy
      _ ≤ (Fintype.card V) ^ 2 * (10 * S) := Nat.mul_le_mul_left _ hsquares
      _ = (10 * (Fintype.card V) ^ 2) * S := by ring
  change S ≤ 10 * (Fintype.card V) ^ 2
  by_cases hz : S = 0
  · simp [hz]
  · exact Nat.le_of_mul_le_mul_right hprod (Nat.pos_of_ne_zero hz)

open scoped Classical in
/-- Bipartite `JoinP6`-free hosts satisfy the cubic edge-square bound. -/
theorem bipartite_free_edge_sq_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hfree : JoinP6.Free G) :
    4 * G.edgeFinset.card ^ 2 ≤ 10 * (Fintype.card V) ^ 3 := by
  classical
  have hcauchy : (∑ x : V, G.degree x) ^ 2 ≤
      Fintype.card V * ∑ x : V, G.degree x ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x : V => G.degree x))
  rw [G.sum_degrees_eq_twice_card_edges] at hcauchy
  calc
    4 * G.edgeFinset.card ^ 2 = (2 * G.edgeFinset.card) ^ 2 := by ring
    _ ≤ Fintype.card V * ∑ x : V, G.degree x ^ 2 := hcauchy
    _ ≤ Fintype.card V * (10 * (Fintype.card V) ^ 2) :=
      Nat.mul_le_mul_left _ (bipartite_sum_degree_sq_le G hbip hfree)
    _ = 10 * (Fintype.card V) ^ 3 := by ring


open scoped Classical in
/-- The max-cut lemma removes the bipartiteness assumption on the host.
    Thus every `JoinP6`-free graph of order `n` and size `m` satisfies
    `4 m² ≤ 40 n³`. -/
theorem free_edge_sq_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : JoinP6.Free G) :
    4 * G.edgeFinset.card ^ 2 ≤ 40 * (Fintype.card V) ^ 3 := by
  classical
  obtain ⟨H, hHG, hbip, hhalf⟩ :=
    Erdos713SixVertexMaxCut.exists_bipartite_subgraph_half G
  have hfreeH : JoinP6.Free H := fun h => hfree (h.trans (SimpleGraph.IsContained.of_le hHG))
  have hH := bipartite_free_edge_sq_le H hbip hfreeH
  calc
    4 * G.edgeFinset.card ^ 2 ≤ 4 * (2 * H.edgeFinset.card) ^ 2 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hhalf 2)
    _ = 4 * (4 * H.edgeFinset.card ^ 2) := by ring
    _ ≤ 4 * (10 * (Fintype.card V) ^ 3) := Nat.mul_le_mul_left 4 hH
    _ = 40 * (Fintype.card V) ^ 3 := by ring

#print axioms linkPairs_card_le_edges
#print axioms linkPairs_card_bound
#print axioms fourCount_eq_common_offDiag
#print axioms fourCount_le_degree_sq
#print axioms sum_codegree_sq_le_fourCount
#print axioms bipartite_sum_degree_sq_le
#print axioms bipartite_free_edge_sq_le
#print axioms free_edge_sq_le
end Erdos713EightCoreJoin
