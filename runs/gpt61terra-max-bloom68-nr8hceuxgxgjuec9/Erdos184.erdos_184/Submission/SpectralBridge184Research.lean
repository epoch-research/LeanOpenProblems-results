import Submission.EndpointBalance184
import Submission.EvenReduction184
import Mathlib.Combinatorics.SimpleGraph.Trails

/-!
# Arithmetic certificates for the spectral-bridge audit

These lemmas formalize three deterministic summation estimates for any
halving sequence, and prove that the ambient union of two edge-disjoint
simple paths with the same endpoints has an edge partition into at most one
fewer simple cycles than their number of common vertices. They also verify a
numerical capacity implication. They do not formalize the spectral,
probabilistic, or global routing arguments and do not prove Erdős 184.
-/

open SimpleGraph
set_option linter.style.openClassical false
open scoped BigOperators Classical

namespace Erdos184.SpectralBridgeResearch

/-- A halving sequence has at most twice its initial total mass, with a
stronger remainder term. -/
theorem halving_mass_with_remainder (p : ℕ → ℕ)
    (h : ∀ j, 2 * p (j + 1) ≤ p j) (T : ℕ) :
    (∑ j ∈ Finset.range T, p j) + 2 * p T ≤ 2 * p 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ]
      have hs := h T
      omega

/-- The logarithmic dyadic weight has total mass at most four times the
initial mass. This is the discrete ingredient behind the `p_j log(nd/p_j)`
summation; it does not itself establish the logarithmic comparison. -/
theorem halving_weighted_with_remainder (p : ℕ → ℕ)
    (h : ∀ j, 2 * p (j + 1) ≤ p j) (T : ℕ) :
    (∑ j ∈ Finset.range T, (j + 1) * p j) + (2 * T + 4) * p T ≤ 4 * p 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ]
      have hs : (T + 3) * (2 * p (T + 1)) ≤ (T + 3) * p T :=
        Nat.mul_le_mul_left (T + 3) (h T)
      nlinarith

/-- If the unresolved mass has fallen below a cap at time `s`, the entire
capped sum costs at most `s * d + 2 * d`. This is the discrete core of the
length-sensitive intersection bound, independently of any logarithms. -/
theorem halving_capped_sum (p : ℕ → ℕ)
    (h : ∀ j, 2 * p (j + 1) ≤ p j) (T s d : ℕ) (hcap : p s ≤ d) :
    (∑ j ∈ Finset.range T, min d (p j)) ≤ (s + 2) * d := by
  have hpre (u : ℕ) : (∑ j ∈ Finset.range u, min d (p j)) ≤ u * d := by
    simpa using Finset.sum_le_card_nsmul (Finset.range u) (fun j ↦ min d (p j)) d
      (fun j hj ↦ Nat.min_le_left _ _)
  by_cases hTs : T ≤ s
  · have hm := Nat.mul_le_mul_right d hTs
    nlinarith [hpre T]
  · have hsT : s ≤ T := by omega
    have hshift : ∀ j, 2 * p (s + (j + 1)) ≤ p (s + j) := by
      intro j
      simpa [Nat.add_assoc] using h (s + j)
    have htail : (∑ j ∈ Finset.range (T - s), min d (p (s + j))) ≤ 2 * p s := by
      calc
        _ ≤ ∑ j ∈ Finset.range (T - s), p (s + j) :=
          Finset.sum_le_sum (fun j hj ↦ Nat.min_le_right _ _)
        _ ≤ 2 * p s := by
          have hm := halving_mass_with_remainder (fun j ↦ p (s + j)) hshift (T - s)
          simp only [Nat.add_zero] at hm
          omega
    calc
      (∑ j ∈ Finset.range T, min d (p j)) =
          (∑ j ∈ Finset.range s, min d (p j)) +
          (∑ j ∈ Finset.range (T - s), min d (p (s + j))) := by
            simpa only [Nat.add_sub_of_le hsT] using
              Finset.sum_range_add (fun j ↦ min d (p j)) s (T - s)
      _ ≤ s * d + 2 * p s := Nat.add_le_add (hpre s) htail
      _ ≤ (s + 2) * d := by nlinarith

/-- For two edge-disjoint actual simple paths with common endpoints, the
finite-set identity underlying the cycle-rank calculation holds. The actual
cycle-partition consequence is proved below without defining cycle space. -/
theorem simple_path_union_cardinality {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (P Q : G.Walk x y)
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hE : Disjoint P.edges.toFinset Q.edges.toFinset) :
    (P.edges.toFinset ∪ Q.edges.toFinset).card + 2 =
      (P.support.toFinset ∪ Q.support.toFinset).card +
      (P.support.toFinset ∩ Q.support.toFinset).card := by
  have hpv : P.support.toFinset.card = P.length + 1 := by
    simpa only [SimpleGraph.Walk.length_support] using
      List.toFinset_card_of_nodup hP.support_nodup
  have hqv : Q.support.toFinset.card = Q.length + 1 := by
    simpa only [SimpleGraph.Walk.length_support] using
      List.toFinset_card_of_nodup hQ.support_nodup
  have hpe : P.edges.toFinset.card = P.length := by
    simpa only [SimpleGraph.Walk.length_edges] using
      List.toFinset_card_of_nodup hP.isTrail.edges_nodup
  have hqe : Q.edges.toFinset.card = Q.length := by
    simpa only [SimpleGraph.Walk.length_edges] using
      List.toFinset_card_of_nodup hQ.isTrail.edges_nodup
  have hv := Finset.card_union_add_card_inter P.support.toFinset Q.support.toFinset
  have he := Finset.card_union_of_disjoint hE
  omega



/-- Edge-disjoint simple paths with the same endpoints give a closed trail. -/
theorem two_paths_closed_trail {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (P Q : G.Walk x y)
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hE : Disjoint P.edges.toFinset Q.edges.toFinset) :
    (P.append Q.reverse).IsTrail := by
  constructor
  rw [Walk.edges_append, Walk.edges_reverse, List.nodup_append]
  refine ⟨hP.isTrail.edges_nodup, List.nodup_reverse.mpr hQ.isTrail.edges_nodup, ?_⟩
  intro a ha b hb hab
  subst b
  have ha' : a ∈ P.edges.toFinset := List.mem_toFinset.mpr ha
  have hb' : a ∈ Q.edges.toFinset := List.mem_toFinset.mpr (List.mem_reverse.mp hb)
  exact Finset.disjoint_left.mp hE ha' hb'

/-- The spanning graph of a closed trail has even degree at every vertex. -/
theorem closed_trail_even_spanning {V : Type*} [Fintype V]
    {G : SimpleGraph V} {x : V} (W : G.Walk x x) (hW : W.IsTrail) :
    EvenReduction.EvenGraph W.toSubgraph.spanningCoe := by
  classical
  let H : SimpleGraph V := W.toSubgraph.spanningCoe
  have hmem (e : Sym2 V) : e ∈ W.edges ↔ e ∈ H.edgeSet := by
    simp only [H, Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph]
  let W' : H.Walk x x := W.transfer H (fun e he ↦ (hmem e).mp he)
  have ht' : W'.IsTrail := by
    constructor
    simpa only [W', Walk.edges_transfer] using hW.edges_nodup
  have heul : W'.IsEulerian := ht'.isEulerian_of_forall_mem (by
    intro e he
    simpa only [W', Walk.edges_transfer] using (hmem e).mpr he)
  intro v
  apply heul.even_degree_iff.mpr
  intro hx
  exact (hx rfl).elim

/-- Restricting that even graph to the actual trail vertices preserves parity. -/
theorem closed_trail_even_support {V : Type*} [Fintype V]
    {G : SimpleGraph V} {x : V} (W : G.Walk x x) (hW : W.IsTrail) :
    EvenReduction.EvenGraph W.toSubgraph.coe := by
  classical
  intro v
  have he := closed_trail_even_spanning W hW v.val
  rw [Subgraph.degree_spanningCoe] at he
  rw [Subgraph.coe_degree]
  exact he

/-- A packing of cycles injects into the edges outside any chosen forest. -/
theorem cycle_packing_le_nonforest_edges {V : Type*} [Fintype V] [Nonempty V]
    (G F : SimpleGraph V) (hF : F.IsAcyclic) (C : Finset G.Subgraph)
    (hg : ∀ K ∈ C, EvenReduction.IsCycleGraph K.coe)
    (hd : (C : Set G.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet)) :
    C.card ≤ (G.edgeFinset \ F.edgeFinset).card := by
  classical
  have hex (K : G.Subgraph) (hK : K ∈ C) :
      ∃ e, e ∈ K.edgeSet ∧ e ∉ F.edgeSet := by
    by_contra hn
    push Not at hn
    obtain ⟨v, c, hc, hKc⟩ := (EvenReduction.cycle_piece_iff_walk G K).mp (hg K hK)
    have htransfer : ∀ e ∈ c.edges, e ∈ F.edgeSet := by
      intro e he
      apply hn e
      rw [← hKc, Walk.mem_edges_toSubgraph]
      exact he
    exact hF (c.transfer F htransfer) (hc.transfer htransfer)
  let f : G.Subgraph → Sym2 V := fun K ↦
    if hK : K ∈ C then Classical.choose (hex K hK) else s(Classical.arbitrary V, Classical.arbitrary V)
  have hf (K : G.Subgraph) (hK : K ∈ C) : f K ∈ K.edgeSet ∧ f K ∉ F.edgeSet := by
    dsimp only [f]
    rw [dif_pos hK]
    exact Classical.choose_spec (hex K hK)
  apply Finset.card_le_card_of_injOn f
  · intro K hK
    simp only [Finset.mem_coe, Finset.mem_sdiff, mem_edgeFinset]
    exact ⟨K.edgeSet_subset (hf K hK).1, (hf K hK).2⟩
  · intro K hK L hL heq
    by_contra hne
    have hdisj := hd hK hL hne
    exact Set.disjoint_left.mp hdisj (hf K hK).1 (heq ▸ (hf L hL).1)

/-- In a connected graph, any edge-disjoint cycle packing is at most its
cyclomatic number. This avoids formalizing a graph-theoretic cycle space. -/
theorem cycle_packing_le_cyclomatic {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (C : Finset G.Subgraph)
    (hg : ∀ K ∈ C, EvenReduction.IsCycleGraph K.coe)
    (hd : (C : Set G.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet)) :
    C.card + Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  let : Nonempty V := hconn.nonempty
  obtain ⟨T, hTG, hTree⟩ := hconn.exists_isTree_le
  have hbound := cycle_packing_le_nonforest_edges G T hTree.isAcyclic C hg hd
  have hsub : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hTG
  have hdisjcard := Finset.card_sdiff_add_card G.edgeFinset T.edgeFinset
  have htree := hTree.card_edgeFinset
  rw [Finset.union_eq_left.mpr hsub] at hdisjcard
  omega

/-- The path union on its actual support has a cycle-only edge partition
with at most one fewer cycle than its number of common vertices. -/
theorem two_paths_cycle_partition_intersections {V : Type*} [Fintype V]
    {G : SimpleGraph V} {x y : V} (P Q : G.Walk x y)
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hE : Disjoint P.edges.toFinset Q.edges.toFinset) :
    let H := (P.append Q.reverse).toSubgraph.coe
    ∃ C : Finset H.Subgraph,
      (∀ K ∈ C, EvenReduction.IsCycleGraph K.coe) ∧ IsDecomposition H C ∧
      C.card + 1 ≤ (P.support.toFinset ∩ Q.support.toFinset).card := by
  classical
  dsimp only
  let W := P.append Q.reverse
  let H : SimpleGraph W.toSubgraph.verts := W.toSubgraph.coe
  have htrail : W.IsTrail := two_paths_closed_trail P Q hP hQ hE
  have heven : EvenReduction.EvenGraph H := closed_trail_even_support W htrail
  obtain ⟨C, hg, hd, _⟩ := EvenReduction.even_graph_cycle_decomposition H heven
  have hc := cycle_packing_le_cyclomatic H W.toSubgraph_connected.coe C hg hd.1
  have hv : Fintype.card W.toSubgraph.verts =
      (P.support.toFinset ∪ Q.support.toFinset).card := by
    calc
      Fintype.card W.toSubgraph.verts = W.toSubgraph.verts.toFinset.card :=
        (Set.toFinset_card _).symm
      _ = (P.support.toFinset ∪ Q.support.toFinset).card := by
        congr 1
        ext v
        simp only [Set.mem_toFinset, Walk.mem_verts_toSubgraph, W,
          Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
          Finset.mem_union, List.mem_toFinset]
  have he : H.edgeFinset.card =
      (P.edges.toFinset ∪ Q.edges.toFinset).card := by
    calc
      H.edgeFinset.card = W.toSubgraph.edgeSet.ncard :=
        CounterexampleAnalysis.coe_edge_count G W.toSubgraph
      _ = W.edges.toFinset.card := by
        rw [Walk.edgeSet_toSubgraph]
        have heq : W.edgeSet = (W.edges.toFinset : Set (Sym2 V)) := by
          ext e
          simp
        rw [heq, Set.ncard_coe_finset]
      _ = (P.edges.toFinset ∪ Q.edges.toFinset).card := by
        congr 1
        ext e
        simp only [List.mem_toFinset, W, Walk.edges_append, Walk.edges_reverse,
          List.mem_append, List.mem_reverse, Finset.mem_union]
  have hi := simple_path_union_cardinality P Q hP hQ hE
  simp only [GreedyUpper.edgeFinset_card_eq_ncard] at hc he
  rw [hv, he] at hc
  exact ⟨C, hg, hd, by omega⟩



/-- Transport a cycle partition from a subgraph's own vertex type to its
spanning graph on the original vertex type, without increasing its size. -/
theorem lift_support_cycle_partition {V : Type*} [Fintype V]
    (G : SimpleGraph V) (A : G.Subgraph) (C : Finset A.coe.Subgraph)
    (hg : ∀ K ∈ C, EvenReduction.IsCycleGraph K.coe)
    (hd : IsDecomposition A.coe C) :
    ∃ D : Finset A.spanningCoe.Subgraph,
      (∀ K ∈ D, EvenReduction.IsCycleGraph K.coe) ∧
      IsDecomposition A.spanningCoe D ∧ D.card ≤ C.card := by
  classical
  let H := A.spanningCoe
  let f : A.coe →g H := ⟨Subtype.val, fun h ↦ h⟩
  have hfinj : Function.Injective f := Subtype.val_injective
  have heinj : Function.Injective (Sym2.map f) := Sym2.map.injective hfinj
  let D : Finset H.Subgraph := C.image (fun K ↦ K.map f)
  refine ⟨D, ?_, ?_, Finset.card_image_le⟩
  · intro L hL
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨v, c, hc, hkc⟩ := (EvenReduction.cycle_piece_iff_walk A.coe K).mp (hg K hK)
    rw [← hkc, ← Walk.toSubgraph_map]
    exact EvenReduction.cycle_walk_is_cycle_graph H (c.map f) (hc.map hfinj)
  · constructor
    · intro K hK L hL hKL
      obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hL
      have hne : K₀ ≠ L₀ := fun heq ↦ hKL (congrArg (fun K ↦ K.map f) heq)
      change Disjoint (K₀.map f).edgeSet (L₀.map f).edgeSet
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      apply Set.disjoint_left.mpr
      intro e heK heL
      obtain ⟨a, ha, hae⟩ := heK
      obtain ⟨b, hb, hbe⟩ := heL
      have hab : a = b := heinj (hae.trans hbe.symm)
      subst b
      exact Set.disjoint_left.mp (hd.1 hK₀ hL₀ hne) ha hb
    · ext e
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨K, hK, heK⟩
        exact K.edgeSet_subset heK
      · intro he
        have heA : e ∈ A.edgeSet := by
          simpa only [H, Subgraph.edgeSet_spanningCoe] using he
        have heimage : e ∈ Sym2.map Subtype.val '' A.coe.edgeSet := by
          rw [A.image_coe_edgeSet_coe]
          exact heA
        obtain ⟨e₀, he₀, rfl⟩ := heimage
        have hecover : e₀ ∈ ⋃ K ∈ C, K.edgeSet := by
          rw [hd.2]
          exact he₀
        simp only [Set.mem_iUnion] at hecover
        obtain ⟨K, hK, heK⟩ := hecover
        refine ⟨K.map f, Finset.mem_image.mpr ⟨K, hK, rfl⟩, ?_⟩
        rw [Subgraph.edgeSet_map]
        exact ⟨e₀, heK, rfl⟩

/-- The actual ambient path union has a partition into at most s-1 simple
cycles, where s counts vertices common to the two edge-disjoint paths. -/
theorem two_paths_ambient_cycle_partition_intersections {V : Type*} [Fintype V]
    {G : SimpleGraph V} {x y : V} (P Q : G.Walk x y)
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hE : Disjoint P.edges.toFinset Q.edges.toFinset) :
    let H := (P.append Q.reverse).toSubgraph.spanningCoe
    H.edgeFinset = P.edges.toFinset ∪ Q.edges.toFinset ∧
      ∃ D : Finset H.Subgraph,
        (∀ K ∈ D, EvenReduction.IsCycleGraph K.coe) ∧ IsDecomposition H D ∧
        D.card + 1 ≤ (P.support.toFinset ∩ Q.support.toFinset).card := by
  classical
  dsimp only
  constructor
  · ext e
    simp only [SimpleGraph.mem_edgeFinset, Subgraph.edgeSet_spanningCoe,
      Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_reverse,
      List.mem_append, List.mem_reverse, Finset.mem_union, List.mem_toFinset]
  · obtain ⟨C, hg, hd, hc⟩ := two_paths_cycle_partition_intersections P Q hP hQ hE
    obtain ⟨D, hgD, hdD, hD⟩ :=
      lift_support_cycle_partition G (P.append Q.reverse).toSubgraph C hg hd
    exact ⟨D, hgD, hdD, by omega⟩

/-- A minimum connector length gives the elementary reservoir-capacity
obstruction. The disjointness-to-inequality premise is combinatorial and is
not formalized here. -/
theorem routed_demand_capacity (closed minLength reserveEdges : ℕ)
    (h : closed * minLength ≤ reserveEdges) (hpos : 0 < minLength) :
    closed ≤ reserveEdges / minLength := by
  exact Nat.le_div_iff_mul_le hpos |>.2 h

#print axioms halving_mass_with_remainder
#print axioms halving_weighted_with_remainder
#print axioms halving_capped_sum
#print axioms simple_path_union_cardinality
#print axioms two_paths_closed_trail
#print axioms closed_trail_even_spanning
#print axioms closed_trail_even_support
#print axioms cycle_packing_le_nonforest_edges
#print axioms cycle_packing_le_cyclomatic
#print axioms two_paths_cycle_partition_intersections
#print axioms lift_support_cycle_partition
#print axioms two_paths_ambient_cycle_partition_intersections
#print axioms routed_demand_capacity

end Erdos184.SpectralBridgeResearch
