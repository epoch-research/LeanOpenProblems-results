import FormalConjecturesUtil

/-!
# Foundational Minimality & Tree Embedding Lemmas for Erdős Problem 548

This module provides:
1. Rational-to-Nat edge bound (`edgeSet_ncard_eq_edgeFinset_card`, `edge_bound_nat`).
2. Base cases `k = 0` and `k = 1` (`erdos_548_zero`, `erdos_548_one`).
3. Vertex-minimal counterexample structure (`IsMinimalCounterexample`), small subgraph edge bounds,
   the subset degree-sum identity, co-criticality (`heartsuit_sum`, `heartsuit_exists`), and degree
   corollaries (`min_degree_bound`, `exists_max_degree_ge_k`).
4. Tree leaf existence, leaf extension of copies, and greedy tree embedding up to `minDegree + 1`.
-/

open SimpleGraph Finset

namespace Erdos548

/-
## 1. Rational-to-Nat Edge Bound
-/

/-- For a simple graph `G` on a finite type, `G.edgeSet.ncard = G.edgeFinset.card`. -/
theorem edgeSet_ncard_eq_edgeFinset_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']

/-- Rational-to-Nat edge bound: if `1 ≤ k` and `((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ)`,
then `(k - 1) * n + 2 ≤ 2 * G.edgeFinset.card`. -/
theorem edge_bound_nat {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ)) :
    (k - 1) * n + 2 ≤ 2 * G.edgeFinset.card := by
  rw [edgeSet_ncard_eq_edgeFinset_card] at H
  have hq : (((k - 1) * n + 2 : ℕ) : ℚ) ≤ ((2 * G.edgeFinset.card : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub hk]
    linarith
  exact Nat.cast_le.mp hq

/-
## 2. Base Cases `k = 0` and `k = 1`
-/

/-- Base case `k = 0`: every graph on `n ≥ 1` vertices contains every graph on `Fin 1`. -/
theorem erdos_548_zero {n : ℕ} (hk : 1 ≤ n) (G : SimpleGraph (Fin n))
    (T : SimpleGraph (Fin 1)) : T.IsContained G := by
  refine ⟨⟨⟨fun _ => ⟨0, hk⟩, ?_⟩, ?_⟩⟩
  · intro u v huv
    exact False.elim (T.ne_of_adj huv (Subsingleton.elim u v))
  · intro u v _
    exact Subsingleton.elim u v

/-- Base case `k = 1`: every graph on `n ≥ 2` vertices with at least `1` edge contains every graph
on `Fin 2`. -/
theorem erdos_548_one {n : ℕ} (_hk : 2 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((1 : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin 2)) : T.IsContained G := by
  classical
  have hedge : 2 ≤ 2 * G.edgeFinset.card := by
    simpa using edge_bound_nat (le_refl 1) G H
  have hne : G.edgeFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, mul_zero] at hedge
    omega
  obtain ⟨e, he⟩ := hne
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    have huv_ne : u ≠ v := G.ne_of_adj he
    refine ⟨⟨⟨fun i => if i = 0 then u else v, ?_⟩, ?_⟩⟩
    · intro x y hxy
      have hne_xy : x ≠ y := T.ne_of_adj hxy
      fin_cases x <;> fin_cases y
      · contradiction
      · simpa using he
      · simpa using he.symm
      · contradiction
    · intro x y hxy
      fin_cases x <;> fin_cases y
      · rfl
      · exfalso
        apply huv_ne
        simpa using hxy
      · exfalso
        apply huv_ne
        simpa using hxy.symm
      · rfl

/-
## 3. Vertex-Minimal Counterexample & Co-criticality (♥) Lemmas
-/

/-- Hypothesis bundle capturing the edge-extremal properties of a vertex-minimal counterexample
`G : SimpleGraph (Fin n)` to Erdős Problem 548 at parameter `k`. -/
structure IsMinimalCounterexample (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Prop where
  hk : k + 1 ≤ n
  he : (k - 1) * n + 2 ≤ 2 * G.edgeFinset.card
  hsub : ∀ (m : ℕ) (_hm1 : k + 1 ≤ m) (_hm2 : m < n) (e : Fin m ↪ Fin n),
    2 * (G.comap e).edgeFinset.card ≤ (k - 1) * m + 1

/-- Construct `IsMinimalCounterexample` from a graph `G` not containing `T` when every smaller
graph on `m` vertices (`k + 1 ≤ m < n`) with `2 * e(G') ≥ (k - 1) * m + 2` contains `T`. -/
theorem isMinimalCounterexample_of_minimal {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {T : SimpleGraph (Fin (k + 1))} (hk : k + 1 ≤ n)
    (he : (k - 1) * n + 2 ≤ 2 * G.edgeFinset.card) (hnot : ¬ T.IsContained G)
    (hmin : ∀ (m : ℕ), k + 1 ≤ m → m < n → ∀ (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj],
      (k - 1) * m + 2 ≤ 2 * G'.edgeFinset.card → T.IsContained G') :
    IsMinimalCounterexample n k G where
  hk := hk
  he := he
  hsub := by
    intro m hm1 hm2 e
    by_contra! hlt
    have hcont : T.IsContained (G.comap e) := hmin m hm1 hm2 (G.comap e) (by omega)
    have hle : (G.comap e).IsContained G := ⟨(SimpleGraph.Embedding.comap e G).toCopy⟩
    exact hnot (hcont.trans hle)

/-- For any finite graph `H` on `V`, `2 * H.edgeFinset.card ≤ card V * (card V - 1)`. -/
theorem small_graph_edge_bound_card {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    2 * H.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← H.sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, H.degree v
    _ ≤ ∑ _v : V, (Fintype.card V - 1) := by
      apply Finset.sum_le_sum
      intro v _
      have := H.degree_lt_card_verts v
      omega
    _ = Fintype.card V * (Fintype.card V - 1) := by
      simp [Finset.sum_const, smul_eq_mul]

/-- For any graph `H : SimpleGraph (Fin m)`, `2 * H.edgeFinset.card ≤ m * (m - 1)`. -/
theorem small_subgraph_edge_bound_self {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    2 * H.edgeFinset.card ≤ m * (m - 1) := by
  simpa using small_graph_edge_bound_card H

/-- Small subgraph edge bound: for any `m ≤ k` and `H : SimpleGraph (Fin m)`,
`2 * H.edgeFinset.card ≤ (k - 1) * m`. -/
theorem small_subgraph_edge_bound {m k : ℕ} (hm : m ≤ k) (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] :
    2 * H.edgeFinset.card ≤ (k - 1) * m := by
  calc 2 * H.edgeFinset.card
    _ ≤ m * (m - 1) := small_subgraph_edge_bound_self H
    _ ≤ m * (k - 1) := Nat.mul_le_mul_left m (Nat.sub_le_sub_right hm 1)
    _ = (k - 1) * m := Nat.mul_comm _ _

/-- Small induced subgraph edge bound: for any `U : Finset (Fin n)` with `U.card ≤ k`,
`2 * (G.induce (U : Set (Fin n))).edgeFinset.card ≤ (k - 1) * U.card`. -/
theorem small_induce_edge_bound {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hU : U.card ≤ k) :
    2 * (G.induce (U : Set (Fin n))).edgeFinset.card ≤ (k - 1) * U.card := by
  have h1 := small_graph_edge_bound_card (G.induce (U : Set (Fin n)))
  have hcard : Fintype.card (U : Set (Fin n)) = U.card := Fintype.card_coe U
  rw [hcard] at h1
  calc 2 * (G.induce (U : Set (Fin n))).edgeFinset.card
    _ ≤ U.card * (U.card - 1) := h1
    _ ≤ U.card * (k - 1) := Nat.mul_le_mul_left U.card (Nat.sub_le_sub_right hU 1)
    _ = (k - 1) * U.card := Nat.mul_comm _ _

/-- The degree of a vertex `v` in `G.induce (U : Set (Fin n))` equals
`(G.neighborFinset v.1 ∩ U).card`. -/
theorem degree_induce_finset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : (U : Set (Fin n))) :
    (G.induce (U : Set (Fin n))).degree v = (G.neighborFinset v.1 ∩ U).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext w
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, SimpleGraph.mem_neighborFinset,
    SimpleGraph.induce_adj, Subtype.exists, Finset.mem_coe, Finset.mem_inter]
  exact ⟨fun ⟨a, ha, hadj, hwa⟩ => hwa ▸ ⟨hadj, ha⟩, fun ⟨hadj, hw⟩ => ⟨w, hw, hadj, rfl⟩⟩

/-- Twice the number of edges in `G.induce (U : Set (Fin n))` equals
`∑ v ∈ U, (G.neighborFinset v ∩ U).card`. -/
theorem twice_card_edgeFinset_induce {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    2 * (G.induce (U : Set (Fin n))).edgeFinset.card =
      ∑ v ∈ U, (G.neighborFinset v ∩ U).card := by
  rw [← (G.induce (U : Set (Fin n))).sum_degrees_eq_twice_card_edges]
  simp_rw [degree_induce_finset]
  exact Finset.sum_coe_sort U (fun v => (G.neighborFinset v ∩ U).card)

/-- Comapping a finite graph along an equivalence preserves `edgeFinset.card`. -/
theorem card_edgeFinset_comap_equiv {α β : Type*} [Fintype α] [Fintype β]
    (H : SimpleGraph β) [DecidableRel H.Adj] (e : α ≃ β) :
    (H.comap e).edgeFinset.card = H.edgeFinset.card := by
  have hdeg : ∀ a : α, (H.comap e).degree a = H.degree (e a) := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_map e.toEmbedding]
    congr 1
    ext b
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, SimpleGraph.mem_neighborFinset,
      SimpleGraph.comap_adj]
    exact ⟨fun ⟨x, hx, hxb⟩ => hxb ▸ hx, fun hb => ⟨e.symm b, by simpa using hb, by simp⟩⟩
  have hsum : 2 * (H.comap e).edgeFinset.card = 2 * H.edgeFinset.card := by
    rw [← (H.comap e).sum_degrees_eq_twice_card_edges, ← H.sum_degrees_eq_twice_card_edges]
    simp_rw [hdeg]
    exact Equiv.sum_comp e (fun b => H.degree b)
  omega

/-- The induced subgraph on `(Sᶜ : Set (Fin n))` has the same number of edges as the induced
subgraph on `((Sᶜ : Finset (Fin n)) : Set (Fin n))`. -/
theorem card_edgeFinset_induce_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (G.induce (Sᶜ : Set (Fin n))).edgeFinset.card =
      (G.induce ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset.card := by
  let e : (Sᶜ : Set (Fin n)) ≃ ((Sᶜ : Finset (Fin n)) : Set (Fin n)) :=
    Equiv.setCongr (Finset.coe_compl S).symm
  exact card_edgeFinset_comap_equiv (G.induce ((Sᶜ : Finset (Fin n)) : Set (Fin n))) e

/-- In a minimal counterexample, every induced subgraph on `U : Finset (Fin n)` with `U.card < n`
satisfies `2 * (G.induce (U : Set (Fin n))).edgeFinset.card ≤ (k - 1) * U.card + 1`. -/
theorem IsMinimalCounterexample.induce_edge_bound {n k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    (U : Finset (Fin n)) (hU : U.card < n) :
    2 * (G.induce (U : Set (Fin n))).edgeFinset.card ≤ (k - 1) * U.card + 1 := by
  by_cases hle : U.card ≤ k
  · exact le_trans (small_induce_edge_bound G U hle) (Nat.le_add_right _ 1)
  · let e₀ : Fin U.card ≃ (U : Set (Fin n)) := U.equivFin.symm
    let emb : Fin U.card ↪ Fin n := e₀.toEmbedding.trans (Function.Embedding.subtype _)
    have hcard : (G.comap emb).edgeFinset.card =
        (G.induce (U : Set (Fin n))).edgeFinset.card :=
      card_edgeFinset_comap_equiv (G.induce (U : Set (Fin n))) e₀
    rw [← hcard]
    exact hG.hsub U.card (by omega) hU emb

/-- Double-counting edges between `S` and `Sᶜ`:
`∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card = ∑ x ∈ S, (G.neighborFinset x \ S).card`. -/
theorem sum_card_neighborFinset_inter_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card = ∑ x ∈ S, (G.neighborFinset x \ S).card := by
  have h1 : ∀ v : Fin n, G.neighborFinset v ∩ S = S.filter (fun x => G.Adj v x) := by
    intro v
    ext x
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ x : Fin n, G.neighborFinset x \ S = Sᶜ.filter (fun v => G.Adj x v) := by
    intro x
    ext v
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  simp_rw [h1, h2, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm]

/-- Degree-sum identity on subsets: for any `S : Finset (Fin n)`,
`2 * G.edgeFinset.card = (∑ x ∈ S, (G.degree x + (G.neighborFinset x \ S).card)) + 2 * (G.induce (Sᶜ : Set (Fin n))).edgeFinset.card`. -/
theorem degree_sum_subset_identity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    2 * G.edgeFinset.card =
      (∑ x ∈ S, (G.degree x + (G.neighborFinset x \ S).card)) +
        2 * (G.induce (Sᶜ : Set (Fin n))).edgeFinset.card := by
  rw [card_edgeFinset_induce_compl, ← G.sum_degrees_eq_twice_card_edges,
    ← Finset.sum_add_sum_compl S, Finset.sum_add_distrib, add_assoc]
  congr 1
  rw [twice_card_edgeFinset_induce G Sᶜ, ← sum_card_neighborFinset_inter_compl G S,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcompl : G.neighborFinset v ∩ Sᶜ = G.neighborFinset v \ S := by
    ext w
    simp
  rw [hcompl, Finset.card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]

/-- Co-criticality sum inequality (♥): for every nonempty `S : Finset (Fin n)`,
`(k - 1) * S.card + 1 ≤ ∑ x ∈ S, (G.degree x + (G.neighborFinset x \ S).card)`. -/
theorem heartsuit_sum {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsMinimalCounterexample n k G) (S : Finset (Fin n)) (hS : S.Nonempty) :
    (k - 1) * S.card + 1 ≤ ∑ x ∈ S, (G.degree x + (G.neighborFinset x \ S).card) := by
  have hScard : 0 < S.card := Finset.card_pos.mpr hS
  have hcompl_card : S.card + Sᶜ.card = n := by
    simp [Finset.card_add_card_compl]
  have hSc_lt : Sᶜ.card < n := by omega
  have hind := hG.induce_edge_bound Sᶜ hSc_lt
  have hid := degree_sum_subset_identity G S
  rw [card_edgeFinset_induce_compl] at hid
  have hmul : (k - 1) * n = (k - 1) * S.card + (k - 1) * Sᶜ.card := by
    rw [← Nat.mul_add, hcompl_card]
  have he := hG.he
  omega

/-- Co-criticality existence lemma (♥): for every nonempty `S : Finset (Fin n)`,
there exists `x ∈ S` such that `k ≤ G.degree x + (G.neighborFinset x \ S).card`. -/
theorem heartsuit_exists {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsMinimalCounterexample n k G) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ x ∈ S, k ≤ G.degree x + (G.neighborFinset x \ S).card := by
  by_contra! hlt
  have hsum_gt := heartsuit_sum hG S hS
  obtain ⟨x₀, hx₀⟩ := hS
  have hk_pos : 1 ≤ k := by
    have := hlt x₀ hx₀
    omega
  have hsum_le : ∑ x ∈ S, (G.degree x + (G.neighborFinset x \ S).card) ≤ (k - 1) * S.card := by
    calc ∑ x ∈ S, (G.degree x + (G.neighborFinset x \ S).card)
      _ ≤ ∑ _x ∈ S, (k - 1) := by
        apply Finset.sum_le_sum
        intro x hx
        have := hlt x hx
        omega
      _ = (k - 1) * S.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  omega

/-- Minimum degree bound in a minimal counterexample: for every `x : Fin n`,
`k ≤ 2 * G.degree x`. -/
theorem min_degree_bound {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsMinimalCounterexample n k G) (x : Fin n) :
    k ≤ 2 * G.degree x := by
  obtain ⟨y, hy, hky⟩ := heartsuit_exists hG {x} (Finset.singleton_nonempty x)
  rcases Finset.mem_singleton.mp hy with rfl
  have hsub : (G.neighborFinset y \ {y}).card ≤ G.degree y := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.sdiff_subset
  omega

/-- Minimum degree bound in div form: for every `x : Fin n`, `(k + 1) / 2 ≤ G.degree x`. -/
theorem min_degree_bound_div {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsMinimalCounterexample n k G) (x : Fin n) :
    (k + 1) / 2 ≤ G.degree x := by
  have := min_degree_bound hG x
  omega

/-- Maximum degree bound in a minimal counterexample: there exists `x : Fin n` with
`k ≤ G.degree x`. -/
theorem exists_max_degree_ge_k {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsMinimalCounterexample n k G) :
    ∃ x : Fin n, k ≤ G.degree x := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, by have := hG.hk; omega⟩⟩
  obtain ⟨x, _, hkx⟩ := heartsuit_exists hG Finset.univ huniv
  have hsdiff : G.neighborFinset x \ Finset.univ = ∅ := by
    ext y
    simp
  rw [hsdiff, Finset.card_empty, add_zero] at hkx
  exact ⟨x, hkx⟩

/-
## 4. Tree Leaf & Greedy Embedding Lemmas
-/

/-- In any finite tree `T` on at least `2` vertices, for any root `r : V`, there exists a leaf
`l : V` with `l ≠ r` and `T.degree l = 1`. -/
theorem exists_leaf_ne_root {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (r : V) :
    ∃ l : V, l ≠ r ∧ T.degree l = 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, hne, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  by_cases hur : u = r
  · exact ⟨v, fun hvr => hne (hur.trans hvr.symm), hv⟩
  · exact ⟨u, hur, hu⟩

/-- Removing a leaf (vertex of degree `1`) from a tree yields a tree. -/
theorem isTree_induce_ne_of_degree_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {l : V} (hl : T.degree l = 1) :
    (T.induce {x : V | x ≠ l}).IsTree := by
  have hset : {x : V | x ≠ l} = ({l}ᶜ : Set V) := rfl
  rw [hset]
  exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce {l}ᶜ⟩

/-- If `l` has degree `1` in `T` and `T.Adj p l`, then `p` is the unique neighbor of `l` in `T`. -/
theorem eq_of_degree_eq_one_of_adj {V : Type*} {T : SimpleGraph V} {l p w : V}
    [Fintype (T.neighborSet l)] (hl : T.degree l = 1) (hpl : T.Adj p l) (hlw : T.Adj l w) :
    w = p := by
  obtain ⟨u, hlu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
  exact (huniq w hlw).trans (huniq p hpl.symm).symm

/-- Extend a copy `φ : Copy (T.induce {x : V | x ≠ l}) G` of `T - l` in `G` to a copy of `T` in `G`
by mapping the leaf `l` (with unique neighbor `p`) to a vertex `z ∉ Set.range φ` adjacent to
`φ ⟨p, hp⟩`. -/
def extendCopyOfLeaf {V W : Type*} [DecidableEq V] {T : SimpleGraph V} {G : SimpleGraph W}
    {l p : V} [Fintype (T.neighborSet l)] (hl : T.degree l = 1) (hpl : T.Adj p l)
    (hp : p ≠ l) (φ : Copy (T.induce {x : V | x ≠ l}) G) {z : W}
    (hadj : G.Adj (φ ⟨p, hp⟩) z) (hz : z ∉ Set.range φ) : Copy T G where
  toHom :=
    { toFun := fun x => if hx : x = l then z else φ ⟨x, hx⟩
      map_rel' := by
        intro x y hxy
        by_cases hx : x = l
        · subst hx
          have hyp : y = p := eq_of_degree_eq_one_of_adj hl hpl hxy
          subst hyp
          rw [dif_pos rfl, dif_neg hp]
          exact hadj.symm
        · by_cases hy : y = l
          · subst hy
            have hxp : x = p := eq_of_degree_eq_one_of_adj hl hpl hxy.symm
            subst hxp
            rw [dif_neg hp, dif_pos rfl]
            exact hadj
          · rw [dif_neg hx, dif_neg hy]
            exact φ.toHom.map_adj hxy }
  injective' := by
    intro x y hxy
    dsimp at hxy
    by_cases hx : x = l <;> by_cases hy : y = l
    · exact hx.trans hy.symm
    · rw [dif_pos hx, dif_neg hy] at hxy
      exact False.elim (hz ⟨⟨y, hy⟩, hxy.symm⟩)
    · rw [dif_neg hx, dif_pos hy] at hxy
      exact False.elim (hz ⟨⟨x, hx⟩, hxy⟩)
    · rw [dif_neg hx, dif_neg hy] at hxy
      exact congrArg Subtype.val (φ.injective hxy)

@[simp]
theorem extendCopyOfLeaf_apply_self {V W : Type*} [DecidableEq V] {T : SimpleGraph V}
    {G : SimpleGraph W} {l p : V} [Fintype (T.neighborSet l)] (hl : T.degree l = 1)
    (hpl : T.Adj p l) (hp : p ≠ l) (φ : Copy (T.induce {x : V | x ≠ l}) G) {z : W}
    (hadj : G.Adj (φ ⟨p, hp⟩) z) (hz : z ∉ Set.range φ) :
    extendCopyOfLeaf hl hpl hp φ hadj hz l = z := by
  simp [extendCopyOfLeaf]

@[simp]
theorem extendCopyOfLeaf_apply_ne {V W : Type*} [DecidableEq V] {T : SimpleGraph V}
    {G : SimpleGraph W} {l p : V} [Fintype (T.neighborSet l)] (hl : T.degree l = 1)
    (hpl : T.Adj p l) (hp : p ≠ l) (φ : Copy (T.induce {x : V | x ≠ l}) G) {z : W}
    (hadj : G.Adj (φ ⟨p, hp⟩) z) (hz : z ∉ Set.range φ) {x : V} (hx : x ≠ l) :
    extendCopyOfLeaf hl hpl hp φ hadj hz x = φ ⟨x, hx⟩ := by
  simp [extendCopyOfLeaf, hx]

/-- If `l : V` has `T.degree l = 1` with neighbor `p : V` (`T.Adj p l`), `φ` is a copy of `T - l`
in `G`, and `z : Fin n` satisfies `G.Adj (φ ⟨p, hp⟩) z` and `z ∉ Set.range φ`, then
`T.IsContained G`. -/
theorem isContained_of_leaf_extension {V : Type*} [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} {l p : V} [Fintype (T.neighborSet l)]
    (hl : T.degree l = 1) (hpl : T.Adj p l) (hp : p ≠ l)
    (φ : Copy (T.induce {x : V | x ≠ l}) G) {z : Fin n}
    (hadj : G.Adj (φ ⟨p, hp⟩) z) (hz : z ∉ Set.range φ) :
    T.IsContained G :=
  ⟨extendCopyOfLeaf hl hpl hp φ hadj hz⟩

/-- Auxiliary induction for greedy tree embedding: any tree `T` on `m ≤ d + 1` vertices can be
embedded in `G` (where `∀ x, d ≤ G.degree x`) mapping a given root `r₀` to any given `v₀`. -/
theorem greedy_tree_embedding_aux {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ x : Fin n, d ≤ G.degree x) :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
      T.IsTree → Fintype.card V = m → m ≤ d + 1 → (r₀ : V) → (v₀ : Fin n) →
      ∃ φ : Copy T G, φ r₀ = v₀
  | 0, V, _, _, _, _, _, hcard, _, r₀, _ => by
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r₀⟩
    omega
  | m + 1, V, _, _, T, _, hT, hcard, hm, r₀, v₀ => by
    by_cases hm0 : m = 0
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨⟨⟨fun _ => v₀, ?_⟩, ?_⟩, rfl⟩
      · intro x y hxy
        exact False.elim (T.ne_of_adj hxy (Subsingleton.elim x y))
      · intro x y _
        exact Subsingleton.elim x y
    · obtain ⟨l, hlr, hl⟩ := exists_leaf_ne_root T hT (by omega) r₀
      obtain ⟨p, hlp, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
      have hpl : T.Adj p l := hlp.symm
      have hp : p ≠ l := T.ne_of_adj hpl
      have hT' : (T.induce {x : V | x ≠ l}).IsTree := isTree_induce_ne_of_degree_eq_one hT hl
      have hcard' : Fintype.card {x : V | x ≠ l} = m := by
        have hc := Fintype.card_subtype_compl (fun x : V => x = l)
        have h1 : Fintype.card {x : V // x = l} = 1 := Fintype.card_unique
        change Fintype.card {x : V // ¬ x = l} = m
        omega
      obtain ⟨φ', hφ'⟩ := greedy_tree_embedding_aux G hdeg m (T.induce {x : V | x ≠ l}) hT'
        hcard' (by omega) ⟨r₀, hlr.symm⟩ v₀
      let p' : {x : V | x ≠ l} := ⟨p, hp⟩
      let u : Fin n := φ' p'
      let I : Finset (Fin n) := Finset.univ.image φ'
      have hu_mem : u ∈ I := Finset.mem_image_of_mem φ' (Finset.mem_univ p')
      have hI_card : I.card ≤ m := by
        calc I.card
          _ ≤ (Finset.univ : Finset {x : V | x ≠ l}).card := Finset.card_image_le
          _ = m := by rw [Finset.card_univ, hcard']
      have herase_card : (I.erase u).card < (G.neighborFinset u).card := by
        have h1 : (I.erase u).card = I.card - 1 := Finset.card_erase_of_mem hu_mem
        have h2 : d ≤ (G.neighborFinset u).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact hdeg u
        omega
      obtain ⟨z, hz_nb, hz_not_erase⟩ := Finset.exists_mem_notMem_of_card_lt_card herase_card
      have hadj : G.Adj u z := (G.mem_neighborFinset u z).mp hz_nb
      have hzu : z ≠ u := G.ne_of_adj hadj.symm
      have hz_range : z ∉ Set.range φ' := by
        rintro ⟨w, rfl⟩
        apply hz_not_erase
        exact Finset.mem_erase.mpr ⟨hzu, Finset.mem_image_of_mem φ' (Finset.mem_univ w)⟩
      refine ⟨extendCopyOfLeaf hl hpl hp φ' hadj hz_range, ?_⟩
      rw [extendCopyOfLeaf_apply_ne hl hpl hp φ' hadj hz_range hlr.symm, hφ']

/-- Greedy tree embedding for any finite vertex type `V`: if `∀ x : Fin n, d ≤ G.degree x`,
then any tree `T : SimpleGraph V` with `Fintype.card V ≤ d + 1` can be embedded in `G` mapping
any given `r₀ : V` to any given `v₀ : Fin n`. -/
theorem greedy_tree_embedding_of_card_le {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ x : Fin n, d ≤ G.degree x) {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hm : Fintype.card V ≤ d + 1)
    (r₀ : V) (v₀ : Fin n) :
    ∃ φ : Copy T G, φ r₀ = v₀ :=
  greedy_tree_embedding_aux G hdeg (Fintype.card V) T hT rfl hm r₀ v₀

/-- Greedy tree embedding on `Fin m`: if `∀ x : Fin n, d ≤ G.degree x`, then any tree
`T' : SimpleGraph (Fin m)` with `m ≤ d + 1` can be embedded in `G` mapping a given `r₀ : Fin m`
to any given `v₀ : Fin n`. -/
theorem greedy_tree_embedding {n d m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ x : Fin n, d ≤ G.degree x) (T' : SimpleGraph (Fin m)) [DecidableRel T'.Adj]
    (hT' : T'.IsTree) (hm : m ≤ d + 1) (r₀ : Fin m) (v₀ : Fin n) :
    ∃ φ : Copy T' G, φ r₀ = v₀ := by
  apply greedy_tree_embedding_of_card_le G hdeg T' hT' _ r₀ v₀
  simpa using hm

/-- Greedy subtree embedding: if `S_sub : Finset V` induces a subtree of `T` with
`S_sub.card ≤ d + 1` and `∀ x : Fin n, d ≤ G.degree x`, then `T.induce (S_sub : Set V)` can be
embedded in `G` mapping a given `r₀ : (S_sub : Set V)` to any given `v₀ : Fin n`. -/
theorem greedy_subtree_embedding {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ x : Fin n, d ≤ G.degree x) {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (S_sub : Finset V)
    (hS : (T.induce (S_sub : Set V)).IsTree) (hm : S_sub.card ≤ d + 1)
    (r₀ : (S_sub : Set V)) (v₀ : Fin n) :
    ∃ φ : Copy (T.induce (S_sub : Set V)) G, φ r₀ = v₀ := by
  apply greedy_tree_embedding_of_card_le G hdeg (T.induce (S_sub : Set V)) hS _ r₀ v₀
  simpa [Fintype.card_coe] using hm

end Erdos548
