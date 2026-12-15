/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.PathPrim

/-!
# Lovász Path Decomposition, Sparse-Endpoint Splitting, Tree `T`-Joins, and `K_{t,t}` Cycles

This module formalizes four decomposition engines built on `SimplePath`:
1. **`erdos_gallai_nlogn`**: Every `N`-vertex graph decomposes into at most
   `2 * N * (Nat.log 2 N + 2)` cycles and single edges (via `krivelevich_dfs_cycle` on cores).
2. **`acyclic_tjoin_paths`**: For any acyclic graph `F` and vertex subset `T` having even
   intersection with every connected component of `F`, there exist `T.card / 2` pairwise
   edge-disjoint `SimplePath F`s whose `T.card` endpoints form a bijection with `T`.
3. **`exists_path_decomp_le_card` & `exists_sparse_path_edge_decomp`**: Simultaneous ray-flip
   proof of Lovász's path decomposition (`≤ |V|` simple paths, zero cycles needed!) combined with
   Conlon–Fox–Sudakov Lemma 2.5 (`sparseends`) yielding `≤ |V|` paths of per-vertex endpoint
   multiplicity `≤ Nat.sqrt (2 * |V|) + 1` plus `≤ 2 * |V|` single edges.
4. **`completeBipartite_decomp`**: Explicit `Fin t` Hamilton-cycle decomposition of complete
   bipartite subgraphs `K(U, S)` into at most `3 * U.card / 2 + S.card ^ 2` cycles and edges.
-/

open SimpleGraph

namespace Erdos184Proof

/- ### 1. `O(N log N)` Erdős–Gallai Cycle-and-Edge Decomposition -/

open scoped Classical in
private lemma peel_dyadic_step {V : Type*} [Fintype V] :
    ∀ (j : ℕ) (r : ℕ) (G' : SimpleGraph V),
      1 ≤ Fintype.card V →
      r ≤ 2 * Fintype.card V →
      G'.edgeFinset.card ≤ 2 ^ (j + 1) * Fintype.card V + r * 2 ^ (j + 1) →
      (∀ H : SimpleGraph V, H.edgeFinset.card ≤ 2 ^ (j + 1) * Fintype.card V →
        HasCycleEdgeDecomp H (2 * (j + 2) * Fintype.card V)) →
      HasCycleEdgeDecomp G' (2 * (j + 2) * Fintype.card V + r) := by
  intro j r
  induction r with
  | zero =>
    intro G' _ _ hcard hbase
    simpa using hbase G' (by simpa using hcard)
  | succ r' ih =>
    intro G' hN hr hcard hbase
    by_cases hle : G'.edgeFinset.card ≤ 2 ^ (j + 1) * Fintype.card V + r' * 2 ^ (j + 1)
    · exact (ih G' hN (by omega) hle hbase).mono (by omega)
    · push Not at hle
      set d := 2 ^ (j + 1)
      have hd_two : 2 ≤ d := by
        have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hm_gt : d * Fintype.card V < G'.edgeFinset.card := by
        have : d * Fintype.card V ≤ d * Fintype.card V + r' * d := Nat.le_add_right _ _
        omega
      have hnot_deg : ¬ G'.IsDegenerate d := by
        intro hdeg
        have hle_deg := card_edgeFinset_le_of_isDegenerate hdeg
        omega
      unfold IsDegenerate at hnot_deg
      push Not at hnot_deg
      obtain ⟨S, hS_ne, hS_deg⟩ := hnot_deg
      let H := G'.induce (S : Set V)
      have hS_gt : 1 < Fintype.card ↥S := by
        obtain ⟨x, hx⟩ := hS_ne
        have hdx := hS_deg x hx
        have hsub : G'.neighborsWithin S x ⊆ S.erase x := by
          intro y hy
          change y ∈ S.filter (G'.Adj x) at hy
          rw [Finset.mem_filter] at hy
          exact Finset.mem_erase.mpr ⟨hy.2.ne.symm, hy.1⟩
        have hlt : (G'.neighborsWithin S x).card < S.card := by
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_lt_of_mem hx
          omega
        rw [Fintype.card_coe]
        omega
      have hexp : ∀ W : Finset ↥S, (1 + 1) / 2 ≤ W.card → W.card ≤ 1 →
          d ≤ (extNeighborhood H W).card := by
        intro W hW1 hW2
        have hWcard : W.card = 1 := by omega
        obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hWcard
        have hw_deg := hS_deg w.1 w.2
        have hinj : (G'.neighborsWithin S w.1).card ≤ (extNeighborhood H {w}).card := by
          refine Finset.card_le_card_of_injOn
            (fun y ↦ if hy : y ∈ S then ⟨y, hy⟩ else w) ?_ ?_
          · intro y hy
            rw [Finset.mem_coe] at hy ⊢
            change y ∈ S.filter (G'.Adj w.1) at hy
            rw [Finset.mem_filter] at hy
            have hyS : y ∈ S := hy.1
            simp only [extNeighborhood, Finset.mem_filter,
              Finset.mem_univ, Finset.mem_singleton, true_and]
            refine ⟨?_, ⟨w, rfl, ?_⟩⟩
            · intro hEq
              have hEq' : y = w.1 := by simpa [Subtype.ext_iff, dif_pos hyS] using hEq
              exact hy.2.ne.symm hEq'
            · change G'.Adj w.1 (if hy : y ∈ S then ⟨y, hy⟩ else w).1
              simpa [dif_pos hyS] using hy.2
          · intro y₁ hy₁ y₂ hy₂ hEq
            rw [Finset.mem_coe] at hy₁ hy₂
            change y₁ ∈ S.filter (G'.Adj w.1) at hy₁
            change y₂ ∈ S.filter (G'.Adj w.1) at hy₂
            rw [Finset.mem_filter] at hy₁ hy₂
            simpa [dif_pos hy₁.1, dif_pos hy₂.1, Subtype.ext_iff] using hEq
        omega
      obtain ⟨u_S, c_S, hc_S, hlen_S⟩ :=
        krivelevich_dfs_cycle H (k₀ := 1) (t := d) le_rfl hd_two hS_gt hexp
      let emb : H ↪g G' := Embedding.induce (S : Set V)
      let c : G'.Walk u_S.1 u_S.1 := c_S.map emb.toHom
      have hc : c.IsCycle := hc_S.map emb.injective
      have hclen : d + 1 ≤ c.length := by
        have hmap_len : c.length = c_S.length := Walk.length_map _ _
        omega
      set m'' := (G' \ c.toSubgraph.spanningCoe).edgeFinset.card
      have hcard_eq : ∀ (inst : Fintype (G' \ c.toSubgraph.spanningCoe).edgeSet),
          (@edgeFinset V (G' \ c.toSubgraph.spanningCoe) inst).card = m'' := by
        intro inst
        congr 2
        exact Subsingleton.elim _ _
      have hsdiff := card_edgeFinset_sdiff_cycle hc
      rw [hcard_eq] at hsdiff
      have hm''_le : m'' ≤ d * Fintype.card V + r' * d := by
        have hadd_d : d * Fintype.card V + (r' + 1) * d = d * Fintype.card V + r' * d + d := by
          ring
        omega
      have hrec := ih (G' \ c.toSubgraph.spanningCoe) hN (by omega)
        (by rw [hcard_eq]; exact hm''_le) hbase
      have hpeel := HasCycleEdgeDecomp.peel_cycle hc hrec
      exact hpeel.mono (by omega)

open scoped Classical in
/-- Every finite simple graph on `N` vertices decomposes into at most
`2 * N * (Nat.log 2 N + 2)` cycles and single edges. -/
theorem erdos_gallai_nlogn {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasCycleEdgeDecomp G (2 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 2)) := by
  set N := Fintype.card V
  by_cases hN0 : N = 0
  · have hzero : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e with
      | h a b =>
        have : Fintype.card V = 0 := hN0
        exact Nat.not_lt_zero 0 (this ▸ Fintype.card_pos_iff.mpr ⟨a⟩)
    exact (HasCycleEdgeDecomp.of_card_edgeFinset G).mono (by omega)
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hlevels : ∀ j : ℕ, ∀ H : SimpleGraph V,
        H.edgeFinset.card ≤ 2 ^ (j + 1) * N →
        HasCycleEdgeDecomp H (2 * (j + 2) * N) := by
      intro j
      induction j with
      | zero =>
        intro H hH
        exact (HasCycleEdgeDecomp.of_card_edgeFinset H).mono (by
          simp only [Nat.reduceAdd, pow_one] at hH ⊢
          omega)
      | succ j' ih =>
        intro H hH
        have hle : H.edgeFinset.card ≤ 2 ^ (j' + 1) * N + (2 * N) * 2 ^ (j' + 1) := by
          have hstep : 2 ^ (j' + 1 + 1) = 2 * 2 ^ (j' + 1) := by ring
          rw [hstep] at hH
          nlinarith
        exact (peel_dyadic_step j' (2 * N) H hN1 le_rfl hle ih).mono (by
          change 2 * (j' + 2) * N + 2 * N ≤ 2 * (j' + 1 + 2) * N
          ring_nf; omega)
    have hG_edges : G.edgeFinset.card ≤ N * N := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      have hdeg : ∀ v : V, G.degree v < N := fun v ↦ G.degree_lt_card_verts v
      have hsum_le : ∑ v : V, G.degree v ≤ ∑ _v : V, N :=
        Finset.sum_le_sum (fun v _ ↦ le_of_lt (hdeg v))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_le
      have hNN : Fintype.card V * N = N * N := rfl
      rw [hNN] at hsum_le
      omega
    have hN_lt_pow : N ≤ 2 ^ (Nat.log 2 N + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by omega) N)
    have hG_pow : G.edgeFinset.card ≤ 2 ^ (Nat.log 2 N + 1) * N :=
      le_trans hG_edges (Nat.mul_le_mul_right N hN_lt_pow)
    exact (hlevels (Nat.log 2 N) G hG_pow).mono (by
      have hcomm : 2 * (Nat.log 2 N + 2) * N = 2 * N * (Nat.log 2 N + 2) := by ring
      omega)

/- ### 2. Acyclic `T`-Join Path Decomposition (`acyclic_tjoin_paths`) -/

open scoped Classical in
/-- Every finite acyclic graph in which all vertices have even degree is `⊥`. -/
lemma isAcyclic_eq_bot_of_all_even_degree {V : Type*} [Fintype V] {J : SimpleGraph V}
    (hacyc : J.IsAcyclic) (heven : ∀ v : V, Even (J.degree v)) : J = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  let C := J.connectedComponentMk u
  have htree : C.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent C
  have huC : u ∈ C.supp := by simp [C]
  have hvC : v ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound ⟨Walk.cons huv.symm Walk.nil⟩
  have : Nontrivial C.supp := ⟨⟨u, huC⟩, ⟨v, hvC⟩, fun h ↦ huv.ne (Subtype.ext_iff.mp h)⟩
  obtain ⟨x, hx1⟩ := htree.exists_vert_degree_one_of_nontrivial
  have hdeg_eq : J.degree x.1 = C.toSimpleGraph.degree x := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y hy ↦ ⟨y, ?_⟩) ?_ ?_ ?_
    · rw [mem_neighborFinset] at hy
      change y ∈ C.supp
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound ⟨Walk.cons hy.symm Walk.nil⟩).trans
        ((ConnectedComponent.mem_supp_iff C x.1).mp x.2)
    · intro y hy
      rw [mem_neighborFinset] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ hEq
      exact Subtype.ext_iff.mp hEq
    · intro z hz
      rw [mem_neighborFinset] at hz
      exact ⟨z.1, (mem_neighborFinset J x.1 z.1).mpr hz, Subtype.ext rfl⟩
  have h1 : J.degree x.1 = 1 := hdeg_eq.trans hx1
  obtain ⟨m, hm⟩ := heven x.1
  omega

open scoped Classical in
private lemma single_edge_walk_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x y : V} (hadj : G.Adj x y) (w : V) :
    (Walk.cons hadj Walk.nil).toSubgraph.spanningCoe.degree w =
      if w = x ∨ w = y then 1 else 0 := by
  let E1 := (Walk.cons hadj Walk.nil).toSubgraph.spanningCoe
  have hadj_E1 : ∀ a b : V, E1.Adj a b ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    intro a b
    rw [Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges]
    simp
  split_ifs with hw
  · rcases hw with rfl | rfl
    · have heq : E1.neighborFinset w = {y} := by
        ext t
        rw [mem_neighborFinset, Finset.mem_singleton, hadj_E1]
        constructor
        · rintro (⟨_, rfl⟩ | ⟨hEq, _⟩)
          · rfl
          · exact False.elim (hadj.ne hEq)
        · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
      rw [← card_neighborFinset_eq_degree, heq, Finset.card_singleton]
    · have heq : E1.neighborFinset w = {x} := by
        ext t
        rw [mem_neighborFinset, Finset.mem_singleton, hadj_E1]
        constructor
        · rintro (⟨hEq, _⟩ | ⟨_, rfl⟩)
          · exact False.elim (hadj.ne.symm hEq)
          · rfl
        · rintro rfl; exact Or.inr ⟨rfl, rfl⟩
      rw [← card_neighborFinset_eq_degree, heq, Finset.card_singleton]
  · push Not at hw
    have heq : E1.neighborFinset w = ∅ := by
      ext t
      rw [mem_neighborFinset, hadj_E1]
      simp [hw.1, hw.2]
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_empty]

open scoped Classical in
/-- Degree of each vertex in `P.graph` is `1` at `P.u` and `P.v`, and `0` or `2` elsewhere. -/
lemma simplePath_degree_parity {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : SimplePath G) (w : V) :
    Odd (P.graph.degree w) ↔ w = P.u ∨ w = P.v := by
  have aux : ∀ {a b : V} (p : G.Walk a b) (hp : p.IsPath),
      a ≠ b → (Odd (p.toSubgraph.spanningCoe.degree w) ↔ w = a ∨ w = b) := by
    intro a b p hp
    induction p with
    | nil => intro hne; exact False.elim (hne rfl)
    | @cons x y z hadj p' ih =>
      intro hxz
      cases p' with
      | nil =>
        rw [single_edge_walk_degree hadj w]
        split_ifs with hw <;> simp [hw]
      | cons hadj' p'' =>
        let q := Walk.cons hadj' p''
        have hq : q.IsPath := hp.of_cons
        have hx_not_q : x ∉ q.support := by
          have hnd := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hyz : y ≠ z := fun h ↦ by
          subst h
          have hnd := hq.support_nodup
          cases p'' with
          | nil => exact hadj'.ne rfl
          | cons _ p''' =>
            have hmem : y ∈ p'''.support := Walk.end_mem_support _
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (List.mem_cons_of_mem _ hmem)
        have ihq := ih hq hyz
        let E1 := (Walk.cons hadj Walk.nil).toSubgraph.spanningCoe
        let E2 := q.toSubgraph.spanningCoe
        have hsup : (Walk.cons hadj q).toSubgraph.spanningCoe = E1 ⊔ E2 := by
          ext s t
          rw [Subgraph.spanningCoe_adj, sup_adj, Subgraph.spanningCoe_adj,
            Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges,
            Walk.adj_toSubgraph_iff_mem_edges, Walk.adj_toSubgraph_iff_mem_edges]
          simp
        have hdisj_w : Disjoint (E1.neighborFinset w) (E2.neighborFinset w) := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          rw [mem_neighborFinset] at ht1 ht2
          have ht1' : s(w, t) = s(x, y) := by
            rw [Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges] at ht1
            simpa using ht1
          have hmem2 : s(w, t) ∈ q.edges := by
            rw [Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges] at ht2
            exact ht2
          rw [Sym2.eq_iff] at ht1'
          rcases ht1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hx_not_q (Walk.fst_mem_support_of_mem_edges q hmem2)
          · exact hx_not_q (Walk.snd_mem_support_of_mem_edges q hmem2)
        have hdeg_sum : ((Walk.cons hadj q).toSubgraph.spanningCoe).degree w =
            E1.degree w + E2.degree w := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
            ← card_neighborFinset_eq_degree]
          have hunion : ((Walk.cons hadj q).toSubgraph.spanningCoe).neighborFinset w =
              E1.neighborFinset w ∪ E2.neighborFinset w := by
            ext t
            rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset, mem_neighborFinset,
              hsup, sup_adj]
          rw [hunion, Finset.card_union_of_disjoint hdisj_w]
        rw [hdeg_sum, single_edge_walk_degree hadj w, Nat.odd_add,
          ← Nat.not_odd_iff_even]
        have hx_ne_z : x ≠ z := hxz
        have hx_ne_y : x ≠ y := hadj.ne
        dsimp only [E2, q]
        rw [ihq]
        by_cases hwx : w = x
        · subst hwx; simp [hx_ne_y, hx_ne_z]
        · by_cases hwy : w = y
          · subst hwy; simp [hx_ne_y.symm, hyz]
          · simp [hwx, hwy]
  exact aux P.walk P.isPath P.ne_endpoints

/-- Symmetric difference of two simple graphs on `V`. -/
def symmDiffGraph {V : Type*} (G₁ G₂ : SimpleGraph V) : SimpleGraph V :=
  (G₁ \ G₂) ⊔ (G₂ \ G₁)

lemma symmDiffGraph_le {V : Type*} {G₁ G₂ F : SimpleGraph V}
    (h₁ : G₁ ≤ F) (h₂ : G₂ ≤ F) : symmDiffGraph G₁ G₂ ≤ F :=
  sup_le (sdiff_le.trans h₁) (sdiff_le.trans h₂)

open scoped Classical in
lemma odd_degree_symmDiffGraph {V : Type*} [Fintype V] (G₁ G₂ : SimpleGraph V) (w : V) :
    Odd ((symmDiffGraph G₁ G₂).degree w) ↔ (Odd (G₁.degree w) ↔ ¬ Odd (G₂.degree w)) := by
  let N1 := G₁.neighborFinset w
  let N2 := G₂.neighborFinset w
  have hN : (symmDiffGraph G₁ G₂).neighborFinset w = (N1 \ N2) ∪ (N2 \ N1) := by
    ext t
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff,
      mem_neighborFinset, mem_neighborFinset, mem_neighborFinset,
      symmDiffGraph, sup_adj, sdiff_adj, sdiff_adj]
  have hdisj : Disjoint (N1 \ N2) (N2 \ N1) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_sdiff] at ht1 ht2
    exact ht1.2 ht2.1
  have h1 : (N1 \ N2).card + (N1 ∩ N2).card = N1.card := Finset.card_sdiff_add_card_inter N1 N2
  have h2 : (N2 \ N1).card + (N1 ∩ N2).card = N2.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter N2 N1
  have hsum : (symmDiffGraph G₁ G₂).degree w + 2 * (N1 ∩ N2).card = G₁.degree w + G₂.degree w := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← card_neighborFinset_eq_degree, hN, Finset.card_union_of_disjoint hdisj]
    change (N1 \ N2).card + (N2 \ N1).card + 2 * (N1 ∩ N2).card = N1.card + N2.card
    omega
  have hodd_lhs : Odd ((symmDiffGraph G₁ G₂).degree w + 2 * (N1 ∩ N2).card) ↔
      Odd ((symmDiffGraph G₁ G₂).degree w) := by
    rw [Nat.odd_add]
    simp
  rw [← hodd_lhs, hsum, Nat.odd_add, ← Nat.not_odd_iff_even]

open scoped Classical in
/-- Existence of a `T`-join subgraph `J ≤ F` whenever `T` has even intersection with every
connected component of `F`. -/
lemma exists_tjoin_subgraph {V : Type*} [Fintype V] (F : SimpleGraph V) :
    ∀ (n : ℕ) (T : Finset V), T.card ≤ n →
      (∀ u : V, Even (T.filter (F.Reachable u)).card) →
      ∃ J : SimpleGraph V, J ≤ F ∧ ∀ v : V, Odd (J.degree v) ↔ v ∈ T := by
  intro n
  induction n with
  | zero =>
    intro T hT _
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hT0
    refine ⟨⊥, bot_le, fun v ↦ ?_⟩
    simp
  | succ m ih =>
    intro T hT heven
    by_cases hT_le : T.card ≤ m
    · exact ih T hT_le heven
    · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, huT⟩ := hne
      let Tu := T.filter (F.Reachable u)
      have hu_Tu : u ∈ Tu := Finset.mem_filter.mpr ⟨huT, Reachable.refl u⟩
      have hev_u : Even Tu.card := heven u
      have hgt1 : 1 < Tu.card := by
        have hpos : 0 < Tu.card := Finset.card_pos.mpr ⟨u, hu_Tu⟩
        obtain ⟨r, hr⟩ := hev_u
        omega
      obtain ⟨v, hv_Tu, hvu⟩ := Finset.exists_mem_ne hgt1 u
      have hvT : v ∈ T := (Finset.mem_filter.mp hv_Tu).1
      have hreach_uv : F.Reachable u v := (Finset.mem_filter.mp hv_Tu).2
      obtain ⟨p, hp⟩ := hreach_uv.exists_isPath
      let P₀ : SimplePath F := ⟨u, v, hvu.symm, p, hp⟩
      let T' := (T.erase u).erase v
      have hcard_T' : T'.card ≤ m := by
        have h1 : (T.erase u).card = T.card - 1 := Finset.card_erase_of_mem huT
        have hv_er : v ∈ T.erase u := Finset.mem_erase.mpr ⟨hvu, hvT⟩
        have h2 : T'.card = (T.erase u).card - 1 := Finset.card_erase_of_mem hv_er
        omega
      have heven' : ∀ x : V, Even (T'.filter (F.Reachable x)).card := by
        intro x
        by_cases hxu : F.Reachable x u
        · have hxv : F.Reachable x v := hxu.trans hreach_uv
          have heq : T'.filter (F.Reachable x) =
              ((T.filter (F.Reachable x)).erase u).erase v := by
            ext z
            simp [T']
            tauto
          have hu_in : u ∈ T.filter (F.Reachable x) := Finset.mem_filter.mpr ⟨huT, hxu⟩
          have hv_in : v ∈ (T.filter (F.Reachable x)).erase u :=
            Finset.mem_erase.mpr ⟨hvu, Finset.mem_filter.mpr ⟨hvT, hxv⟩⟩
          have hc1 := Finset.card_erase_of_mem hu_in
          have hc2 := Finset.card_erase_of_mem hv_in
          have hevx := heven x
          rw [heq, hc2, hc1]
          have hge2 : 2 ≤ (T.filter (F.Reachable x)).card := by
            have := Finset.one_lt_card.mpr ⟨u, hu_in, v, Finset.mem_filter.mpr ⟨hvT, hxv⟩, hvu.symm⟩
            omega
          obtain ⟨r, hr⟩ := hevx
          exact ⟨r - 1, by omega⟩
        · have hxv : ¬ F.Reachable x v := fun h ↦ hxu (h.trans hreach_uv.symm)
          have heq : T'.filter (F.Reachable x) = T.filter (F.Reachable x) := by
            ext z
            simp only [T', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, _, hzT⟩, hzx⟩
              exact ⟨hzT, hzx⟩
            · rintro ⟨hzT, hzx⟩
              refine ⟨⟨?_, ?_, hzT⟩, hzx⟩
              · rintro rfl; exact hxv hzx
              · rintro rfl; exact hxu hzx
          rw [heq]
          exact heven x
      obtain ⟨J', hJ'le, hJ'odd⟩ := ih T' hcard_T' heven'
      refine ⟨symmDiffGraph J' P₀.graph, symmDiffGraph_le hJ'le P₀.graph_le, fun w ↦ ?_⟩
      rw [odd_degree_symmDiffGraph, hJ'odd, simplePath_degree_parity]
      change (w ∈ T' ↔ ¬ (w = u ∨ w = v)) ↔ w ∈ T
      simp only [T', Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu; simp [huT]
      · by_cases hwv : w = v
        · subst hwv; simp [hvT]
        · simp [hwu, hwv]

open scoped Classical in
private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V)
    [DecidableRel G.Adj] :
    (G.neighborSet w).ncard = G.degree w := by
  rw [← card_neighborSet_eq_degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']

open scoped Classical in
/-- Decompose any acyclic graph `J` into `T.card / 2` pairwise edge-disjoint `SimplePath J`s
whose endpoints form a bijection with `T = {v | Odd (J.neighborSet v).ncard}`. -/
lemma acyclic_odd_path_decomp {V : Type*} [Fintype V] :
    ∀ (n : ℕ) (J : SimpleGraph V), J.IsAcyclic →
      (Finset.univ.filter (fun v ↦ Odd (J.neighborSet v).ncard)).card ≤ n →
      ∃ (k : ℕ) (P : Fin k → SimplePath J),
        2 * k = (Finset.univ.filter (fun v ↦ Odd (J.neighborSet v).ncard)).card ∧
        Pairwise (fun i j ↦ Disjoint (P i).graph (P j).graph) ∧
        (⨆ i : Fin k, (P i).graph) = J ∧
        (∀ v : V, Odd (J.neighborSet v).ncard ↔ ∃ i : Fin k, v = (P i).u ∨ v = (P i).v) ∧
        (∀ i j : Fin k,
          ((P i).u = (P j).u → i = j) ∧
          ((P i).v = (P j).v → i = j) ∧
          (P i).u ≠ (P j).v) := by
  intro n
  induction n with
  | zero =>
    intro J hacyc hcard
    set T := Finset.univ.filter (fun v ↦ Odd (J.neighborSet v).ncard)
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have heven : ∀ v : V, Even (J.degree v) := by
      intro v
      rw [← ncard_neighborSet_eq_degree, ← Nat.not_odd_iff_even]
      intro hodd
      have : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hodd⟩
      simp [hT0] at this
    have hbot : J = ⊥ := isAcyclic_eq_bot_of_all_even_degree hacyc heven
    refine ⟨0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hT0]
    · intro i; exact Fin.elim0 i
    · simp [hbot]
    · intro v
      constructor
      · intro hodd
        have : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hodd⟩
        simp [hT0] at this
      · rintro ⟨i, _⟩; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ m ih =>
    intro J hacyc hcard
    set T := Finset.univ.filter (fun v ↦ Odd (J.neighborSet v).ncard)
    by_cases hle : T.card ≤ m
    · exact ih J hacyc hle
    · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, huT⟩ := hne
      have hu_odd : Odd (J.neighborSet u).ncard := (Finset.mem_filter.mp huT).2
      let S : Set V := {w | J.Reachable u w}
      let JC := J.induce S
      have hdeg_JC : ∀ x : S, JC.degree x = (J.neighborSet x.1).ncard := by
        intro x
        rw [ncard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree,
          ← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
        · intro y hy
          rw [mem_neighborFinset] at hy ⊢
          exact hy
        · intro y₁ _ y₂ _ hEq
          exact Subtype.ext hEq
        · intro z hz
          rw [mem_neighborFinset] at hz
          have hzS : z ∈ S := x.2.trans ⟨Walk.cons hz Walk.nil⟩
          exact ⟨⟨z, hzS⟩, (mem_neighborFinset JC x ⟨z, hzS⟩).mpr hz, rfl⟩
      let uS : S := ⟨u, Reachable.refl u⟩
      have huS_odd : Odd (JC.degree uS) := by
        rw [hdeg_JC]
        exact hu_odd
      obtain ⟨vS, hvS_ne, hvS_odd⟩ := JC.exists_ne_odd_degree_of_exists_odd_degree uS huS_odd
      let v := vS.1
      have hvu : v ≠ u := fun h ↦ hvS_ne (Subtype.ext h)
      have hv_odd : Odd (J.neighborSet v).ncard := by
        rw [← hdeg_JC vS]
        exact hvS_odd
      have hvT : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_odd⟩
      have hreach_uv : J.Reachable u v := vS.2
      obtain ⟨p, hp⟩ := hreach_uv.exists_isPath
      let P₀ : SimplePath J := ⟨u, v, hvu.symm, p, hp⟩
      let J' := J \ P₀.graph
      have hJ'_le : J' ≤ J := sdiff_le
      have hJ'_acyc : J'.IsAcyclic := fun w c hc ↦
        hacyc (c.map (Hom.ofLE hJ'_le)) (hc.map Function.injective_id)
      have hJ'_symm : J' = symmDiffGraph J P₀.graph := by
        ext a b
        simp only [J', symmDiffGraph, sup_adj, sdiff_adj]
        constructor
        · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
          · exact ⟨h1, h2⟩
          · exact False.elim (h1 (P₀.graph_le h2))
      have hT'_eq : Finset.univ.filter (fun w ↦ Odd (J'.neighborSet w).ncard) =
          (T.erase u).erase v := by
        ext w
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        rw [hJ'_symm, ncard_neighborSet_eq_degree, ncard_neighborSet_eq_degree J,
          odd_degree_symmDiffGraph, simplePath_degree_parity]
        change (Odd (J.degree w) ↔ ¬ (w = u ∨ w = v)) ↔ w ≠ v ∧ w ≠ u ∧ Odd (J.degree w)
        have hu_odd' : Odd (J.degree u) := by rwa [← ncard_neighborSet_eq_degree]
        have hv_odd' : Odd (J.degree v) := by rwa [← ncard_neighborSet_eq_degree]
        by_cases hwu : w = u
        · subst hwu; simp [hu_odd']
        · by_cases hwv : w = v
          · subst hwv; simp [hv_odd']
          · simp [hwu, hwv]
      have hT'_card : (Finset.univ.filter (fun w ↦ Odd (J'.neighborSet w).ncard)).card ≤ m := by
        rw [hT'_eq]
        have h1 : (T.erase u).card = T.card - 1 := Finset.card_erase_of_mem huT
        have hv_er : v ∈ T.erase u := Finset.mem_erase.mpr ⟨hvu, hvT⟩
        have h2 : ((T.erase u).erase v).card = (T.erase u).card - 1 := Finset.card_erase_of_mem hv_er
        omega
      obtain ⟨k', P', hk'card, hP'disj, hP'sup, hP'odd, hP'ends⟩ := ih J' hJ'_acyc hT'_card
      let P : Fin (k' + 1) → SimplePath J :=
        Fin.cons P₀ (fun i ↦ (P' i).mono hJ'_le)
      refine ⟨k' + 1, P, ?_, ?_, ?_, ?_, ?_⟩
      · have hk'card' : 2 * k' = ((T.erase u).erase v).card := hk'card.trans (congrArg Finset.card hT'_eq)
        have h1 : (T.erase u).card = T.card - 1 := Finset.card_erase_of_mem huT
        have hv_er : v ∈ T.erase u := Finset.mem_erase.mpr ⟨hvu, hvT⟩
        have h2 : ((T.erase u).erase v).card = (T.erase u).card - 1 := Finset.card_erase_of_mem hv_er
        have hge2 : 2 ≤ T.card := Finset.one_lt_card.mpr ⟨u, huT, v, hvT, hvu.symm⟩
        omega
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun hij ↦ False.elim (hij rfl)) (fun j' _ ↦ ?_) j
          simp only [P, Fin.cons_zero, Fin.cons_succ, SimplePath.mono_graph]
          have hsub : (P' j').graph ≤ J \ P₀.graph := (P' j').graph_le
          rw [disjoint_iff]
          ext a b
          simp only [inf_adj, bot_adj, iff_false]
          rintro ⟨h0, hj'⟩
          exact (hsub hj').2 h0
        · refine Fin.cases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j
          · simp only [P, Fin.cons_zero, Fin.cons_succ, SimplePath.mono_graph]
            have hsub : (P' i').graph ≤ J \ P₀.graph := (P' i').graph_le
            rw [disjoint_iff]
            ext a b
            simp only [inf_adj, bot_adj, iff_false]
            rintro ⟨hi', h0⟩
            exact (hsub hi').2 h0
          · simp only [P, Fin.cons_succ, SimplePath.mono_graph]
            exact hP'disj (fun h ↦ hij' (congrArg Fin.succ h))
      · ext a b
        simp only [iSup_adj, P]
        constructor
        · rintro ⟨i, hi⟩
          refine Fin.cases (fun h0 ↦ P₀.graph_le h0)
            (fun i' hi' ↦ hJ'_le ((P' i').graph_le (by simpa using hi'))) i hi
        · intro hab
          by_cases h0 : P₀.graph.Adj a b
          · exact ⟨0, h0⟩
          · have hJ'ab : J'.Adj a b := ⟨hab, h0⟩
            rw [← hP'sup, iSup_adj] at hJ'ab
            obtain ⟨i', hi'⟩ := hJ'ab
            exact ⟨i'.succ, by simpa [P] using hi'⟩
      · intro w
        have hw_T' : Odd (J'.neighborSet w).ncard ↔ w ≠ v ∧ w ≠ u ∧ Odd (J.neighborSet w).ncard := by
          have := Finset.ext_iff.mp hT'_eq w
          simpa [T] using this
        constructor
        · intro hw
          by_cases hwu : w = u
          · exact ⟨0, Or.inl hwu⟩
          · by_cases hwv : w = v
            · exact ⟨0, Or.inr hwv⟩
            · have hw' : Odd (J'.neighborSet w).ncard := hw_T'.mpr ⟨hwv, hwu, hw⟩
              obtain ⟨i', hi'⟩ := (hP'odd w).mp hw'
              exact ⟨i'.succ, by simpa [P] using hi'⟩
        · rintro ⟨i, hi⟩
          refine Fin.cases (fun h0 ↦ ?_) (fun i' hi' ↦ ?_) i hi
          · rcases h0 with rfl | rfl
            · exact hu_odd
            · exact hv_odd
          · simp only [P, Fin.cons_succ, SimplePath.mono_u, SimplePath.mono_v] at hi'
            have hw' : Odd (J'.neighborSet w).ncard := (hP'odd w).mpr ⟨i', hi'⟩
            exact (hw_T'.mp hw').2.2
      · have hnot_end_uv : ∀ i' : Fin k',
            (P' i').u ≠ u ∧ (P' i').u ≠ v ∧ (P' i').v ≠ u ∧ (P' i').v ≠ v := by
          intro i'
          have hu' : Odd (J'.neighborSet (P' i').u).ncard := (hP'odd _).mpr ⟨i', Or.inl rfl⟩
          have hv' : Odd (J'.neighborSet (P' i').v).ncard := (hP'odd _).mpr ⟨i', Or.inr rfl⟩
          have hw_u : (P' i').u ∈ (T.erase u).erase v := by
            rw [← hT'_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩
          have hw_v : (P' i').v ∈ (T.erase u).erase v := by
            rw [← hT'_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩
          simp only [Finset.mem_erase] at hw_u hw_v
          exact ⟨hw_u.2.1, hw_u.1, hw_v.2.1, hw_v.1⟩
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp [P, P₀, hvu.symm]
          · simp only [P, Fin.cons_zero, Fin.cons_succ, SimplePath.mono_u, SimplePath.mono_v]
            have h := hnot_end_uv j'
            exact ⟨fun hEq ↦ False.elim (h.1 hEq.symm),
              fun hEq ↦ False.elim (h.2.2.2 hEq.symm),
              fun hEq ↦ h.2.2.1 hEq.symm⟩
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp only [P, Fin.cons_zero, Fin.cons_succ, SimplePath.mono_u, SimplePath.mono_v]
            have h := hnot_end_uv i'
            exact ⟨fun hEq ↦ False.elim (h.1 hEq),
              fun hEq ↦ False.elim (h.2.2.2 hEq),
              h.2.1⟩
          · simp only [P, Fin.cons_succ, SimplePath.mono_u, SimplePath.mono_v]
            have h := hP'ends i' j'
            exact ⟨fun hEq ↦ congrArg Fin.succ (h.1 hEq),
              fun hEq ↦ congrArg Fin.succ (h.2.1 hEq),
              h.2.2⟩

open scoped Classical in
/-- **Acyclic `T`-Join Path Theorem**: Given an acyclic graph `F` and `T : Finset V` with even
intersection on every connected component of `F`, there exist `k = T.card / 2` pairwise
edge-disjoint `SimplePath F`s whose `2 * k` endpoints form a bijection with `T`. -/
theorem acyclic_tjoin_paths {V : Type*} [Fintype V] {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    (T : Finset V) (heven : ∀ u : V, Even (T.filter (F.Reachable u)).card) :
    ∃ (k : ℕ) (P : Fin k → SimplePath F),
      2 * k = T.card ∧
      Pairwise (fun i j ↦ Disjoint (P i).graph (P j).graph) ∧
      (∀ v : V, v ∈ T ↔ ∃ i : Fin k, v = (P i).u ∨ v = (P i).v) ∧
      (∀ i j : Fin k,
        ((P i).u = (P j).u → i = j) ∧
        ((P i).v = (P j).v → i = j) ∧
        (P i).u ≠ (P j).v) := by
  obtain ⟨J, hJle, hJodd⟩ := exists_tjoin_subgraph F T.card T le_rfl heven
  have hJacyc : J.IsAcyclic := fun w c hc ↦
    hacyc (c.map (Hom.ofLE hJle)) (hc.map Function.injective_id)
  have hT_eq : Finset.univ.filter (fun v ↦ Odd (J.neighborSet v).ncard) = T := by
    ext v
    simp [ncard_neighborSet_eq_degree, hJodd]
  obtain ⟨k, PJ, hk, hdisj, _, hodd, hends⟩ :=
    acyclic_odd_path_decomp T.card J hJacyc (by rw [hT_eq])
  refine ⟨k, fun i ↦ (PJ i).mono hJle, by rwa [hT_eq] at hk, ?_, ?_, ?_⟩
  · intro i j hij
    simpa using hdisj hij
  · intro v
    rw [← hJodd v, ← ncard_neighborSet_eq_degree]
    simpa using hodd v
  · intro i j
    simpa using hends i j

/- Section 3: Simultaneous Ray-Flip Lovász Path Decomposition & Sparse-Endpoint Splitting -/

/-- Consecutive unordered pair predicate on a vertex list `l`. -/
def memConsecSym {W : Type*} : List W → Sym2 W → Prop
  | [], _ => False
  | [_], _ => False
  | x :: y :: rest, e => e = s(x, y) ∨ memConsecSym (y :: rest) e

lemma walk_mem_edges_iff_memConsecSym {W : Type*} {G : SimpleGraph W} :
    ∀ {u v : W} (w : G.Walk u v) (e : Sym2 W),
      e ∈ w.edges ↔ memConsecSym w.support e
  | _, _, Walk.nil, _ => by simp [memConsecSym]
  | _, _, @Walk.cons _ _ x y z h w', e => by
    cases w' with
    | nil => simp [memConsecSym]
    | cons h' w'' =>
      have ih := walk_mem_edges_iff_memConsecSym (Walk.cons h' w'') e
      rw [Walk.edges_cons, List.mem_cons]
      have hsup : memConsecSym (Walk.cons h (Walk.cons h' w'')).support e =
          (e = s(x, y) ∨ memConsecSym (Walk.cons h' w'').support e) := rfl
      rw [hsup]
      exact or_congr_right ih

lemma simplePath_graph_adj_iff_memConsecSym {W : Type*} {G : SimpleGraph W}
    (P : SimplePath G) (x y : W) :
    P.graph.Adj x y ↔ memConsecSym P.walk.support s(x, y) := by
  rw [SimplePath.graph_adj_iff_mem_edges, walk_mem_edges_iff_memConsecSym]

lemma memConsecSym_cons {W : Type*} (x : W) (l : List W) (hl : l ≠ []) (e : Sym2 W) :
    memConsecSym (x :: l) e ↔ e = s(x, l.head hl) ∨ memConsecSym l e := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons y rest => rfl

lemma memConsecSym_snoc {W : Type*} :
    ∀ (l : List W) (hl : l ≠ []) (x : W) (e : Sym2 W),
      memConsecSym (l ++ [x]) e ↔ memConsecSym l e ∨ e = s(l.getLast hl, x)
  | [], hl, _, _ => False.elim (hl rfl)
  | [y], _, x, e => by simp [memConsecSym]
  | y :: z :: rest, _, x, e => by
    have hne : z :: rest ≠ [] := List.cons_ne_nil z rest
    simp only [List.cons_append, memConsecSym, List.getLast_cons hne]
    rw [← List.cons_append, memConsecSym_snoc (z :: rest) hne x e, or_assoc]

lemma memConsecSym_append_cons {W : Type*} :
    ∀ (l₁ : List W) (x : W) (l₂ : List W) (e : Sym2 W),
      memConsecSym (l₁ ++ x :: l₂) e ↔ memConsecSym (l₁ ++ [x]) e ∨ memConsecSym (x :: l₂) e
  | [], x, l₂, e => by simp [memConsecSym]
  | [y], x, l₂, e => by simp [memConsecSym]
  | y :: z :: rest, x, l₂, e => by
    simp only [List.cons_append, memConsecSym]
    rw [← List.cons_append, ← List.cons_append, memConsecSym_append_cons (z :: rest) x l₂ e, or_assoc]

lemma memConsecSym_reverse {W : Type*} :
    ∀ (l : List W) (e : Sym2 W), memConsecSym l.reverse e ↔ memConsecSym l e
  | [], _ => by simp [memConsecSym]
  | [_], _ => by simp [memConsecSym]
  | x :: y :: rest, e => by
    have hrev_ne : (y :: rest).reverse ≠ [] := by simp
    have hlast : (y :: rest).reverse.getLast hrev_ne = y := by simp
    rw [List.reverse_cons, memConsecSym_snoc (y :: rest).reverse hrev_ne x e, hlast,
      memConsecSym_reverse (y :: rest) e, Sym2.eq_swap (a := y) (b := x)]
    exact or_comm

lemma mem_of_memConsecSym {W : Type*} :
    ∀ {l : List W} {x y : W}, memConsecSym l s(x, y) → x ∈ l ∧ y ∈ l
  | [], _, _, h => False.elim h
  | [_], _, _, h => False.elim h
  | a :: b :: rest, x, y, h => by
    rcases h with heq | hrest
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨hx, hy⟩ := mem_of_memConsecSym hrest
      exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

lemma isChain_adj_reverse {W : Type*} {G : SimpleGraph W} {l : List W}
    (h : l.IsChain (fun x y ↦ G.Adj x y)) :
    l.reverse.IsChain (fun x y ↦ G.Adj x y) := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ hadj ↦ hadj.symm)

lemma isChain_adj_mono {W : Type*} {G₁ G₂ : SimpleGraph W} (hle : G₁ ≤ G₂) {l : List W}
    (h : l.IsChain (fun x y ↦ G₁.Adj x y)) :
    l.IsChain (fun x y ↦ G₂.Adj x y) :=
  h.imp (fun _ _ hadj ↦ hle hadj)

open scoped Classical in
/-- Abstract finite orbit termination lemma: an injective partial map `f : α → Option α` on a
finite type `α` that never hits `x₀` terminates from `x₀` at a `none` state in `t` steps, visiting
pairwise distinct elements `z 0 = x₀, z 1, ..., z t`. -/
private lemma orbit_terminates_of_inj_not_start {α : Type*} [Fintype α]
    (x₀ : α) (f : α → Option α)
    (hinj : ∀ x y z : α, f x = some z → f y = some z → x = y)
    (hnot0 : ∀ x : α, f x ≠ some x₀) :
    ∃ (t : ℕ) (z : Fin (t + 1) → α),
      z 0 = x₀ ∧
      Function.Injective z ∧
      (∀ s : Fin t, f (z s.castSucc) = some (z s.succ)) ∧
      f (z (Fin.last t)) = none := by
  let iter : ℕ → Option α := fun n ↦ Nat.rec (some x₀) (fun _ prev ↦ prev.bind f) n
  have iter_zero : iter 0 = some x₀ := rfl
  have iter_succ : ∀ n : ℕ, iter (n + 1) = (iter n).bind f := fun _ ↦ rfl
  have hiter_inj : ∀ s : ℕ, ∀ i j : ℕ, i + j ≤ s → ∀ u : α,
      iter i = some u → iter j = some u → i = j := by
    intro s
    induction s with
    | zero =>
      intro i j hij _ _ _
      omega
    | succ s ih =>
      intro i j hij u hi hj
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          rw [iter_zero] at hi
          have hu : x₀ = u := Option.some.inj hi
          subst hu
          rw [iter_succ] at hj
          cases hprev : iter j' with
          | none => simp [hprev] at hj
          | some w =>
            simp only [hprev, Option.bind_some] at hj
            exact False.elim (hnot0 w hj)
      | succ i' =>
        cases j with
        | zero =>
          rw [iter_zero] at hj
          have hu : x₀ = u := Option.some.inj hj
          subst hu
          rw [iter_succ] at hi
          cases hprev : iter i' with
          | none => simp [hprev] at hi
          | some w =>
            simp only [hprev, Option.bind_some] at hi
            exact False.elim (hnot0 w hi)
        | succ j' =>
          rw [iter_succ] at hi
          rw [iter_succ] at hj
          cases hpi : iter i' with
          | none => simp [hpi] at hi
          | some wi =>
            cases hpj : iter j' with
            | none => simp [hpj] at hj
            | some wj =>
              simp only [hpi, hpj, Option.bind_some] at hi hj
              have hw : wi = wj := hinj wi wj u hi hj
              subst hw
              exact congrArg Nat.succ (ih i' j' (by omega) wi hpi hpj)
  have hnone_card : iter (Fintype.card α + 1) = none := by
    by_contra hsome
    obtain ⟨u_top, htop⟩ := Option.ne_none_iff_exists'.mp hsome
    have hall_some : ∀ m ≤ Fintype.card α + 1, (iter m).isSome := by
      intro m hm
      by_contra hns
      have hmn : iter m = none := Option.not_isSome_iff_eq_none.mp hns
      have hprop : ∀ d : ℕ, iter (m + d) = none := by
        intro d
        induction d with
        | zero => simpa using hmn
        | succ d ihd =>
          rw [← Nat.add_assoc, iter_succ, ihd]
          rfl
      have htop_none := hprop (Fintype.card α + 1 - m)
      rw [Nat.add_sub_of_le hm, htop] at htop_none
      simp at htop_none
    let g : Fin (Fintype.card α + 1) → α := fun i ↦
      (iter i.1).get (hall_some i.1 (by omega))
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hi : iter i.1 = some (g i) := (Option.some_get _).symm
      have hj : iter j.1 = some (g i) := by
        rw [hij]
        exact (Option.some_get _).symm
      exact Fin.ext (hiter_inj (i.1 + j.1) i.1 j.1 le_rfl (g i) hi hj)
    have hle := Fintype.card_le_of_injective g hg_inj
    simp at hle
  have hex_none : ∃ n : ℕ, iter (n + 1) = none := ⟨Fintype.card α, hnone_card⟩
  let t := Nat.find hex_none
  have ht_spec : iter (t + 1) = none := Nat.find_spec hex_none
  have hsome_le : ∀ s ≤ t, ∃ w : α, iter s = some w := by
    intro s hs
    cases s with
    | zero => exact ⟨x₀, iter_zero⟩
    | succ s' =>
      have hlt : s' < t := by omega
      have hne : iter (s' + 1) ≠ none := Nat.find_min hex_none hlt
      exact Option.ne_none_iff_exists'.mp hne
  let z : Fin (t + 1) → α := fun s ↦ Classical.choose (hsome_le s.1 (by omega))
  have hz_spec : ∀ s : Fin (t + 1), iter s.1 = some (z s) :=
    fun s ↦ Classical.choose_spec (hsome_le s.1 (by omega))
  refine ⟨t, z, ?_, ?_, ?_, ?_⟩
  · have h0 := hz_spec 0
    change iter 0 = some (z 0) at h0
    rw [iter_zero] at h0
    exact Option.some.inj h0.symm
  · intro s₁ s₂ hEq
    have h1 := hz_spec s₁
    have h2 := hz_spec s₂
    rw [← hEq] at h2
    exact Fin.ext (hiter_inj (s₁.1 + s₂.1) s₁.1 s₂.1 le_rfl (z s₁) h1 h2)
  · intro s
    have h1 := hz_spec s.castSucc
    rw [Fin.val_castSucc] at h1
    have h2 := hz_spec s.succ
    change iter (s.1 + 1) = some (z s.succ) at h2
    rw [iter_succ, h1, Option.bind_some] at h2
    exact h2
  · have hlast := hz_spec (Fin.last t)
    change iter t = some (z (Fin.last t)) at hlast
    rw [iter_succ, hlast, Option.bind_some] at ht_spec
    exact ht_spec

open scoped Classical in
/-- **Simultaneous Ray-Flip Edge Absorption (`simultaneous_switch_absorb`)**:
Given `k` pairwise edge-disjoint `SimplePath`s partitioning `H₁ = H \ {s(a, b)}` whose `2k`
endpoints form a bijection with `Finset.univ \ {a}`, constructs `k` pairwise edge-disjoint
`SimplePath`s partitioning `H` whose `2k` endpoints form a bijection with `Finset.univ \ {b}`. -/
private lemma simultaneous_switch_absorb {W : Type*} [Fintype W]
    {H : SimpleGraph W} {a b : W} (hadj_ab : H.Adj a b) {k : ℕ}
    (P : Fin k → SimplePath (H \ SimpleGraph.fromEdgeSet {s(a, b)}))
    (hdisj : Pairwise (fun i j ↦ Disjoint (P i).graph (P j).graph))
    (hsup : (⨆ i, (P i).graph) = H \ SimpleGraph.fromEdgeSet {s(a, b)})
    (hend_not_a : ∀ c : Fin k × Bool, (if c.2 then (P c.1).v else (P c.1).u) ≠ a)
    (hend_inj : Function.Injective (fun c : Fin k × Bool ↦ if c.2 then (P c.1).v else (P c.1).u))
    (hend_surj : ∀ w : W, w ≠ a →
      ∃ c : Fin k × Bool, (if c.2 then (P c.1).v else (P c.1).u) = w) :
    ∃ P' : Fin k → SimplePath H,
      Pairwise (fun i j ↦ Disjoint (P' i).graph (P' j).graph) ∧
      (⨆ i, (P' i).graph) = H ∧
      (∀ c : Fin k × Bool, (if c.2 then (P' c.1).v else (P' c.1).u) ≠ b) ∧
      Function.Injective (fun c : Fin k × Bool ↦ if c.2 then (P' c.1).v else (P' c.1).u) ∧
      (∀ w : W, w ≠ b →
        ∃ c : Fin k × Bool, (if c.2 then (P' c.1).v else (P' c.1).u) = w) := by
  let H₁ := H \ SimpleGraph.fromEdgeSet {s(a, b)}
  have hH₁_le : H₁ ≤ H := sdiff_le
  have hab_ne : a ≠ b := hadj_ab.ne
  have hnot_H₁_ab : ¬ H₁.Adj a b := by
    simp [H₁, SimpleGraph.fromEdgeSet_adj, hab_ne]
  let endOf : Fin k × Bool → W := fun c ↦ if c.2 then (P c.1).v else (P c.1).u
  -- Split every path `P i` containing `a` as `L_i ++ a :: R_i`.
  let splitLR (i : Fin k) (ha : a ∈ (P i).walk.support) : List W × List W :=
    let h := List.append_of_mem ha
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hsplit_eq : ∀ (i : Fin k) (ha : a ∈ (P i).walk.support),
      (P i).walk.support = (splitLR i ha).1 ++ a :: (splitLR i ha).2 :=
    fun i ha ↦ Classical.choose_spec (Classical.choose_spec (List.append_of_mem ha))
  have hsplit_props : ∀ (i : Fin k) (ha : a ∈ (P i).walk.support),
      let L := (splitLR i ha).1
      let R := (splitLR i ha).2
      ∃ (hL : L ≠ []) (hR : R ≠ []),
        L.head hL = (P i).u ∧ R.getLast hR = (P i).v ∧
        L.Nodup ∧ R.Nodup ∧ a ∉ L ∧ a ∉ R ∧ L.Disjoint R ∧
        L.IsChain (fun x y ↦ H₁.Adj x y) ∧ R.IsChain (fun x y ↦ H₁.Adj x y) ∧
        H₁.Adj (L.getLast hL) a ∧ H₁.Adj a (R.head hR) := by
    intro i ha
    set L := (splitLR i ha).1
    set R := (splitLR i ha).2
    have heq : (P i).walk.support = L ++ a :: R := hsplit_eq i ha
    have hnd := (P i).isPath.support_nodup
    rw [heq, List.nodup_append, List.nodup_cons] at hnd
    rcases hnd with ⟨hL_nd, ⟨ha_not_R, hR_nd⟩, hdisj_aR⟩
    have ha_not_L : a ∉ L := fun haL ↦ hdisj_aR a haL a List.mem_cons_self rfl
    have hLR_disj : L.Disjoint R := fun x hxL hxR ↦
      hdisj_aR x hxL x (List.mem_cons_of_mem a hxR) rfl
    have hu_ne_a : (P i).u ≠ a := hend_not_a (i, false)
    have hv_ne_a : (P i).v ≠ a := hend_not_a (i, true)
    have hhead_opt : (L ++ a :: R).head? = some (P i).u := by
      rw [← heq, List.head?_eq_some_head (Walk.support_ne_nil _), Walk.head_support]
    have hlast_opt : (L ++ a :: R).getLast? = some (P i).v := by
      rw [← heq, List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]
    have hL_ne : L ≠ [] := by
      intro hnil
      rw [hnil, List.nil_append, List.head?_cons] at hhead_opt
      exact hu_ne_a (Option.some.inj hhead_opt).symm
    have hR_ne : R ≠ [] := by
      intro hnil
      rw [hnil] at hlast_opt
      have : (L ++ [a]).getLast? = some a := by simp
      rw [this] at hlast_opt
      exact hv_ne_a (Option.some.inj hlast_opt).symm
    have hL_head : L.head hL_ne = (P i).u := by
      rw [List.head?_append_of_ne_nil _ hL_ne, List.head?_eq_some_head hL_ne] at hhead_opt
      exact Option.some.inj hhead_opt
    have hR_last : R.getLast hR_ne = (P i).v := by
      have hcons_ne : a :: R ≠ [] := List.cons_ne_nil a R
      rw [List.getLast?_append_of_ne_nil _ hcons_ne,
        List.getLast?_eq_some_getLast hcons_ne, List.getLast_cons hR_ne] at hlast_opt
      exact Option.some.inj hlast_opt
    have hch := (P i).support_isChain
    rw [heq, List.isChain_append, List.isChain_cons] at hch
    have hch_L : L.IsChain (fun x y ↦ H₁.Adj x y) := hch.1
    have hch_R : R.IsChain (fun x y ↦ H₁.Adj x y) := hch.2.1.2
    have hadj_aR : H₁.Adj a (R.head hR_ne) :=
      hch.2.1.1 (R.head hR_ne) (List.head?_eq_some_head hR_ne)
    have hadj_La : H₁.Adj (L.getLast hL_ne) a :=
      hch.2.2 (L.getLast hL_ne) (List.getLast?_eq_some_getLast hL_ne) a rfl
    exact ⟨hL_ne, hR_ne, hL_head, hR_last, hL_nd, hR_nd, ha_not_L, ha_not_R, hLR_disj,
      hch_L, hch_R, hadj_La, hadj_aR⟩
  -- Inner neighbor of `a` along half-ray `(i, side)`.
  let innerVert (i : Fin k) (ha : a ∈ (P i).walk.support) (side : Bool) : W :=
    let hp := hsplit_props i ha
    if side then (splitLR i ha).2.head hp.2.choose else (splitLR i ha).1.getLast hp.choose
  have hinner_congr : ∀ {i₁ i₂ : Fin k} (h_i : i₁ = i₂) (ha₁ : a ∈ (P i₁).walk.support)
      (ha₂ : a ∈ (P i₂).walk.support) {sd₁ sd₂ : Bool} (h_sd : sd₁ = sd₂),
      innerVert i₁ ha₁ sd₁ = innerVert i₂ ha₂ sd₂ := by
    intro i₁ i₂ h_i ha₁ ha₂ sd₁ sd₂ h_sd
    subst h_i; subst h_sd; rfl
  have hinner_adj_P : ∀ (i : Fin k) (ha : a ∈ (P i).walk.support) (side : Bool),
      (P i).graph.Adj (innerVert i ha side) a := by
    intro i ha side
    rw [simplePath_graph_adj_iff_memConsecSym, hsplit_eq i ha, memConsecSym_append_cons]
    let hp := hsplit_props i ha
    rcases side with _ | _
    · left
      rw [memConsecSym_snoc _ hp.choose]
      exact Or.inr rfl
    · right
      rw [memConsecSym_cons a _ hp.2.choose, Sym2.eq_swap]
      exact Or.inl rfl
  have hinner_ne : ∀ (i : Fin k) (ha : a ∈ (P i).walk.support) (side : Bool),
      innerVert i ha side ≠ a ∧ innerVert i ha side ≠ b := by
    intro i ha side
    have hadjP := hinner_adj_P i ha side
    have hadjH₁ : H₁.Adj (innerVert i ha side) a := (P i).graph_le hadjP
    refine ⟨hadjH₁.ne, fun hEq ↦ ?_⟩
    rw [hEq] at hadjH₁
    exact hnot_H₁_ab hadjH₁.symm
  have hinner_inj : ∀ i₁ ha₁ s₁ i₂ ha₂ s₂,
      innerVert i₁ ha₁ s₁ = innerVert i₂ ha₂ s₂ → i₁ = i₂ ∧ s₁ = s₂ := by
    intro i₁ ha₁ s₁ i₂ ha₂ s₂ hEq
    have h1 := hinner_adj_P i₁ ha₁ s₁
    have h2 := hinner_adj_P i₂ ha₂ s₂
    rw [← hEq] at h2
    have hi : i₁ = i₂ := by
      by_contra hne
      exact disjoint_iff_inf_le.mp (hdisj hne) ⟨h1, h2⟩
    subst hi
    refine ⟨rfl, ?_⟩
    by_contra hs_ne
    let hp := hsplit_props i₁ ha₁
    have hdisj_LR := hp.2.choose_spec.2.2.2.2.2.2.1
    have hL_mem : (splitLR i₁ ha₁).1.getLast hp.choose ∈ (splitLR i₁ ha₁).1 :=
      List.getLast_mem hp.choose
    have hR_mem : (splitLR i₁ ha₁).2.head hp.2.choose ∈ (splitLR i₁ ha₁).2 :=
      List.head_mem hp.2.choose
    cases s₁ <;> cases s₂
    · exact hs_ne rfl
    · dsimp [innerVert] at hEq
      exact hdisj_LR hL_mem (hEq ▸ hR_mem)
    · dsimp [innerVert] at hEq
      exact hdisj_LR hL_mem (hEq.symm ▸ hR_mem)
    · exact hs_ne rfl
  -- Inverse endpoint map on `α = {w : W // w ≠ a}`.
  let α := {w : W // w ≠ a}
  let invEnd : α → Fin k × Bool := fun w ↦ Classical.choose (hend_surj w.1 w.2)
  have hinv_spec : ∀ w : α, endOf (invEnd w) = w.1 :=
    fun w ↦ Classical.choose_spec (hend_surj w.1 w.2)
  have hinv_left : ∀ c : Fin k × Bool, invEnd ⟨endOf c, hend_not_a c⟩ = c :=
    fun c ↦ hend_inj (hinv_spec ⟨endOf c, hend_not_a c⟩)
  let stepFn : α → Option α := fun w ↦
    let c := invEnd w
    if ha : a ∈ (P c.1).walk.support then
      some ⟨innerVert c.1 ha c.2, (hinner_ne c.1 ha c.2).1⟩
    else
      none
  have hstep_inj : ∀ x y z : α, stepFn x = some z → stepFn y = some z → x = y := by
    intro x y z hx hy
    dsimp [stepFn] at hx hy
    split_ifs at hx with hax
    split_ifs at hy with hay
    have hzx : innerVert (invEnd x).1 hax (invEnd x).2 = z.1 :=
      congrArg Subtype.val (Option.some.inj hx)
    have hzy : innerVert (invEnd y).1 hay (invEnd y).2 = z.1 :=
      congrArg Subtype.val (Option.some.inj hy)
    obtain ⟨hi, hs⟩ := hinner_inj _ hax _ _ hay _ (hzx.trans hzy.symm)
    have hcinv : invEnd x = invEnd y := Prod.ext hi hs
    exact Subtype.ext ((hinv_spec x).symm.trans (by rw [hcinv, hinv_spec]))
  let x₀ : α := ⟨b, hab_ne.symm⟩
  have hstep_not0 : ∀ x : α, stepFn x ≠ some x₀ := by
    intro x hx
    dsimp [stepFn] at hx
    split_ifs at hx with hax
    have hzb : innerVert (invEnd x).1 hax (invEnd x).2 = b :=
      congrArg Subtype.val (Option.some.inj hx)
    exact (hinner_ne (invEnd x).1 hax (invEnd x).2).2 hzb
  obtain ⟨t, z, hz0, hz_inj, hz_step, hz_last⟩ :=
    orbit_terminates_of_inj_not_start x₀ stepFn hstep_inj hstep_not0
  have hz0_val : (z 0).1 = b := congrArg Subtype.val hz0
  let c : Fin (t + 1) → Fin k × Bool := fun s ↦ invEnd (z s)
  have hc_end : ∀ s : Fin (t + 1), endOf (c s) = (z s).1 := fun s ↦ hinv_spec (z s)
  have hc_inj : Function.Injective c := by
    intro s₁ s₂ hEq
    apply hz_inj
    exact Subtype.ext ((hc_end s₁).symm.trans (by rw [hEq, hc_end]))
  have hc_step : ∀ s : Fin t, ∃ ha : a ∈ (P (c s.castSucc).1).walk.support,
      innerVert (c s.castSucc).1 ha (c s.castSucc).2 = (z s.succ).1 := by
    intro s
    have hst := hz_step s
    dsimp [stepFn] at hst
    split_ifs at hst with ha
    exact ⟨ha, congrArg Subtype.val (Option.some.inj hst)⟩
  have hc_last_not_a : a ∉ (P (c (Fin.last t)).1).walk.support := by
    intro ha
    dsimp [stepFn] at hz_last
    change (if ha' : a ∈ (P (c (Fin.last t)).1).walk.support then _ else none) = none at hz_last
    simp [ha] at hz_last
  have hz_adj_a : ∀ s : Fin (t + 1), H.Adj (z s).1 a := by
    refine Fin.cases ?_ (fun s' ↦ ?_)
    · rw [hz0_val]
      exact hadj_ab.symm
    · obtain ⟨ha, hEq⟩ := hc_step s'
      rw [← hEq]
      exact hH₁_le ((P (c s'.castSucc).1).graph_le (hinner_adj_P _ ha _))
  -- Construct the modified path family `P' : Fin k → SimplePath H`.
  let c_last := c (Fin.last t)
  let P' : Fin k → SimplePath H := fun i ↦
    if ha : a ∈ (P i).walk.support then
      let hp := hsplit_props i ha
      let L := (splitLR i ha).1
      let R := (splitLR i ha).2
      let flipL : Prop := ∃ s : Fin t, c s.castSucc = (i, false)
      let flipR : Prop := ∃ s : Fin t, c s.castSucc = (i, true)
      let L' := if flipL then L.reverse else L
      let R' := if flipR then R.reverse else R
      SimplePath.ofList (L' ++ a :: R')
        (by
          have hL_pos : 1 ≤ L.length := List.length_pos_iff_ne_nil.mpr hp.choose
          have hL'_pos : 1 ≤ L'.length := by
            dsimp [L']
            split_ifs
            · simpa using hL_pos
            · exact hL_pos
          simp only [List.length_append, List.length_cons]
          omega)
        (by
          rcases hp with ⟨hL_ne, hR_ne, _, _, hL_nd, hR_nd, ha_not_L, ha_not_R, hLR_disj, _⟩
          have hL'_nd : L'.Nodup := by
            dsimp [L']
            split_ifs
            · exact List.nodup_reverse.mpr hL_nd
            · exact hL_nd
          have hR'_nd : R'.Nodup := by
            dsimp [R']
            split_ifs
            · exact List.nodup_reverse.mpr hR_nd
            · exact hR_nd
          have hmem_L' : ∀ x, x ∈ L' ↔ x ∈ L := by
            intro x; dsimp [L']; split_ifs <;> simp
          have hmem_R' : ∀ x, x ∈ R' ↔ x ∈ R := by
            intro x; dsimp [R']; split_ifs <;> simp
          rw [List.nodup_append, List.nodup_cons]
          refine ⟨hL'_nd, ⟨fun haR' ↦ ha_not_R ((hmem_R' a).mp haR'), hR'_nd⟩, ?_⟩
          intro x hxL' y hy_aR' hxy
          subst hxy
          have hxL : x ∈ L := (hmem_L' x).mp hxL'
          rcases List.mem_cons.mp hy_aR' with rfl | hxR'
          · exact ha_not_L hxL
          · exact hLR_disj hxL ((hmem_R' x).mp hxR'))
        (by
          rcases hp with ⟨hL_ne, hR_ne, hL_head, hR_last, _, _, _, _, _,
            hch_L, hch_R, hadj_La, hadj_aR⟩
          have hL'_ne : L' ≠ [] := by
            dsimp [L']
            split_ifs
            · exact List.reverse_ne_nil_iff.mpr hL_ne
            · exact hL_ne
          have hR'_ne : R' ≠ [] := by
            dsimp [R']
            split_ifs
            · exact List.reverse_ne_nil_iff.mpr hR_ne
            · exact hR_ne
          have hch_L' : L'.IsChain (fun x y ↦ H.Adj x y) := by
            dsimp [L']
            split_ifs
            · exact isChain_adj_reverse (isChain_adj_mono hH₁_le hch_L)
            · exact isChain_adj_mono hH₁_le hch_L
          have hch_R' : R'.IsChain (fun x y ↦ H.Adj x y) := by
            dsimp [R']
            split_ifs
            · exact isChain_adj_reverse (isChain_adj_mono hH₁_le hch_R)
            · exact isChain_adj_mono hH₁_le hch_R
          have hadj_L'a : H.Adj (L'.getLast hL'_ne) a := by
            dsimp [L'] at hL'_ne ⊢
            split_ifs with hfL
            · obtain ⟨s, hs⟩ := hfL
              have hlast_rev : L.reverse.getLast (List.reverse_ne_nil_iff.mpr hL_ne) = (P i).u := by
                rw [List.getLast_reverse, hL_head]
              rw [hlast_rev]
              have hu_eq : (P i).u = (z s.castSucc).1 := by
                have := hc_end s.castSucc
                simpa [hs, endOf] using this
              rw [hu_eq]
              exact hz_adj_a s.castSucc
            · exact hH₁_le hadj_La
          have hadj_aR' : H.Adj a (R'.head hR'_ne) := by
            dsimp [R'] at hR'_ne ⊢
            split_ifs with hfR
            · obtain ⟨s, hs⟩ := hfR
              have hhead_rev : R.reverse.head (List.reverse_ne_nil_iff.mpr hR_ne) = (P i).v := by
                rw [List.head_reverse, hR_last]
              rw [hhead_rev]
              have hv_eq : (P i).v = (z s.castSucc).1 := by
                have := hc_end s.castSucc
                simpa [hs, endOf] using this
              rw [hv_eq]
              exact (hz_adj_a s.castSucc).symm
            · exact hH₁_le hadj_aR
          rw [List.isChain_append, List.isChain_cons]
          refine ⟨hch_L', ⟨?_, hch_R'⟩, ?_⟩
          · intro y hy
            rw [List.head?_eq_some_head hR'_ne] at hy
            cases hy
            exact hadj_aR'
          · intro x hx y hy
            rw [List.getLast?_eq_some_getLast hL'_ne] at hx
            cases hx
            cases hy
            exact hadj_L'a)
    else
      if hi_last : i = c_last.1 then
        if hside : c_last.2 = false then
          SimplePath.ofList (a :: (P i).walk.support)
            (by simp)
            (List.nodup_cons.mpr ⟨ha, (P i).isPath.support_nodup⟩)
            (by
              rw [List.isChain_cons]
              refine ⟨?_, isChain_adj_mono hH₁_le (P i).support_isChain⟩
              intro y hy
              rw [List.head?_eq_some_head (Walk.support_ne_nil _)] at hy
              cases hy
              rw [Walk.head_support]
              have hu_eq : (P i).u = (z (Fin.last t)).1 := by
                have := hc_end (Fin.last t)
                simpa [c_last, hi_last, hside, endOf] using this
              rw [hu_eq]
              exact (hz_adj_a (Fin.last t)).symm)
        else
          SimplePath.ofList ((P i).walk.support ++ [a])
            (by
              have := Walk.length_support (P i).walk
              have hp_pos : 1 ≤ (P i).walk.length := (P i).length_pos
              simp only [List.length_append, List.length_singleton]
              omega)
            (by
              rw [List.nodup_append]
              refine ⟨(P i).isPath.support_nodup, List.nodup_singleton a, ?_⟩
              intro x hx y hy hxy
              subst hxy
              rw [List.mem_singleton] at hy
              subst hy
              exact ha hx)
            (by
              rw [List.isChain_append]
              refine ⟨isChain_adj_mono hH₁_le (P i).support_isChain, List.isChain_singleton a, ?_⟩
              intro x hx y hy
              rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil _)] at hx
              cases hx
              cases hy
              rw [Walk.getLast_support]
              have hs_true : c_last.2 = true := by
                cases hc2 : c_last.2
                · exact False.elim (hside hc2)
                · rfl
              have hv_eq : (P i).v = (z (Fin.last t)).1 := by
                have := hc_end (Fin.last t)
                simpa [c_last, hi_last, hs_true, endOf] using this
              rw [hv_eq]
              exact hz_adj_a (Fin.last t))
      else
        (P i).mono hH₁_le
  -- Uniform formula for `endOf' d`.
  let endOf' : Fin k × Bool → W := fun d ↦ if d.2 then (P' d.1).v else (P' d.1).u
  have hendOf'_eq : ∀ d : Fin k × Bool,
      endOf' d =
        if d = c_last then a
        else if h : ∃ s : Fin t, c s.castSucc = d then (z (Classical.choose h).succ).1
        else endOf d := by
    intro d
    rcases d with ⟨i, side⟩
    by_cases ha : a ∈ (P i).walk.support
    · have hne_last : (i, side) ≠ c_last := by
        intro hEq
        have hi : i = c_last.1 := congrArg Prod.fst hEq
        rw [hi] at ha
        exact hc_last_not_a ha
      simp only [hne_last, ↓reduceIte]
      let hp := hsplit_props i ha
      rcases hp with ⟨hL_ne, hR_ne, hL_head, hR_last, _⟩
      dsimp [endOf', P']
      rw [dif_pos ha]
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, SimplePath.ofList_u]
        by_cases hfL : ∃ s : Fin t, c s.castSucc = (i, false)
        · rw [dif_pos hfL]
          let s₀ := Classical.choose hfL
          have hs₀ : c s₀.castSucc = (i, false) := Classical.choose_spec hfL
          obtain ⟨ha', hinner_eq⟩ := hc_step s₀
          have hhead_app : (((splitLR i ha).1.reverse) ++ a ::
              (if ∃ s : Fin t, c s.castSucc = (i, true) then (splitLR i ha).2.reverse
               else (splitLR i ha).2)).head (by simp [hL_ne]) =
              (splitLR i ha).1.getLast hL_ne := by
            rw [List.head_append_of_ne_nil (by simp [hL_ne]), List.head_reverse]
          simp only [hfL, ↓reduceIte]
          rw [hhead_app]
          have hinv_eq : (splitLR i ha).1.getLast hL_ne = innerVert i ha false := rfl
          rw [hinv_eq]
          have hcongr : innerVert i ha false = innerVert (c s₀.castSucc).1 ha' (c s₀.castSucc).2 :=
            hinner_congr (congrArg Prod.fst hs₀).symm ha ha' (congrArg Prod.snd hs₀).symm
          exact hcongr.trans hinner_eq
        · rw [dif_neg hfL]
          simp only [hfL, ↓reduceIte]
          rw [List.head_append_of_ne_nil hL_ne, hL_head]
          rfl
      · simp only [↓reduceIte, SimplePath.ofList_v]
        by_cases hfR : ∃ s : Fin t, c s.castSucc = (i, true)
        · rw [dif_pos hfR]
          let s₀ := Classical.choose hfR
          have hs₀ : c s₀.castSucc = (i, true) := Classical.choose_spec hfR
          obtain ⟨ha', hinner_eq⟩ := hc_step s₀
          have hR_rev_ne : (splitLR i ha).2.reverse ≠ [] := by simp [hR_ne]
          have hlast_app : ((if ∃ s : Fin t, c s.castSucc = (i, false)
              then (splitLR i ha).1.reverse else (splitLR i ha).1) ++
              a :: (splitLR i ha).2.reverse).getLast (by simp) =
              (splitLR i ha).2.head hR_ne := by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil a _),
              List.getLast_cons hR_rev_ne, List.getLast_reverse]
          simp only [hfR, ↓reduceIte]
          rw [hlast_app]
          have hinv_eq : (splitLR i ha).2.head hR_ne = innerVert i ha true := rfl
          rw [hinv_eq]
          have hcongr : innerVert i ha true = innerVert (c s₀.castSucc).1 ha' (c s₀.castSucc).2 :=
            hinner_congr (congrArg Prod.fst hs₀).symm ha ha' (congrArg Prod.snd hs₀).symm
          exact hcongr.trans hinner_eq
        · rw [dif_neg hfR]
          simp only [hfR, ↓reduceIte]
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil a _),
            List.getLast_cons hR_ne, hR_last]
          rfl
    · have hnot_step : ¬ ∃ s : Fin t, c s.castSucc = (i, side) := by
        rintro ⟨s, hs⟩
        obtain ⟨ha', _⟩ := hc_step s
        have hi : (c s.castSucc).1 = i := congrArg Prod.fst hs
        rw [hi] at ha'
        exact ha ha'
      dsimp [endOf', P']
      rw [dif_neg ha]
      by_cases hi_last : i = c_last.1
      · rw [dif_pos hi_last]
        by_cases hside : c_last.2 = false
        · rw [dif_pos hside]
          cases side
          · have hd_eq : (i, false) = c_last := Prod.ext hi_last hside.symm
            simp [hd_eq]
          · have hd_ne : (i, true) ≠ c_last := by
              intro hEq; have := congrArg Prod.snd hEq; simp [hside] at this
            simp only [hd_ne, ↓reduceIte, dif_neg hnot_step, SimplePath.ofList_v]
            rw [List.getLast_cons (Walk.support_ne_nil _), Walk.getLast_support]
            rfl
        · rw [dif_neg hside]
          have hs_true : c_last.2 = true := by
            cases hc2 : c_last.2
            · exact False.elim (hside hc2)
            · rfl
          cases side
          · have hd_ne : (i, false) ≠ c_last := by
              intro hEq; have := congrArg Prod.snd hEq; simp [hs_true] at this
            simp only [hd_ne, ↓reduceIte, dif_neg hnot_step, SimplePath.ofList_u]
            rw [List.head_append_of_ne_nil (Walk.support_ne_nil _), Walk.head_support]
            rfl
          · have hd_eq : (i, true) = c_last := Prod.ext hi_last hs_true.symm
            simp [hd_eq]
      · rw [dif_neg hi_last]
        have hd_ne : (i, side) ≠ c_last := fun hEq ↦ hi_last (congrArg Prod.fst hEq)
        simp only [hd_ne, ↓reduceIte, dif_neg hnot_step]
        cases side <;> simp [endOf]
  -- Prove the three endpoint properties of `endOf'`.
  have hend'_not_b : ∀ d : Fin k × Bool, endOf' d ≠ b := by
    intro d
    rw [hendOf'_eq]
    split_ifs with hd_last hd_step
    · exact hab_ne
    · intro hEq
      have h0 : z (Classical.choose hd_step).succ = z 0 := Subtype.ext (hEq.trans hz0_val.symm)
      exact Fin.succ_ne_zero _ (hz_inj h0)
    · intro hEq
      have hd_c0 : d = c 0 := hend_inj (hEq.trans (hz0_val.symm.trans (hc_end 0).symm))
      rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
      · subst ht0
        exact hd_last hd_c0
      · exact hd_step ⟨⟨0, ht_pos⟩, hd_c0.symm⟩
  have hend'_inj : Function.Injective endOf' := by
    intro d₁ d₂ hEq
    rw [hendOf'_eq d₁, hendOf'_eq d₂] at hEq
    by_cases h1_last : d₁ = c_last
    · rw [if_pos h1_last] at hEq
      by_cases h2_last : d₂ = c_last
      · exact h1_last.trans h2_last.symm
      · rw [if_neg h2_last] at hEq
        by_cases h2_step : ∃ s : Fin t, c s.castSucc = d₂
        · rw [dif_pos h2_step] at hEq
          exact False.elim ((z (Classical.choose h2_step).succ).2 hEq.symm)
        · rw [dif_neg h2_step] at hEq
          exact False.elim (hend_not_a d₂ hEq.symm)
    · rw [if_neg h1_last] at hEq
      by_cases h2_last : d₂ = c_last
      · rw [if_pos h2_last] at hEq
        by_cases h1_step : ∃ s : Fin t, c s.castSucc = d₁
        · rw [dif_pos h1_step] at hEq
          exact False.elim ((z (Classical.choose h1_step).succ).2 hEq)
        · rw [dif_neg h1_step] at hEq
          exact False.elim (hend_not_a d₁ hEq)
      · rw [if_neg h2_last] at hEq
        by_cases h1_step : ∃ s : Fin t, c s.castSucc = d₁
        · rw [dif_pos h1_step] at hEq
          by_cases h2_step : ∃ s : Fin t, c s.castSucc = d₂
          · rw [dif_pos h2_step] at hEq
            have hs_eq : Classical.choose h1_step = Classical.choose h2_step :=
              Fin.succ_inj.mp (hz_inj (Subtype.ext hEq))
            have h1 := Classical.choose_spec h1_step
            have h2 := Classical.choose_spec h2_step
            rw [hs_eq] at h1
            exact h1.symm.trans h2
          · rw [dif_neg h2_step] at hEq
            exfalso
            let s₁ := Classical.choose h1_step
            have hd₂_eq : d₂ = c s₁.succ := hend_inj (hEq.symm.trans (hc_end s₁.succ).symm)
            by_cases hslast : s₁.succ = Fin.last t
            · exact h2_last (hd₂_eq.trans (congrArg c hslast))
            · obtain ⟨s₂, hs₂⟩ := Fin.eq_castSucc_of_ne_last hslast
              exact h2_step ⟨s₂, (congrArg c hs₂).trans hd₂_eq.symm⟩
        · rw [dif_neg h1_step] at hEq
          by_cases h2_step : ∃ s : Fin t, c s.castSucc = d₂
          · rw [dif_pos h2_step] at hEq
            exfalso
            let s₂ := Classical.choose h2_step
            have hd₁_eq : d₁ = c s₂.succ := hend_inj (hEq.trans (hc_end s₂.succ).symm)
            by_cases hslast : s₂.succ = Fin.last t
            · exact h1_last (hd₁_eq.trans (congrArg c hslast))
            · obtain ⟨s₁, hs₁⟩ := Fin.eq_castSucc_of_ne_last hslast
              exact h1_step ⟨s₁, (congrArg c hs₁).trans hd₁_eq.symm⟩
          · rw [dif_neg h2_step] at hEq
            exact hend_inj hEq
  have hend'_surj : ∀ w : W, w ≠ b → ∃ d : Fin k × Bool, endOf' d = w := by
    intro w hwb
    by_cases hwa : w = a
    · subst hwa
      exact ⟨c_last, by rw [hendOf'_eq, if_pos rfl]⟩
    · by_cases hw_z : ∃ s : Fin (t + 1), (z s).1 = w
      · obtain ⟨s, hs⟩ := hw_z
        have hs_ne0 : s ≠ 0 := by
          intro hs0; subst hs0; exact hwb (hs.symm.trans hz0_val)
        obtain ⟨s', rfl⟩ := Fin.eq_succ_of_ne_zero hs_ne0
        refine ⟨c s'.castSucc, ?_⟩
        rw [hendOf'_eq]
        have hne_l : c s'.castSucc ≠ c_last :=
          fun hEq ↦ Fin.castSucc_ne_last s' (hc_inj hEq)
        have hex : ∃ u : Fin t, c u.castSucc = c s'.castSucc := ⟨s', rfl⟩
        rw [if_neg hne_l, dif_pos hex]
        have hu_eq : Classical.choose hex = s' :=
          Fin.castSucc_inj.mp (hc_inj (Classical.choose_spec hex))
        rw [hu_eq, hs]
      · obtain ⟨d, hd⟩ := hend_surj w hwa
        refine ⟨d, ?_⟩
        rw [hendOf'_eq]
        have hd_not_c : ∀ s : Fin (t + 1), d ≠ c s := by
          intro s hEq
          apply hw_z
          exact ⟨s, (hc_end s).symm.trans (hEq ▸ hd)⟩
        have hne_l : d ≠ c_last := hd_not_c (Fin.last t)
        have hnot_s : ¬ ∃ s : Fin t, c s.castSucc = d :=
          fun ⟨s, hs⟩ ↦ hd_not_c s.castSucc hs.symm
        rw [if_neg hne_l, dif_neg hnot_s]
        exact hd
  -- Characterize edges of `P' i` cleanly for both non-`a` edges and `a`-spoke edges!
  have hP'_non_a : ∀ (i : Fin k) {x y : W}, x ≠ a → y ≠ a →
      ((P' i).graph.Adj x y ↔ (P i).graph.Adj x y) := by
    intro i x y hxa hya
    have hnot_eq_a : ∀ u : W, s(x, y) ≠ s(u, a) ∧ s(x, y) ≠ s(a, u) := by
      intro u
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hya h2
        · exact hxa h1
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hxa h1
        · exact hya h2
    rw [simplePath_graph_adj_iff_memConsecSym, simplePath_graph_adj_iff_memConsecSym]
    dsimp [P']
    by_cases ha : a ∈ (P i).walk.support
    · rw [dif_pos ha, SimplePath.ofList_support, hsplit_eq i ha]
      let hp := hsplit_props i ha
      set L' := if ∃ s : Fin t, c s.castSucc = (i, false)
        then (splitLR i ha).1.reverse else (splitLR i ha).1
      set R' := if ∃ s : Fin t, c s.castSucc = (i, true)
        then (splitLR i ha).2.reverse else (splitLR i ha).2
      have hL'_ne : L' ≠ [] := by
        dsimp [L']
        split_ifs
        · exact List.reverse_ne_nil_iff.mpr hp.choose
        · exact hp.choose
      have hR'_ne : R' ≠ [] := by
        dsimp [R']
        split_ifs
        · exact List.reverse_ne_nil_iff.mpr hp.2.choose
        · exact hp.2.choose
      rw [memConsecSym_append_cons L' a R',
        memConsecSym_append_cons (splitLR i ha).1 a (splitLR i ha).2,
        memConsecSym_snoc _ hL'_ne, memConsecSym_snoc _ hp.choose,
        memConsecSym_cons a _ hR'_ne, memConsecSym_cons a _ hp.2.choose]
      have hL_iff : memConsecSym L' s(x, y) ↔ memConsecSym (splitLR i ha).1 s(x, y) := by
        dsimp [L']
        split_ifs
        · exact memConsecSym_reverse _ _
        · rfl
      have hR_iff : memConsecSym R' s(x, y) ↔ memConsecSym (splitLR i ha).2 s(x, y) := by
        dsimp [R']
        split_ifs
        · exact memConsecSym_reverse _ _
        · rfl
      simp [(hnot_eq_a _).1, (hnot_eq_a _).2, hL_iff, hR_iff]
    · rw [dif_neg ha]
      by_cases hi_last : i = c_last.1
      · rw [dif_pos hi_last]
        by_cases hside : c_last.2 = false
        · rw [dif_pos hside, SimplePath.ofList_support, memConsecSym_cons a _ (Walk.support_ne_nil _)]
          simp [(hnot_eq_a _).2]
        · rw [dif_neg hside, SimplePath.ofList_support, memConsecSym_snoc _ (Walk.support_ne_nil _)]
          simp [(hnot_eq_a _).1]
      · rw [dif_neg hi_last, SimplePath.mono_support]
  -- Characterize `a`-spoke edges `(P' i).graph.Adj x a`!
  let spokeOf (i : Fin k) (ha : a ∈ (P i).walk.support) (side : Bool) : W :=
    if ∃ s : Fin t, c s.castSucc = (i, side) then endOf (i, side) else innerVert i ha side
  have hP'_spoke_a : ∀ (i : Fin k) (x : W),
      (P' i).graph.Adj x a ↔
        if ha : a ∈ (P i).walk.support then
          x = spokeOf i ha false ∨ x = spokeOf i ha true
        else
          i = c_last.1 ∧ x = (z (Fin.last t)).1 := by
    intro i x
    have hx_pair : ∀ w : W, w ≠ a → (s(x, a) = s(w, a) ↔ x = w) := by
      intro w hwa
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, h2⟩)
        · rfl
        · exact False.elim (hwa h2.symm)
      · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
    rw [simplePath_graph_adj_iff_memConsecSym]
    dsimp [P']
    by_cases ha : a ∈ (P i).walk.support
    · rw [dif_pos ha, dif_pos ha, SimplePath.ofList_support, memConsecSym_append_cons]
      let hp := hsplit_props i ha
      rcases hp with ⟨hL_ne, hR_ne, hL_head, hR_last, _, _, ha_not_L, ha_not_R, _⟩
      set L' := if ∃ s : Fin t, c s.castSucc = (i, false)
        then (splitLR i ha).1.reverse else (splitLR i ha).1
      set R' := if ∃ s : Fin t, c s.castSucc = (i, true)
        then (splitLR i ha).2.reverse else (splitLR i ha).2
      have hL'_ne : L' ≠ [] := by dsimp [L']; split_ifs <;> simp [hL_ne]
      have hR'_ne : R' ≠ [] := by dsimp [R']; split_ifs <;> simp [hR_ne]
      rw [memConsecSym_snoc _ hL'_ne, memConsecSym_cons a _ hR'_ne]
      have hnot_L' : ¬ memConsecSym L' s(x, a) := by
        intro hm
        have haL' : a ∈ L' := (mem_of_memConsecSym hm).2
        dsimp [L'] at haL'; split_ifs at haL' <;> simp [ha_not_L] at haL'
      have hnot_R' : ¬ memConsecSym R' s(x, a) := by
        intro hm
        have haR' : a ∈ R' := (mem_of_memConsecSym hm).2
        dsimp [R'] at haR'; split_ifs at haR' <;> simp [ha_not_R] at haR'
      have hlast_eq : L'.getLast hL'_ne = spokeOf i ha false := by
        dsimp [L', spokeOf, innerVert, endOf]
        split_ifs with hfL
        · simp [hL_head]
        · rfl
      have hhead_eq : R'.head hR'_ne = spokeOf i ha true := by
        dsimp [R', spokeOf, innerVert, endOf]
        split_ifs with hfR
        · simp [hR_last]
        · rfl
      have hspF_ne : spokeOf i ha false ≠ a := by
        dsimp [spokeOf]
        split_ifs
        · exact hend_not_a (i, false)
        · exact (hinner_ne i ha false).1
      have hspT_ne : spokeOf i ha true ≠ a := by
        dsimp [spokeOf]
        split_ifs
        · exact hend_not_a (i, true)
        · exact (hinner_ne i ha true).1
      rw [hlast_eq, hhead_eq, Sym2.eq_swap (a := a) (b := spokeOf i ha true),
        hx_pair _ hspF_ne, hx_pair _ hspT_ne]
      simp [hnot_L', hnot_R']
    · rw [dif_neg ha, dif_neg ha]
      have hnot_Pi : ¬ memConsecSym (P i).walk.support s(x, a) :=
        fun hm ↦ ha (mem_of_memConsecSym hm).2
      have hzt_ne_a : (z (Fin.last t)).1 ≠ a := (z (Fin.last t)).2
      by_cases hi_last : i = c_last.1
      · rw [dif_pos hi_last]
        by_cases hside : c_last.2 = false
        · rw [dif_pos hside, SimplePath.ofList_support,
            memConsecSym_cons a _ (Walk.support_ne_nil _)]
          have hu_eq : ((P i).walk.support).head (Walk.support_ne_nil _) = (z (Fin.last t)).1 := by
            rw [Walk.head_support]
            have := hc_end (Fin.last t)
            simpa [c_last, hi_last, hside, endOf] using this
          rw [hu_eq, Sym2.eq_swap (a := a), hx_pair _ hzt_ne_a]
          simp [hi_last, hnot_Pi]
        · rw [dif_neg hside, SimplePath.ofList_support,
            memConsecSym_snoc _ (Walk.support_ne_nil _)]
          have hs_true : c_last.2 = true := by
            cases hc2 : c_last.2
            · exact False.elim (hside hc2)
            · rfl
          have hv_eq : ((P i).walk.support).getLast (Walk.support_ne_nil _) = (z (Fin.last t)).1 := by
            rw [Walk.getLast_support]
            have := hc_end (Fin.last t)
            simpa [c_last, hi_last, hs_true, endOf] using this
          rw [hv_eq, hx_pair _ hzt_ne_a]
          simp [hi_last, hnot_Pi]
      · rw [dif_neg hi_last, SimplePath.mono_support]
        simp [hi_last, hnot_Pi]
  -- Spoke injectivity across distinct paths `i₁ ≠ i₂` and coverage of `N_H(a)`.
  have hspoke_disj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ∀ x : W,
      (P' i₁).graph.Adj x a → ¬ (P' i₂).graph.Adj x a := by
    intro i₁ i₂ hne x h1 h2
    rw [hP'_spoke_a] at h1 h2
    -- Helper: classify any `x` with `(P' i).graph.Adj x a` into either `(z s).1` (for a unique `s`)
    -- or `innerVert i ha side` (not in `range z`).
    have hclass : ∀ (i : Fin k),
        (if ha : a ∈ (P i).walk.support then x = spokeOf i ha false ∨ x = spokeOf i ha true
         else i = c_last.1 ∧ x = (z (Fin.last t)).1) →
        (∃ s : Fin (t + 1), x = (z s).1 ∧ (c s).1 = i) ∨
        (∃ (ha : a ∈ (P i).walk.support) (side : Bool),
          x = innerVert i ha side ∧ ¬ ∃ s : Fin t, c s.castSucc = (i, side)) := by
      intro i hi_cond
      by_cases ha : a ∈ (P i).walk.support
      · rw [dif_pos ha] at hi_cond
        rcases hi_cond with hF | hT
        · dsimp [spokeOf] at hF
          split_ifs at hF with hf
          · obtain ⟨s, hs⟩ := hf
            exact Or.inl ⟨s.castSucc, hF.trans (by rw [← hs, hc_end]), congrArg Prod.fst hs⟩
          · exact Or.inr ⟨ha, false, hF, hf⟩
        · dsimp [spokeOf] at hT
          split_ifs at hT with hf
          · obtain ⟨s, hs⟩ := hf
            exact Or.inl ⟨s.castSucc, hT.trans (by rw [← hs, hc_end]), congrArg Prod.fst hs⟩
          · exact Or.inr ⟨ha, true, hT, hf⟩
      · rw [dif_neg ha] at hi_cond
        exact Or.inl ⟨Fin.last t, hi_cond.2, hi_cond.1.symm⟩
    rcases hclass i₁ h1 with ⟨s₁, hx1, hc1⟩ | ⟨ha₁, sd₁, hx1, hnf1⟩ <;>
      rcases hclass i₂ h2 with ⟨s₂, hx2, hc2⟩ | ⟨ha₂, sd₂, hx2, hnf2⟩
    · have hs : s₁ = s₂ := hz_inj (Subtype.ext (hx1.symm.trans hx2))
      exact hne (hc1.symm.trans (hs ▸ hc2))
    · have h_ne0 : s₁ ≠ 0 := by
        intro hs0; subst hs0
        exact (hinner_ne i₂ ha₂ sd₂).2 (hx2.symm.trans (hx1.trans hz0_val))
      obtain ⟨s', rfl⟩ := Fin.eq_succ_of_ne_zero h_ne0
      obtain ⟨ha', hinner_s'⟩ := hc_step s'
      obtain ⟨hi_eq, hsd_eq⟩ :=
        hinner_inj _ ha' _ _ ha₂ _ (hinner_s'.trans (hx1.symm.trans hx2))
      exact hnf2 ⟨s', Prod.ext hi_eq hsd_eq⟩
    · have h_ne0 : s₂ ≠ 0 := by
        intro hs0; subst hs0
        exact (hinner_ne i₁ ha₁ sd₁).2 (hx1.symm.trans (hx2.trans hz0_val))
      obtain ⟨s', rfl⟩ := Fin.eq_succ_of_ne_zero h_ne0
      obtain ⟨ha', hinner_s'⟩ := hc_step s'
      obtain ⟨hi_eq, hsd_eq⟩ :=
        hinner_inj _ ha' _ _ ha₁ _ (hinner_s'.trans (hx2.symm.trans hx1))
      exact hnf1 ⟨s', Prod.ext hi_eq hsd_eq⟩
    · obtain ⟨hi_eq, _⟩ := hinner_inj _ ha₁ _ _ ha₂ _ (hx1.symm.trans hx2)
      exact hne hi_eq
  refine ⟨P', ?_, ?_, hend'_not_b, hend'_inj, hend'_surj⟩
  · intro i₁ i₂ hne
    rw [disjoint_iff_inf_le]
    intro x y ⟨h1, h2⟩
    by_cases hxa : x = a
    · subst hxa
      exact hspoke_disj i₁ i₂ hne y h1.symm h2.symm
    · by_cases hya : y = a
      · subst hya
        exact hspoke_disj i₁ i₂ hne x h1 h2
      · rw [hP'_non_a i₁ hxa hya] at h1
        rw [hP'_non_a i₂ hxa hya] at h2
        exact disjoint_iff_inf_le.mp (hdisj hne) ⟨h1, h2⟩
  · have hcov_spoke : ∀ u : W, H.Adj u a → ∃ i, (P' i).graph.Adj u a := by
      intro u huv
      by_cases hu_z : ∃ s : Fin (t + 1), (z s).1 = u
      · obtain ⟨s, rfl⟩ := hu_z
        by_cases hslast : s = Fin.last t
        · subst hslast
          refine ⟨c_last.1, ?_⟩
          rw [hP'_spoke_a, dif_neg hc_last_not_a]
          exact ⟨rfl, rfl⟩
        · obtain ⟨s', rfl⟩ := Fin.eq_castSucc_of_ne_last hslast
          obtain ⟨ha', _⟩ := hc_step s'
          refine ⟨(c s'.castSucc).1, ?_⟩
          rw [hP'_spoke_a, dif_pos ha']
          cases hsd : (c s'.castSucc).2
          · left
            dsimp [spokeOf]
            have hex : ∃ r : Fin t, c r.castSucc = ((c s'.castSucc).1, false) :=
              ⟨s', Prod.ext rfl hsd⟩
            rw [if_pos hex]
            have : ((c s'.castSucc).1, false) = c s'.castSucc := Prod.ext rfl hsd.symm
            rw [this, hc_end]
          · right
            dsimp [spokeOf]
            have hex : ∃ r : Fin t, c r.castSucc = ((c s'.castSucc).1, true) :=
              ⟨s', Prod.ext rfl hsd⟩
            rw [if_pos hex]
            have : ((c s'.castSucc).1, true) = c s'.castSucc := Prod.ext rfl hsd.symm
            rw [this, hc_end]
      · have hub : u ≠ b := fun hub_eq ↦ hu_z ⟨0, hz0_val.trans hub_eq.symm⟩
        have hH₁_ua : H₁.Adj u a := by
          refine ⟨huv, ?_⟩
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, not_and]
          rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact False.elim (huv.ne rfl)
          · exact False.elim (hub rfl)
        dsimp only [H₁] at hH₁_ua
        rw [← hsup, iSup_adj] at hH₁_ua
        obtain ⟨i, hi⟩ := hH₁_ua
        have ha : a ∈ (P i).walk.support := (P i).adj_imp_mem_support hi |>.2
        have hu_inner : u = innerVert i ha false ∨ u = innerVert i ha true := by
          rw [simplePath_graph_adj_iff_memConsecSym, hsplit_eq i ha,
            memConsecSym_append_cons] at hi
          let hp := hsplit_props i ha
          rcases hp with ⟨hL_ne, hR_ne, _, _, _, _, ha_not_L, ha_not_R, _⟩
          rw [memConsecSym_snoc _ hL_ne, memConsecSym_cons a _ hR_ne] at hi
          rcases hi with (hmL | heqL) | (heqR | hmR)
          · exact False.elim (ha_not_L (mem_of_memConsecSym hmL).2)
          · left
            rcases Sym2.eq_iff.mp heqL with ⟨h1, _⟩ | ⟨rfl, _⟩
            · exact h1
            · exact False.elim (huv.ne rfl)
          · right
            rcases Sym2.eq_iff.mp heqR with ⟨rfl, _⟩ | ⟨h1, _⟩
            · exact False.elim (huv.ne rfl)
            · exact h1
          · exact False.elim (ha_not_R (mem_of_memConsecSym hmR).2)
        refine ⟨i, ?_⟩
        rw [hP'_spoke_a, dif_pos ha]
        rcases hu_inner with huF | huT
        · left
          dsimp [spokeOf]
          have hnot_f : ¬ ∃ s : Fin t, c s.castSucc = (i, false) := by
            rintro ⟨s, hs⟩
            obtain ⟨ha', hEq⟩ := hc_step s
            have hcongr : innerVert (c s.castSucc).1 ha' (c s.castSucc).2 = innerVert i ha false :=
              hinner_congr (congrArg Prod.fst hs) ha' ha (congrArg Prod.snd hs)
            exact hu_z ⟨s.succ, hEq.symm.trans (hcongr.trans huF.symm)⟩
          rw [if_neg hnot_f, huF]
        · right
          dsimp [spokeOf]
          have hnot_f : ¬ ∃ s : Fin t, c s.castSucc = (i, true) := by
            rintro ⟨s, hs⟩
            obtain ⟨ha', hEq⟩ := hc_step s
            have hcongr : innerVert (c s.castSucc).1 ha' (c s.castSucc).2 = innerVert i ha true :=
              hinner_congr (congrArg Prod.fst hs) ha' ha (congrArg Prod.snd hs)
            exact hu_z ⟨s.succ, hEq.symm.trans (hcongr.trans huT.symm)⟩
          rw [if_neg hnot_f, huT]
    ext x y
    rw [iSup_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact (P' i).graph_le hi
    · intro hxy
      by_cases hxa : x = a
      · subst hxa
        obtain ⟨i, hi⟩ := hcov_spoke y hxy.symm
        exact ⟨i, hi.symm⟩
      · by_cases hya : y = a
        · subst hya
          exact hcov_spoke x hxy
        · have hH₁_xy : H₁.Adj x y := by
            refine ⟨hxy, ?_⟩
            simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, not_and]
            rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
            · exact False.elim (hxa rfl)
            · exact False.elim (hya rfl)
          dsimp only [H₁] at hH₁_xy
          rw [← hsup, iSup_adj] at hH₁_xy
          obtain ⟨i, hi⟩ := hH₁_xy
          exact ⟨i, (hP'_non_a i hxa hya).mpr hi⟩

/-- Project a list `l : List (Option W)` with `none ∉ l` down to `List W`. -/
private def unoptionList {W : Type*} : ∀ (l : List (Option W)), none ∉ l → List W
  | [], _ => []
  | none :: _, hnone => False.elim (hnone List.mem_cons_self)
  | some w :: rest, hnone =>
    w :: unoptionList rest (fun hm ↦ hnone (List.mem_cons_of_mem _ hm))

private lemma map_some_unoptionList {W : Type*} :
    ∀ (l : List (Option W)) (hnone : none ∉ l), (unoptionList l hnone).map some = l
  | [], _ => rfl
  | none :: _, hnone => False.elim (hnone List.mem_cons_self)
  | some w :: rest, hnone =>
    congrArg (some w :: ·) (map_some_unoptionList rest (fun hm ↦ hnone (List.mem_cons_of_mem _ hm)))

private lemma memConsecSym_map_inj {U W : Type*} {f : U → W} (hf : Function.Injective f) :
    ∀ (l : List U) (x y : U),
      memConsecSym (l.map f) s(f x, f y) ↔ memConsecSym l s(x, y)
  | [], _, _ => by simp [memConsecSym]
  | [_], _, _ => by simp [memConsecSym]
  | a :: b :: rest, x, y => by
    simp only [List.map_cons, memConsecSym]
    have hpair : (s(f x, f y) = s(f a, f b)) ↔ (s(x, y) = s(a, b)) := by
      simp only [Sym2.eq_iff, hf.eq_iff]
    exact or_congr hpair (memConsecSym_map_inj hf (b :: rest) x y)

private lemma single_edge_sdiff_edgeSet_ncard {W : Type*} [Fintype W]
    {H : SimpleGraph W} {a b : W} (hadj : H.Adj a b) :
    (H \ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet.ncard + 1 = H.edgeSet.ncard := by
  have hmem : s(a, b) ∈ H.edgeSet := hadj
  have heq : (H \ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet = H.edgeSet \ {s(a, b)} := by
    ext e
    induction e with
    | h x y =>
      simp only [mem_edgeSet, sdiff_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
        Set.mem_sdiff]
      constructor
      · rintro ⟨hxy, hnot⟩
        exact ⟨hxy, fun heq_s ↦ hnot ⟨heq_s, hxy.ne⟩⟩
      · rintro ⟨hxy, hne_s⟩
        exact ⟨hxy, fun ⟨heq_s, _⟩ ↦ hne_s heq_s⟩
  rw [heq]
  exact Set.ncard_sdiff_singleton_add_one hmem

private lemma single_edge_sdiff_neighborSet {W : Type*}
    (H : SimpleGraph W) (a b : W) :
    (H \ SimpleGraph.fromEdgeSet {s(a, b)}).neighborSet a = H.neighborSet a \ {b} ∧
    (H \ SimpleGraph.fromEdgeSet {s(a, b)}).neighborSet b = H.neighborSet b \ {a} ∧
    ∀ w : W, w ≠ a → w ≠ b →
      (H \ SimpleGraph.fromEdgeSet {s(a, b)}).neighborSet w = H.neighborSet w := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mem_neighborSet, sdiff_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Set.mem_sdiff]
    constructor
    · rintro ⟨hax, hnot⟩
      exact ⟨hax, fun hxb ↦ hnot ⟨Sym2.eq_iff.mpr (Or.inl ⟨rfl, hxb⟩), hax.ne⟩⟩
    · rintro ⟨hax, hxb⟩
      refine ⟨hax, ?_⟩
      rintro ⟨heq, hne⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxb rfl
      · exact hne rfl
  · ext x
    simp only [mem_neighborSet, sdiff_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Set.mem_sdiff]
    constructor
    · rintro ⟨hbx, hnot⟩
      exact ⟨hbx, fun hxa ↦ hnot ⟨Sym2.eq_iff.mpr (Or.inr ⟨rfl, hxa⟩), hbx.ne⟩⟩
    · rintro ⟨hbx, hxa⟩
      refine ⟨hbx, ?_⟩
      rintro ⟨heq, hne⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · exact hne rfl
      · exact hxa rfl
  · intro w hwa hwb
    ext x
    simp only [mem_neighborSet, sdiff_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    rintro _ ⟨heq, _⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwa rfl
    · exact hwb rfl

/-- Graph on `Option W` embedding `H` on `some '' univ` and adding a degree-1 leaf `none`
attached to `some u₀`. -/
private def addLeafGraph {W : Type*} (H : SimpleGraph W) (u₀ : W) : SimpleGraph (Option W) where
  Adj x y :=
    (∃ a b : W, x = some a ∧ y = some b ∧ H.Adj a b) ∨
    (x = some u₀ ∧ y = none) ∨ (x = none ∧ y = some u₀)
  symm := ⟨by
    rintro x y (⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨b, a, rfl, rfl, hab.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    rintro x (⟨a, b, rfl, hEq, hab⟩ | ⟨rfl, hEq⟩ | ⟨rfl, hEq⟩)
    · exact hab.ne (Option.some.inj hEq)
    · simp at hEq
    · simp at hEq⟩

@[simp]
private lemma addLeafGraph_adj {W : Type*} (H : SimpleGraph W) (u₀ : W) (x y : Option W) :
    (addLeafGraph H u₀).Adj x y ↔
      (∃ a b : W, x = some a ∧ y = some b ∧ H.Adj a b) ∨
      (x = some u₀ ∧ y = none) ∨ (x = none ∧ y = some u₀) := Iff.rfl

private noncomputable def projLeafPath {W : Type*} {H : SimpleGraph W} {u₀ : W}
    (l : List (Option W)) (hlen : 2 ≤ l.length) (hnd : l.Nodup) (hnone : none ∉ l)
    (hch : l.IsChain (fun x y ↦ (addLeafGraph H u₀).Adj x y)) : SimplePath H :=
  let lw := unoptionList l hnone
  have hmap_eq : lw.map some = l := map_some_unoptionList l hnone
  SimplePath.ofList lw
    (by rw [← List.length_map some, hmap_eq]; exact hlen)
    ((List.nodup_map_iff (Option.some_injective W)).mp (hmap_eq ▸ hnd))
    (by
      have hch_map : (lw.map some).IsChain (fun x y ↦ (addLeafGraph H u₀).Adj x y) :=
        hmap_eq ▸ hch
      rw [List.isChain_map] at hch_map
      exact hch_map.imp (fun a b hab ↦ by
        rcases hab with ⟨a', b', ha', hb', hab'⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · cases ha'; cases hb'; exact hab'
        · simp at h2
        · simp at h1))

@[simp]
private lemma projLeafPath_support {W : Type*} {H : SimpleGraph W} {u₀ : W}
    (l : List (Option W)) (hlen : 2 ≤ l.length) (hnd : l.Nodup) (hnone : none ∉ l)
    (hch : l.IsChain (fun x y ↦ (addLeafGraph H u₀).Adj x y)) :
    (projLeafPath l hlen hnd hnone hch).walk.support = unoptionList l hnone := by
  unfold projLeafPath
  exact SimplePath.ofList_support _ _ _ _

private lemma projLeafPath_u {W : Type*} {H : SimpleGraph W} {u₀ : W}
    (l : List (Option W)) (hlen : 2 ≤ l.length) (hnd : l.Nodup) (hnone : none ∉ l)
    (hch : l.IsChain (fun x y ↦ (addLeafGraph H u₀).Adj x y))
    (hne : unoptionList l hnone ≠ []) :
    (projLeafPath l hlen hnd hnone hch).u = (unoptionList l hnone).head hne := rfl

private lemma projLeafPath_v {W : Type*} {H : SimpleGraph W} {u₀ : W}
    (l : List (Option W)) (hlen : 2 ≤ l.length) (hnd : l.Nodup) (hnone : none ∉ l)
    (hch : l.IsChain (fun x y ↦ (addLeafGraph H u₀).Adj x y))
    (hne : unoptionList l hnone ≠ []) :
    (projLeafPath l hlen hnd hnone hch).v = (unoptionList l hnone).getLast hne := rfl

open scoped Classical in
/-- **Inductive Odd-Endpoints Lovász Decomposition (`lovasz_odd_ends_decomp`)**:
Every finite simple graph `H` on `W : Type` having at most one even-degree vertex partitions into
`k` pairwise edge-disjoint `SimplePath H`s whose `2k` endpoints biject onto the odd-degree
vertices of `H`. -/
private lemma lovasz_odd_ends_decomp :
    ∀ (M : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W),
      (Finset.univ.filter (fun w : W ↦ Even (H.neighborSet w).ncard)).card ≤ 1 →
      2 * H.edgeSet.ncard +
        (Finset.univ.filter (fun w : W ↦ Even (H.neighborSet w).ncard)).card ≤ M →
      ∃ (k : ℕ) (P : Fin k → SimplePath H),
        Pairwise (fun i j ↦ Disjoint (P i).graph (P j).graph) ∧
        (⨆ i, (P i).graph) = H ∧
        (∀ c : Fin k × Bool,
          Odd (H.neighborSet (if c.2 then (P c.1).v else (P c.1).u)).ncard) ∧
        Function.Injective (fun c : Fin k × Bool ↦ if c.2 then (P c.1).v else (P c.1).u) ∧
        (∀ w : W, Odd (H.neighborSet w).ncard →
          ∃ c : Fin k × Bool, (if c.2 then (P c.1).v else (P c.1).u) = w) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro W _ H heven_le hM
    set E_even := Finset.univ.filter (fun w : W ↦ Even (H.neighborSet w).ncard)
    -- Case 0: `H` has zero edges (`H = ⊥`).
    by_cases hm0 : H.edgeSet.ncard = 0
    · have hempty : H.edgeSet = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hm0
      have hbot : H = ⊥ := by
        ext x y
        simp only [bot_adj, iff_false]
        intro hxy
        have : s(x, y) ∈ H.edgeSet := hxy
        rw [hempty] at this
        exact this
      refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp [hbot], fun c ↦ Fin.elim0 c.1,
        fun c ↦ Fin.elim0 c.1, ?_⟩
      intro w hw_odd
      rw [hbot] at hw_odd
      have h0 : ((⊥ : SimpleGraph W).neighborSet w) = ∅ := by ext; simp
      rw [h0, Set.ncard_empty] at hw_odd
      exact False.elim (Nat.not_odd_zero hw_odd)
    -- Now `1 ≤ H.edgeSet.ncard`.
    have hm_pos : 1 ≤ H.edgeSet.ncard := Nat.pos_of_ne_zero hm0
    by_cases heven1 : E_even.card = 1
    · -- **Type 1**: Unique even-degree vertex `b`.
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp heven1
      have hw_odd_iff : ∀ w : W, Odd (H.neighborSet w).ncard ↔ w ≠ b := by
        intro w
        rw [← Nat.not_even_iff_odd]
        have hmem_iff : Even (H.neighborSet w).ncard ↔ w ∈ E_even := by
          simp [E_even]
        rw [hmem_iff, hb_eq, Finset.mem_singleton]
      by_cases hdeg_b0 : (H.neighborSet b).ncard = 0
      · -- Subcase 1a: `b` is isolated in `H`; delete vertex `b`.
        have hb_empty : H.neighborSet b = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hdeg_b0
        have hno_b : ∀ w : W, ¬ H.Adj b w := fun w hbw ↦ by
          have : w ∈ H.neighborSet b := hbw
          rw [hb_empty] at this
          exact this
        let W' := {w : W // w ≠ b}
        let H' : SimpleGraph W' := H.induce {w : W | w ≠ b}
        have hdeg_W' : ∀ w : W', (H'.neighborSet w).ncard = (H.neighborSet w.1).ncard := by
          intro w
          have himg : Subtype.val '' (H'.neighborSet w) = H.neighborSet w.1 := by
            ext x
            simp only [Set.mem_image, mem_neighborSet]
            constructor
            · rintro ⟨y, hy, rfl⟩
              exact hy
            · intro hwx
              have hxb : x ≠ b := fun hEq ↦ hno_b w.1 (hEq ▸ hwx.symm)
              exact ⟨⟨x, hxb⟩, hwx, rfl⟩
          rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
        have heven_H' : (Finset.univ.filter (fun w : W' ↦ Even (H'.neighborSet w).ncard)) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            Nat.not_even_iff_odd, hdeg_W']
          exact (hw_odd_iff w.1).mpr w.2
        have hedge_H' : H'.edgeSet.ncard ≤ H.edgeSet.ncard := by
          let f : Sym2 W' → Sym2 W := Sym2.map Subtype.val
          have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
          rw [← Set.ncard_image_of_injective H'.edgeSet hf_inj]
          refine Set.ncard_le_ncard ?_
          rintro _ ⟨e, he, rfl⟩
          induction e with
          | h x y => exact he
        have hM' : 2 * H'.edgeSet.ncard +
            (Finset.univ.filter (fun w : W' ↦ Even (H'.neighborSet w).ncard)).card < M := by
          rw [heven_H', Finset.card_empty]
          omega
        obtain ⟨k, P', hdisj', hsup', _, hinj', hsurj'⟩ :=
          ih _ hM' W' H' (by rw [heven_H']; simp) le_rfl
        let φ : H' →g H := ⟨Subtype.val, fun h ↦ h⟩
        have hφ : ∀ z : W', φ z = z.1 := fun _ ↦ rfl
        let P : Fin k → SimplePath H := fun i ↦ (P' i).map φ Subtype.val_injective
        refine ⟨k, P, ?_, ?_, ?_, ?_, ?_⟩
        · intro i₁ i₂ hne
          rw [disjoint_iff_inf_le]
          intro x y ⟨h1, h2⟩
          rw [SimplePath.map_graph_adj] at h1 h2
          rcases h1 with ⟨a₁, b₁, ha₁, rfl, rfl⟩
          rcases h2 with ⟨a₂, b₂, ha₂, hxa, hyb⟩
          have ha_eq : a₂ = a₁ := Subtype.val_injective hxa
          have hb_eq : b₂ = b₁ := Subtype.val_injective hyb
          subst ha_eq; subst hb_eq
          exact disjoint_iff_inf_le.mp (hdisj' hne) ⟨ha₁, ha₂⟩
        · ext x y
          rw [iSup_adj]
          constructor
          · rintro ⟨i, hi⟩
            exact (P i).graph_le hi
          · intro hxy
            have hxb : x ≠ b := fun hEq ↦ hno_b y (hEq ▸ hxy)
            have hyb : y ≠ b := fun hEq ↦ hno_b x (hEq ▸ hxy.symm)
            have hH'_xy : H'.Adj ⟨x, hxb⟩ ⟨y, hyb⟩ := hxy
            rw [← hsup', iSup_adj] at hH'_xy
            obtain ⟨i, hi⟩ := hH'_xy
            refine ⟨i, ?_⟩
            rw [SimplePath.map_graph_adj]
            exact ⟨⟨x, hxb⟩, ⟨y, hyb⟩, hi, rfl, rfl⟩
        · rintro ⟨i, side⟩
          rw [hw_odd_iff]
          cases side
          · simpa [P, hφ] using (P' i).u.2
          · simpa [P, hφ] using (P' i).v.2
        · rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ hEq
          apply hinj'
          apply Subtype.ext
          cases s₁ <;> cases s₂ <;> simpa [P, hφ] using hEq
        · intro w hw
          have hwb : w ≠ b := (hw_odd_iff w).mp hw
          have hw' : Odd (H'.neighborSet ⟨w, hwb⟩).ncard := by
            rw [hdeg_W']
            exact hw
          obtain ⟨⟨i, side⟩, hc⟩ := hsurj' ⟨w, hwb⟩ hw'
          refine ⟨(i, side), ?_⟩
          cases side <;> simpa [P, hφ] using congrArg Subtype.val hc
      · -- Subcase 1b: `b` has positive even degree; pick neighbor `a` and apply `simultaneous_switch_absorb`.
        have hne_empty : (H.neighborSet b).Nonempty :=
          Set.nonempty_of_ncard_ne_zero hdeg_b0
        obtain ⟨a, hadj_ba⟩ := hne_empty
        have hadj_ab : H.Adj a b := hadj_ba.symm
        have hab_ne : a ≠ b := hadj_ab.ne
        let H₁ := H \ SimpleGraph.fromEdgeSet {s(a, b)}
        have hedge_H₁ : H₁.edgeSet.ncard + 1 = H.edgeSet.ncard :=
          single_edge_sdiff_edgeSet_ncard hadj_ab
        obtain ⟨hN_a, hN_b, hN_rest⟩ := single_edge_sdiff_neighborSet H a b
        have ha_odd_H : Odd (H.neighborSet a).ncard := (hw_odd_iff a).mpr hab_ne
        have hb_even_H : Even (H.neighborSet b).ncard := by
          have hb_mem : b ∈ E_even := by simp [hb_eq]
          exact (Finset.mem_filter.mp hb_mem).2
        have ha_even_H₁ : Even (H₁.neighborSet a).ncard := by
          have h1 : (H₁.neighborSet a).ncard + 1 = (H.neighborSet a).ncard := by
            rw [hN_a]
            exact Set.ncard_sdiff_singleton_add_one hadj_ab
          obtain ⟨m, hm⟩ := ha_odd_H
          exact ⟨m, by omega⟩
        have hb_odd_H₁ : Odd (H₁.neighborSet b).ncard := by
          have h1 : (H₁.neighborSet b).ncard + 1 = (H.neighborSet b).ncard := by
            rw [hN_b]
            exact Set.ncard_sdiff_singleton_add_one hadj_ba
          have hpos := Nat.pos_of_ne_zero hdeg_b0
          obtain ⟨m, hm⟩ := hb_even_H
          exact ⟨m - 1, by omega⟩
        have heven_H₁ : Finset.univ.filter (fun w : W ↦ Even (H₁.neighborSet w).ncard) = {a} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hwa : w = a
          · subst hwa; simp [ha_even_H₁]
          · by_cases hwb : w = b
            · subst hwb
              simp [hwa, Nat.not_even_iff_odd.mpr hb_odd_H₁]
            · rw [hN_rest w hwa hwb]
              simp [hwa, Nat.not_even_iff_odd.mpr ((hw_odd_iff w).mpr hwb)]
        have hodd_H₁_iff : ∀ w : W, Odd (H₁.neighborSet w).ncard ↔ w ≠ a := by
          intro w
          rw [← Nat.not_even_iff_odd]
          have : Even (H₁.neighborSet w).ncard ↔ w ∈ ({a} : Finset W) := by
            rw [← heven_H₁]; simp
          simpa using this.not
        have hM₁ : 2 * H₁.edgeSet.ncard +
            (Finset.univ.filter (fun w : W ↦ Even (H₁.neighborSet w).ncard)).card < M := by
          rw [heven_H₁, Finset.card_singleton]
          change _ at heven1
          omega
        obtain ⟨k, P₁, hdisj₁, hsup₁, hodd₁, hinj₁, hsurj₁⟩ :=
          ih _ hM₁ W H₁ (by rw [heven_H₁]; simp) le_rfl
        obtain ⟨P', hdisj', hsup', hnot_b, hinj', hsurj'⟩ :=
          simultaneous_switch_absorb hadj_ab P₁ hdisj₁ hsup₁
            (fun c ↦ (hodd_H₁_iff _).mp (hodd₁ c))
            hinj₁
            (fun w hwa ↦ hsurj₁ w ((hodd_H₁_iff w).mpr hwa))
        exact ⟨k, P', hdisj', hsup', fun c ↦ (hw_odd_iff _).mpr (hnot_b c),
          hinj', fun w hw ↦ hsurj' w ((hw_odd_iff w).mp hw)⟩
    · -- **Type 2**: `(evenSet H).card = 0` — ALL vertices of `H` have odd degree!
      have heven0 : E_even.card = 0 := by omega
      have hall_odd : ∀ w : W, Odd (H.neighborSet w).ncard := by
        intro w
        rw [← Nat.not_even_iff_odd]
        intro hev
        have : w ∈ E_even := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hev⟩
        rw [Finset.card_eq_zero.mp heven0] at this
        exact Finset.notMem_empty w this
      by_cases hdeg1 : ∃ u₁ : W, (H.neighborSet u₁).ncard = 1
      · -- Subcase 2a: Peel a degree-1 vertex `u₁` with unique neighbor `u₀`.
        obtain ⟨u₁, hu₁_deg1⟩ := hdeg1
        obtain ⟨u₀, hu₁_N⟩ := Set.ncard_eq_one.mp hu₁_deg1
        have hadj_10 : H.Adj u₁ u₀ := by
          have : u₀ ∈ H.neighborSet u₁ := by rw [hu₁_N]; exact Set.mem_singleton u₀
          exact this
        have hadj_01 : H.Adj u₀ u₁ := hadj_10.symm
        have hu01_ne : u₀ ≠ u₁ := hadj_01.ne
        have honly_u₀ : ∀ w : W, H.Adj w u₁ → w = u₀ := by
          intro w hw
          have : w ∈ H.neighborSet u₁ := hw.symm
          rw [hu₁_N, Set.mem_singleton_iff] at this
          exact this
        let W' := {w : W // w ≠ u₁}
        let H' : SimpleGraph W' := H.induce {w : W | w ≠ u₁}
        let u₀' : W' := ⟨u₀, hu01_ne⟩
        have hdeg_u₀' : (H'.neighborSet u₀').ncard + 1 = (H.neighborSet u₀).ncard := by
          have himg : Subtype.val '' (H'.neighborSet u₀') = H.neighborSet u₀ \ {u₁} := by
            ext x
            simp only [Set.mem_image, mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨y, hy, rfl⟩
              exact ⟨hy, y.2⟩
            · rintro ⟨hx, hxu₁⟩
              exact ⟨⟨x, hxu₁⟩, hx, rfl⟩
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
          exact Set.ncard_sdiff_singleton_add_one hadj_01
        have hdeg_other : ∀ w : W', w ≠ u₀' →
            (H'.neighborSet w).ncard = (H.neighborSet w.1).ncard := by
          intro w hw_ne
          have himg : Subtype.val '' (H'.neighborSet w) = H.neighborSet w.1 := by
            ext x
            simp only [Set.mem_image, mem_neighborSet]
            constructor
            · rintro ⟨y, hy, rfl⟩
              exact hy
            · intro hwx
              have hxu₁ : x ≠ u₁ := fun hEq ↦ hw_ne (Subtype.ext (honly_u₀ w.1 (hEq ▸ hwx)))
              exact ⟨⟨x, hxu₁⟩, hwx, rfl⟩
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
        have heven_H' : Finset.univ.filter (fun w : W' ↦ Even (H'.neighborSet w).ncard) = {u₀'} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hw0 : w = u₀'
          · subst hw0
            obtain ⟨m, hm⟩ := hall_odd u₀
            exact iff_of_true ⟨m, by omega⟩ rfl
          · rw [hdeg_other w hw0]
            simp [hw0, Nat.not_even_iff_odd.mpr (hall_odd w.1)]
        have hodd_H'_iff : ∀ w : W', Odd (H'.neighborSet w).ncard ↔ w ≠ u₀' := by
          intro w
          rw [← Nat.not_even_iff_odd]
          have : Even (H'.neighborSet w).ncard ↔ w ∈ ({u₀'} : Finset W') := by
            rw [← heven_H']; simp
          simpa using this.not
        have hedge_H' : H'.edgeSet.ncard + 1 ≤ H.edgeSet.ncard := by
          let f : Sym2 W' → Sym2 W := Sym2.map Subtype.val
          have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
          have hsub : f '' H'.edgeSet ⊆ H.edgeSet \ {s(u₀, u₁)} := by
            rintro _ ⟨e, he, rfl⟩
            induction e with
            | h x y =>
              refine ⟨he, fun hEq ↦ ?_⟩
              rcases Sym2.eq_iff.mp hEq with ⟨_, hy⟩ | ⟨hx, _⟩
              · exact y.2 hy
              · exact x.2 hx
          have hle := Set.ncard_le_ncard hsub
          rw [Set.ncard_image_of_injective _ hf_inj] at hle
          have hsdiff := Set.ncard_sdiff_singleton_add_one (a := s(u₀, u₁)) (s := H.edgeSet) hadj_01
          omega
        have hM' : 2 * H'.edgeSet.ncard +
            (Finset.univ.filter (fun w : W' ↦ Even (H'.neighborSet w).ncard)).card < M := by
          rw [heven_H', Finset.card_singleton]
          change _ at heven0
          omega
        obtain ⟨k', P', hdisj', hsup', hodd', hinj', hsurj'⟩ :=
          ih _ hM' W' H' (by rw [heven_H']; simp) le_rfl
        let φ : H' →g H := ⟨Subtype.val, fun h ↦ h⟩
        have hφ : ∀ z : W', φ z = z.1 := fun _ ↦ rfl
        let P : Fin (k' + 1) → SimplePath H :=
          Fin.cons (SimplePath.ofAdj hadj_01) (fun i ↦ (P' i).map φ Subtype.val_injective)
        refine ⟨k' + 1, P, ?_, ?_, fun _ ↦ hall_odd _, ?_, ?_⟩
        · intro i₁ i₂ hne
          rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨j₁, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨j₂, rfl⟩
          · exact False.elim (hne rfl)
          · rw [disjoint_iff_inf_le]
            intro x y ⟨h1, h2⟩
            simp only [P, Fin.cons_zero, Fin.cons_succ] at h1 h2
            rw [SimplePath.ofAdj_graph_adj] at h1
            rw [SimplePath.map_graph_adj] at h2
            rcases h2 with ⟨a₂, b₂, _, rfl, rfl⟩
            rcases Sym2.eq_iff.mp h1 with ⟨_, hy⟩ | ⟨hx, _⟩
            · exact b₂.2 hy
            · exact a₂.2 hx
          · rw [disjoint_iff_inf_le]
            intro x y ⟨h1, h2⟩
            simp only [P, Fin.cons_zero, Fin.cons_succ] at h1 h2
            rw [SimplePath.map_graph_adj] at h1
            rw [SimplePath.ofAdj_graph_adj] at h2
            rcases h1 with ⟨a₁, b₁, _, rfl, rfl⟩
            rcases Sym2.eq_iff.mp h2 with ⟨_, hy⟩ | ⟨hx, _⟩
            · exact b₁.2 hy
            · exact a₁.2 hx
          · simp only [P, Fin.cons_succ]
            rw [disjoint_iff_inf_le]
            intro x y ⟨h1, h2⟩
            rw [SimplePath.map_graph_adj] at h1 h2
            rcases h1 with ⟨a₁, b₁, ha₁, rfl, rfl⟩
            rcases h2 with ⟨a₂, b₂, ha₂, hxa, hyb⟩
            have ha_eq : a₂ = a₁ := Subtype.val_injective hxa
            have hb_eq : b₂ = b₁ := Subtype.val_injective hyb
            subst ha_eq; subst hb_eq
            exact disjoint_iff_inf_le.mp (hdisj' (fun h ↦ hne (congrArg Fin.succ h))) ⟨ha₁, ha₂⟩
        · ext x y
          rw [iSup_adj]
          constructor
          · rintro ⟨i, hi⟩
            exact (P i).graph_le hi
          · intro hxy
            by_cases hpair : s(x, y) = s(u₀, u₁)
            · refine ⟨0, ?_⟩
              simp [P, SimplePath.ofAdj_graph_adj, hpair]
            · have hxu₁ : x ≠ u₁ := by
                intro hEq; subst hEq
                have hy0 : y = u₀ := honly_u₀ y hxy.symm
                subst hy0
                exact hpair Sym2.eq_swap
              have hyu₁ : y ≠ u₁ := by
                intro hEq; subst hEq
                have hx0 : x = u₀ := honly_u₀ x hxy
                subst hx0
                exact hpair rfl
              have hH'_xy : H'.Adj ⟨x, hxu₁⟩ ⟨y, hyu₁⟩ := hxy
              rw [← hsup', iSup_adj] at hH'_xy
              obtain ⟨j, hj⟩ := hH'_xy
              refine ⟨j.succ, ?_⟩
              simp only [P, Fin.cons_succ, SimplePath.map_graph_adj]
              exact ⟨⟨x, hxu₁⟩, ⟨y, hyu₁⟩, hj, rfl, rfl⟩
        · have hnot_01 : ∀ (j : Fin k') (side : Bool),
              let w := if side then (P' j).v else (P' j).u
              w.1 ≠ u₀ ∧ w.1 ≠ u₁ := by
            intro j side
            have hw_ne0' : (if side then (P' j).v else (P' j).u) ≠ u₀' :=
              (hodd_H'_iff _).mp (hodd' (j, side))
            exact ⟨fun hEq ↦ hw_ne0' (Subtype.ext hEq), (if side then (P' j).v else (P' j).u).2⟩
          rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ hEq
          rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨j₁, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨j₂, rfl⟩
          · cases s₁ <;> cases s₂
            · rfl
            · simp only [P, Fin.cons_zero, SimplePath.ofAdj_u, SimplePath.ofAdj_v] at hEq
              exact False.elim (hu01_ne hEq)
            · simp only [P, Fin.cons_zero, SimplePath.ofAdj_u, SimplePath.ofAdj_v] at hEq
              exact False.elim (hu01_ne hEq.symm)
            · rfl
          · exfalso
            have h2 := hnot_01 j₂ s₂
            cases s₁ <;> cases s₂ <;>
              simp only [P, hφ, Fin.cons_zero, Fin.cons_succ, SimplePath.ofAdj_u,
                SimplePath.ofAdj_v, SimplePath.map_u, SimplePath.map_v] at hEq h2
            · exact h2.1 hEq.symm
            · exact h2.1 hEq.symm
            · exact h2.2 hEq.symm
            · exact h2.2 hEq.symm
          · exfalso
            have h1 := hnot_01 j₁ s₁
            cases s₁ <;> cases s₂ <;>
              simp only [P, hφ, Fin.cons_zero, Fin.cons_succ, SimplePath.ofAdj_u,
                SimplePath.ofAdj_v, SimplePath.map_u, SimplePath.map_v] at hEq h1
            · exact h1.1 hEq
            · exact h1.2 hEq
            · exact h1.1 hEq
            · exact h1.2 hEq
          · have hc' : (j₁, s₁) = (j₂, s₂) := by
              apply hinj'
              apply Subtype.ext
              cases s₁ <;> cases s₂ <;> simpa [P, hφ] using hEq
            cases hc'
            rfl
        · intro w _
          by_cases hwu₀ : w = u₀
          · subst hwu₀; exact ⟨(0, false), by simp [P]⟩
          · by_cases hwu₁ : w = u₁
            · subst hwu₁; exact ⟨(0, true), by simp [P]⟩
            · obtain ⟨⟨j, side⟩, hj⟩ := hsurj' ⟨w, hwu₁⟩
                ((hodd_H'_iff ⟨w, hwu₁⟩).mpr (fun hEq ↦ hwu₀ (congrArg Subtype.val hEq)))
              refine ⟨(j.succ, side), ?_⟩
              cases side <;> simpa [P, hφ] using congrArg Subtype.val hj
      · -- Subcase 2b: Minimum degree `≥ 3` (`∀ w : W, 3 ≤ (H.neighborSet w).ncard`)!
        push Not at hdeg1
        have hmin3 : ∀ w : W, 3 ≤ (H.neighborSet w).ncard := by
          intro w
          obtain ⟨m, hm⟩ := hall_odd w
          have hne1 := hdeg1 w
          omega
        obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero hm0
        obtain ⟨u₀, u₁, hadj_01⟩ : ∃ u₀ u₁ : W, H.Adj u₀ u₁ := by
          induction e₀ with
          | h x y => exact ⟨x, y, he₀⟩
        have hu01_ne : u₀ ≠ u₁ := hadj_01.ne
        have hu₁_3 : 3 ≤ (H.neighborSet u₁).ncard := hmin3 u₁
        have hu₁_diff_pos : 1 ≤ (H.neighborSet u₁ \ {u₀}).ncard := by
          have := Set.ncard_sdiff_singleton_add_one (a := u₀) (s := H.neighborSet u₁) hadj_01.symm
          omega
        obtain ⟨u₂, hu₂_mem⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (H.neighborSet u₁ \ {u₀}).ncard ≠ 0)
        rcases hu₂_mem with ⟨hadj_12, hu₂_ne0'⟩
        have hu₂_ne0 : u₂ ≠ u₀ := Set.mem_singleton_iff.not.mp hu₂_ne0'
        have hu12_ne : u₁ ≠ u₂ := hadj_12.ne
        -- Build `H_full : SimpleGraph (Option W)` (`H` on `some '' univ` plus leaf `(some u₀, none)`).
        let H_full : SimpleGraph (Option W) := addLeafGraph H u₀
        have hadj_full_10 : H_full.Adj (some u₁) (some u₀) :=
          Or.inl ⟨u₁, u₀, rfl, rfl, hadj_01.symm⟩
        let H_s1 := H_full \ SimpleGraph.fromEdgeSet {s(some u₁, some u₀)}
        have hadj_s1_21 : H_s1.Adj (some u₂) (some u₁) := by
          refine ⟨Or.inl ⟨u₂, u₁, rfl, rfl, hadj_12.symm⟩, ?_⟩
          rintro ⟨heq, _⟩
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hu01_ne (Option.some.inj h2).symm
          · exact hu₂_ne0 (Option.some.inj h1)
        let H_mod := H_s1 \ SimpleGraph.fromEdgeSet {s(some u₂, some u₁)}
        -- Compute edge count of `H_full`, `H_s1`, `H_mod`.
        have hedge_full : H_full.edgeSet.ncard = H.edgeSet.ncard + 1 := by
          let f : Sym2 W → Sym2 (Option W) := Sym2.map some
          have hf_inj : Function.Injective f := Sym2.map.injective (Option.some_injective W)
          have heq_set : H_full.edgeSet = insert s(some u₀, none) (f '' H.edgeSet) := by
            ext e
            induction e with
            | h x y =>
              simp only [mem_edgeSet, Set.mem_insert_iff, Set.mem_image]
              constructor
              · rintro (⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact Or.inr ⟨s(a, b), hab, rfl⟩
                · exact Or.inl rfl
                · exact Or.inl Sym2.eq_swap
              · rintro (heq | ⟨e₀, he₀', hmap⟩)
                · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                · induction e₀ with
                  | h a b =>
                    rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inl ⟨a, b, rfl, rfl, he₀'⟩
                    · exact Or.inl ⟨b, a, rfl, rfl, he₀'.symm⟩
          have hnot_mem : s(some u₀, none) ∉ f '' H.edgeSet := by
            rintro ⟨e₀, _, hmap⟩
            induction e₀ with
            | h a b =>
              rcases Sym2.eq_iff.mp hmap with ⟨_, h2⟩ | ⟨h1, _⟩
              · simp at h2
              · simp at h1
          rw [heq_set, Set.ncard_insert_of_notMem hnot_mem, Set.ncard_image_of_injective _ hf_inj]
        have hedge_s1 : H_s1.edgeSet.ncard + 1 = H_full.edgeSet.ncard :=
          single_edge_sdiff_edgeSet_ncard hadj_full_10
        have hedge_mod : H_mod.edgeSet.ncard + 1 = H_s1.edgeSet.ncard :=
          single_edge_sdiff_edgeSet_ncard hadj_s1_21
        -- Compute neighborSet cardinalities in `H_full`, then `H_s1`, then `H_mod`!
        have hN_full_none : H_full.neighborSet none = {some u₀} := by
          ext x
          simp only [mem_neighborSet, H_full, Set.mem_singleton_iff]
          constructor
          · rintro (⟨a, b, hx, _, _⟩ | ⟨hx, _⟩ | ⟨_, rfl⟩)
            · simp at hx
            · simp at hx
            · rfl
          · rintro rfl
            exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        have hN_full_u₀ : H_full.neighborSet (some u₀) = insert none (some '' H.neighborSet u₀) := by
          ext x
          simp only [mem_neighborSet, H_full, Set.mem_insert_iff, Set.mem_image]
          constructor
          · rintro (⟨a, b, hxa, rfl, hab⟩ | ⟨_, rfl⟩ | ⟨hx, _⟩)
            · cases hxa; exact Or.inr ⟨b, hab, rfl⟩
            · exact Or.inl rfl
            · simp at hx
          · rintro (rfl | ⟨b, hab, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl ⟨u₀, b, rfl, rfl, hab⟩
        have hN_full_other : ∀ w : W, w ≠ u₀ →
            H_full.neighborSet (some w) = some '' H.neighborSet w := by
          intro w hw0
          ext x
          simp only [mem_neighborSet, H_full, Set.mem_image]
          constructor
          · rintro (⟨a, b, hxa, rfl, hab⟩ | ⟨hx, _⟩ | ⟨hx, _⟩)
            · cases hxa; exact ⟨b, hab, rfl⟩
            · exact False.elim (hw0 (Option.some.inj hx))
            · simp at hx
          · rintro ⟨b, hab, rfl⟩
            exact Or.inl ⟨w, b, rfl, rfl, hab⟩
        obtain ⟨hN_s1_1, hN_s1_0, hN_s1_rest⟩ :=
          single_edge_sdiff_neighborSet H_full (some u₁) (some u₀)
        obtain ⟨hN_mod_2, hN_mod_1, hN_mod_rest⟩ :=
          single_edge_sdiff_neighborSet H_s1 (some u₂) (some u₁)
        have hmod_even_u₂ : Even (H_mod.neighborSet (some u₂)).ncard := by
          have hs1_u₂ : H_s1.neighborSet (some u₂) = H_full.neighborSet (some u₂) :=
            hN_s1_rest (some u₂) (by simp [hu12_ne.symm]) (by simp [hu₂_ne0])
          have h1 : (H_mod.neighborSet (some u₂)).ncard + 1 = (H_s1.neighborSet (some u₂)).ncard := by
            rw [hN_mod_2]
            exact Set.ncard_sdiff_singleton_add_one hadj_s1_21
          rw [hs1_u₂, hN_full_other u₂ hu₂_ne0,
            Set.ncard_image_of_injective _ (Option.some_injective W)] at h1
          obtain ⟨m, hm⟩ := hall_odd u₂
          exact ⟨m, by omega⟩
        have hmod_odd_other : ∀ x : Option W, x ≠ some u₂ → Odd (H_mod.neighborSet x).ncard := by
          rintro (_ | w) hne₂
          · -- `x = none`: degree 1 in `H_full`, `H_s1`, `H_mod`!
            have h1 : H_mod.neighborSet none = H_s1.neighborSet none :=
              hN_mod_rest none (by simp) (by simp)
            have h2 : H_s1.neighborSet none = H_full.neighborSet none :=
              hN_s1_rest none (by simp) (by simp)
            rw [h1, h2, hN_full_none, Set.ncard_singleton]
            exact ⟨0, rfl⟩
          · by_cases hw0 : w = u₀
            · -- `w = u₀`: gained `none`, lost `some u₁`, unchanged in `H_mod`!
              subst w
              have h1 : H_mod.neighborSet (some u₀) = H_s1.neighborSet (some u₀) :=
                hN_mod_rest (some u₀) (by simp [hu₂_ne0.symm]) (by simp [hu01_ne])
              have h2 : (H_s1.neighborSet (some u₀)).ncard + 1 =
                  (H_full.neighborSet (some u₀)).ncard := by
                rw [hN_s1_0]
                exact Set.ncard_sdiff_singleton_add_one hadj_full_10.symm
              have h3 : (H_full.neighborSet (some u₀)).ncard = (H.neighborSet u₀).ncard + 1 := by
                rw [hN_full_u₀, Set.ncard_insert_of_notMem (by simp),
                  Set.ncard_image_of_injective _ (Option.some_injective W)]
              rw [h1]
              obtain ⟨m, hm⟩ := hall_odd u₀
              exact ⟨m, by omega⟩
            · by_cases hw1 : w = u₁
              · -- `w = u₁`: lost `some u₀` and `some u₂` (`- 2`, since `deg ≥ 3`)!
                subst w
                have hs1_dec : (H_s1.neighborSet (some u₁)).ncard + 1 =
                    (H_full.neighborSet (some u₁)).ncard := by
                  rw [hN_s1_1]
                  exact Set.ncard_sdiff_singleton_add_one hadj_full_10
                have hmod_dec : (H_mod.neighborSet (some u₁)).ncard + 1 =
                    (H_s1.neighborSet (some u₁)).ncard := by
                  rw [hN_mod_1]
                  exact Set.ncard_sdiff_singleton_add_one hadj_s1_21.symm
                rw [hN_full_other u₁ hu01_ne.symm,
                  Set.ncard_image_of_injective _ (Option.some_injective W)] at hs1_dec
                obtain ⟨m, hm⟩ := hall_odd u₁
                have h3 := hu₁_3
                exact ⟨m - 1, by omega⟩
              · -- `w ∉ {u₀, u₁, u₂}`: unchanged!
                have hw2 : w ≠ u₂ := fun hEq ↦ hne₂ (congrArg some hEq)
                have h1 : H_mod.neighborSet (some w) = H_s1.neighborSet (some w) :=
                  hN_mod_rest (some w) (by simp [hw2]) (by simp [hw1])
                have h2 : H_s1.neighborSet (some w) = H_full.neighborSet (some w) :=
                  hN_s1_rest (some w) (by simp [hw1]) (by simp [hw0])
                rw [h1, h2, hN_full_other w hw0,
                  Set.ncard_image_of_injective _ (Option.some_injective W)]
                exact hall_odd w
        have heven_mod :
            Finset.univ.filter (fun x : Option W ↦ Even (H_mod.neighborSet x).ncard) =
            {some u₂} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hx2 : x = some u₂
          · subst hx2; simp [hmod_even_u₂]
          · simp [hx2, Nat.not_even_iff_odd.mpr (hmod_odd_other x hx2)]
        have hodd_mod_iff : ∀ x : Option W, Odd (H_mod.neighborSet x).ncard ↔ x ≠ some u₂ := by
          intro x
          rw [← Nat.not_even_iff_odd]
          have : Even (H_mod.neighborSet x).ncard ↔ x ∈ ({some u₂} : Finset (Option W)) := by
            rw [← heven_mod]; simp
          simpa using this.not
        have hm_ge2 : 2 ≤ H.edgeSet.ncard := by
          have hsdiff1 := Set.ncard_sdiff_singleton_add_one (a := s(u₀, u₁)) (s := H.edgeSet) hadj_01
          have hmem2 : s(u₁, u₂) ∈ H.edgeSet \ {s(u₀, u₁)} := by
            refine ⟨hadj_12, fun hEq ↦ ?_⟩
            rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu01_ne h1.symm
            · exact hu₂_ne0 h2
          have hpos2 : 1 ≤ (H.edgeSet \ {s(u₀, u₁)}).ncard :=
            Nat.pos_of_ne_zero (fun h0 ↦
              ((Set.ncard_eq_zero (hs := Set.toFinite _)).mp h0).subset hmem2)
          omega
        have hM_mod : 2 * H_mod.edgeSet.ncard +
            (Finset.univ.filter (fun x : Option W ↦ Even (H_mod.neighborSet x).ncard)).card < M := by
          rw [heven_mod, Finset.card_singleton]
          change _ at heven0
          omega
        -- Apply IH to `H_mod`, then two calls to `simultaneous_switch_absorb`!
        obtain ⟨k, P_mod, hdisj_m, hsup_m, hodd_m, hinj_m, hsurj_m⟩ :=
          ih _ hM_mod (Option W) H_mod (by rw [heven_mod]; simp) le_rfl
        obtain ⟨P_1, hdisj_1, hsup_1, hnot_u₁, hinj_1, hsurj_1⟩ :=
          simultaneous_switch_absorb hadj_s1_21 P_mod hdisj_m hsup_m
            (fun c ↦ (hodd_mod_iff _).mp (hodd_m c))
            hinj_m
            (fun x hx2 ↦ hsurj_m x ((hodd_mod_iff x).mpr hx2))
        obtain ⟨P_2, hdisj_2, hsup_2, hnot_u₀, hinj_2, hsurj_2⟩ :=
          simultaneous_switch_absorb hadj_full_10 P_1 hdisj_1 hsup_1 hnot_u₁ hinj_1 hsurj_1
        -- Now `P_2 : Fin k → SimplePath H_full` covers `H_full`, with endpoints `univ \ {some u₀}`.
        -- Trim the unique degree-1 leaf `none`!
        obtain ⟨⟨i_star, sd_star⟩, hnone_end⟩ := hsurj_2 none (by simp)
        have hnone_on_istar : none ∈ (P_2 i_star).walk.support := by
          cases sd_star
          · have : (P_2 i_star).u = none := hnone_end
            rw [← this]; exact Walk.start_mem_support _
          · have : (P_2 i_star).v = none := hnone_end
            rw [← this]; exact Walk.end_mem_support _
        -- Notice `P_2 i_star` uses the unique edge `s(some u₀, none)` of `H_full` touching `none`!
        have hadj_istar_none : (P_2 i_star).graph.Adj (some u₀) none := by
          rcases h_sup : (P_2 i_star).walk.support with _ | ⟨x, _ | ⟨y, rest⟩⟩
          · exact False.elim (Walk.support_ne_nil _ h_sup)
          · have hlen := Walk.length_support (P_2 i_star).walk
            have hp_pos := (P_2 i_star).length_pos
            rw [h_sup] at hlen
            simp only [List.length_singleton] at hlen
            omega
          · cases sd_star
            · have hx_none : x = none := by
                have hh : (P_2 i_star).walk.support.head? = some none := by
                  rw [List.head?_eq_some_head (Walk.support_ne_nil _), Walk.head_support]
                  exact congrArg some hnone_end
                rw [h_sup, List.head?_cons] at hh
                exact Option.some.inj hh
              subst hx_none
              have hch := (P_2 i_star).support_isChain
              rw [h_sup, List.isChain_cons_cons] at hch
              have hy_u₀ : y = some u₀ := by
                have : y ∈ H_full.neighborSet none := hch.1
                rwa [hN_full_none, Set.mem_singleton_iff] at this
              subst hy_u₀
              rw [simplePath_graph_adj_iff_memConsecSym, h_sup]
              exact Or.inl Sym2.eq_swap
            · have hrev_u : (P_2 i_star).reverse.u = none := hnone_end
              rcases h_rev : (P_2 i_star).reverse.walk.support with _ | ⟨rx, _ | ⟨ry, rrest⟩⟩
              · exact False.elim (Walk.support_ne_nil _ h_rev)
              · have hlen := Walk.length_support (P_2 i_star).reverse.walk
                have hp_pos := (P_2 i_star).reverse.length_pos
                rw [h_rev] at hlen
                simp only [List.length_singleton] at hlen
                omega
              · have hrx_none : rx = none := by
                  have hh : (P_2 i_star).reverse.walk.support.head? = some none := by
                    rw [List.head?_eq_some_head (Walk.support_ne_nil _), Walk.head_support, hrev_u]
                  rw [h_rev, List.head?_cons] at hh
                  exact Option.some.inj hh
                subst hrx_none
                have hch := (P_2 i_star).reverse.support_isChain
                rw [h_rev, List.isChain_cons_cons] at hch
                have hry_u₀ : ry = some u₀ := by
                  have : ry ∈ H_full.neighborSet none := hch.1
                  rwa [hN_full_none, Set.mem_singleton_iff] at this
                subst hry_u₀
                rw [← SimplePath.reverse_graph, simplePath_graph_adj_iff_memConsecSym, h_rev]
                exact Or.inl Sym2.eq_swap
        -- Every `i ≠ i_star` does NOT contain `none`!
        have hnot_none_other : ∀ i : Fin k, i ≠ i_star → none ∉ (P_2 i).walk.support := by
          intro i hne hmem
          obtain ⟨y, hadj_i⟩ : ∃ y, (P_2 i).graph.Adj y none := by
            obtain ⟨L, R, heq⟩ := List.append_of_mem hmem
            rcases L with _ | ⟨lx, lrest⟩
            · rcases R with _ | ⟨ry, rrest⟩
              · have hlen := Walk.length_support (P_2 i).walk
                have hp_pos := (P_2 i).length_pos
                rw [heq] at hlen
                simp only [List.nil_append, List.length_singleton] at hlen
                omega
              · refine ⟨ry, ?_⟩
                rw [simplePath_graph_adj_iff_memConsecSym, heq]
                exact Or.inl Sym2.eq_swap
            · refine ⟨(lx :: lrest).getLast (by simp), ?_⟩
              rw [simplePath_graph_adj_iff_memConsecSym, heq, memConsecSym_append_cons,
                memConsecSym_snoc _ (by simp)]
              exact Or.inl (Or.inr rfl)
          have hy_u₀ : y = some u₀ := by
            have : y ∈ H_full.neighborSet none := ((P_2 i).graph_le hadj_i).symm
            rwa [hN_full_none, Set.mem_singleton_iff] at this
          subst hy_u₀
          exact disjoint_iff_inf_le.mp (hdisj_2 hne) ⟨hadj_i, hadj_istar_none⟩
        have htrim_istar : ∃ l_trim : List (Option W),
            2 ≤ l_trim.length ∧ l_trim.Nodup ∧ none ∉ l_trim ∧
            l_trim.IsChain (fun x y ↦ H_full.Adj x y) ∧
            (∀ hne : l_trim ≠ [],
              (if sd_star then l_trim.getLast hne else l_trim.head hne) = some u₀ ∧
              (if sd_star then l_trim.head hne else l_trim.getLast hne) =
                (if sd_star then (P_2 i_star).u else (P_2 i_star).v)) ∧
            (∀ a b : W, memConsecSym l_trim s(some a, some b) ↔
              (P_2 i_star).graph.Adj (some a) (some b)) := by
          cases sd_star
          · rcases h_sup : (P_2 i_star).walk.support with _ | ⟨x, _ | ⟨y, rest⟩⟩
            · exact False.elim (Walk.support_ne_nil _ h_sup)
            · have hlen := Walk.length_support (P_2 i_star).walk
              have hp_pos := (P_2 i_star).length_pos
              rw [h_sup] at hlen
              simp only [List.length_singleton] at hlen
              omega
            · have hx_none : x = none := by
                have hh : (P_2 i_star).walk.support.head? = some none := by
                  rw [List.head?_eq_some_head (Walk.support_ne_nil _), Walk.head_support]
                  exact congrArg some hnone_end
                rw [h_sup, List.head?_cons] at hh
                exact Option.some.inj hh
              subst hx_none
              have hch := (P_2 i_star).support_isChain
              rw [h_sup, List.isChain_cons_cons] at hch
              have hy_u₀ : y = some u₀ := by
                have : y ∈ H_full.neighborSet none := hch.1
                rwa [hN_full_none, Set.mem_singleton_iff] at this
              subst hy_u₀
              have hnd := (P_2 i_star).isPath.support_nodup
              rw [h_sup, List.nodup_cons] at hnd
              have hrest_ne : rest ≠ [] := by
                intro hnil
                have hv_u₀ : (P_2 i_star).v = some u₀ := by
                  have hl : (P_2 i_star).walk.support.getLast? = some (P_2 i_star).v := by
                    rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]
                  rw [h_sup, hnil] at hl
                  exact (Option.some.inj hl).symm
                exact hnot_u₀ (i_star, true) hv_u₀
              refine ⟨some u₀ :: rest, ?_, hnd.2, hnd.1, hch.2, ?_, ?_⟩
              · have := List.length_pos_iff_ne_nil.mpr hrest_ne
                simp; omega
              · intro hne
                refine ⟨rfl, ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hl : (P_2 i_star).walk.support.getLast? = some (P_2 i_star).v := by
                  rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]
                rw [h_sup, List.getLast?_eq_some_getLast (by simp),
                  List.getLast_cons hne] at hl
                exact Option.some.inj hl
              · intro a b
                rw [simplePath_graph_adj_iff_memConsecSym, h_sup, memConsecSym]
                have hne_pair : s(some a, some b) ≠ s(none, some u₀) := by
                  intro hEq
                  rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · simp at h1
                  · simp at h2
                simp [hne_pair]
          · rcases h_rev : (P_2 i_star).reverse.walk.support with _ | ⟨rx, _ | ⟨ry, rrest⟩⟩
            · exact False.elim (Walk.support_ne_nil _ h_rev)
            · have hlen := Walk.length_support (P_2 i_star).reverse.walk
              have hp_pos := (P_2 i_star).reverse.length_pos
              rw [h_rev] at hlen
              simp only [List.length_singleton] at hlen
              omega
            · have hrx_none : rx = none := by
                have hh : (P_2 i_star).reverse.walk.support.head? = some none := by
                  rw [List.head?_eq_some_head (Walk.support_ne_nil _), Walk.head_support]
                  exact congrArg some hnone_end
                rw [h_rev, List.head?_cons] at hh
                exact Option.some.inj hh
              subst hrx_none
              have hch := (P_2 i_star).reverse.support_isChain
              rw [h_rev, List.isChain_cons_cons] at hch
              have hry_u₀ : ry = some u₀ := by
                have : ry ∈ H_full.neighborSet none := hch.1
                rwa [hN_full_none, Set.mem_singleton_iff] at this
              subst hry_u₀
              have hnd := (P_2 i_star).reverse.isPath.support_nodup
              rw [h_rev, List.nodup_cons] at hnd
              have hrrest_ne : rrest ≠ [] := by
                intro hnil
                have hu_u₀ : (P_2 i_star).u = some u₀ := by
                  have hl : (P_2 i_star).reverse.walk.support.getLast? =
                      some (P_2 i_star).reverse.v := by
                    rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]
                  rw [h_rev, hnil] at hl
                  exact (Option.some.inj hl).symm
                exact hnot_u₀ (i_star, false) hu_u₀
              let l_trim := (some u₀ :: rrest).reverse
              refine ⟨l_trim, ?_, List.nodup_reverse.mpr hnd.2, ?_,
                isChain_adj_reverse hch.2, ?_, ?_⟩
              · have := List.length_pos_iff_ne_nil.mpr hrrest_ne
                simp [l_trim]; omega
              · intro hm
                exact hnd.1 (List.mem_reverse.mp hm)
              · intro hne
                simp only [↓reduceIte, l_trim, List.getLast_reverse, List.head_cons, true_and]
                rw [List.head_reverse]
                have hl : (P_2 i_star).reverse.walk.support.getLast? =
                    some (P_2 i_star).reverse.v := by
                  rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]
                rw [h_rev, List.getLast?_eq_some_getLast (by simp),
                  List.getLast_cons (by simp)] at hl
                exact Option.some.inj hl
              · intro a b
                rw [← SimplePath.reverse_graph, simplePath_graph_adj_iff_memConsecSym, h_rev,
                  memConsecSym, memConsecSym_reverse]
                have hne_pair : s(some a, some b) ≠ s(none, some u₀) := by
                  intro hEq
                  rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · simp at h1
                  · simp at h2
                simp [hne_pair]
        obtain ⟨l_trim, htrim_len, htrim_nd, htrim_none, htrim_ch, htrim_ends, htrim_edges⟩ :=
          htrim_istar
        let P_fin : Fin k → SimplePath H := fun i ↦
          if hi : i = i_star then
            projLeafPath l_trim htrim_len htrim_nd htrim_none htrim_ch
          else
            projLeafPath (P_2 i).walk.support
              (by
                have hlen := Walk.length_support (P_2 i).walk
                have hp := (P_2 i).length_pos
                omega)
              (P_2 i).isPath.support_nodup
              (hnot_none_other i hi)
              (P_2 i).support_isChain
        have hP_fin_adj : ∀ (i : Fin k) (a b : W),
            (P_fin i).graph.Adj a b ↔ (P_2 i).graph.Adj (some a) (some b) := by
          intro i a b
          rw [simplePath_graph_adj_iff_memConsecSym]
          dsimp [P_fin]
          by_cases hi : i = i_star
          · subst hi
            rw [dif_pos rfl, projLeafPath_support,
              ← memConsecSym_map_inj (Option.some_injective W),
              map_some_unoptionList]
            exact htrim_edges a b
          · rw [dif_neg hi, projLeafPath_support,
              ← memConsecSym_map_inj (Option.some_injective W),
              map_some_unoptionList, ← simplePath_graph_adj_iff_memConsecSym]
        have hP_fin_end : ∀ c : Fin k × Bool,
            some (if c.2 then (P_fin c.1).v else (P_fin c.1).u) =
              if c = (i_star, sd_star) then some u₀
              else (if c.2 then (P_2 c.1).v else (P_2 c.1).u) := by
          rintro ⟨i, side⟩
          by_cases hi : i = i_star
          · subst hi
            have htrim_ne : l_trim ≠ [] := by intro hn; simp [hn] at htrim_len
            have hlw_ne : unoptionList l_trim htrim_none ≠ [] := by
              intro hn
              have := map_some_unoptionList l_trim htrim_none
              rw [hn] at this
              exact htrim_ne this.symm
            have hhead_eq : some ((unoptionList l_trim htrim_none).head hlw_ne) =
                l_trim.head htrim_ne := by
              have h1 : ((unoptionList l_trim htrim_none).map some).head? = l_trim.head? :=
                congrArg List.head? (map_some_unoptionList l_trim htrim_none)
              rw [List.head?_map, List.head?_eq_some_head hlw_ne,
                List.head?_eq_some_head htrim_ne] at h1
              exact Option.some.inj h1
            have hlast_eq : some ((unoptionList l_trim htrim_none).getLast hlw_ne) =
                l_trim.getLast htrim_ne := by
              have h1 : ((unoptionList l_trim htrim_none).map some).getLast? = l_trim.getLast? :=
                congrArg List.getLast? (map_some_unoptionList l_trim htrim_none)
              rw [List.getLast?_map, List.getLast?_eq_some_getLast hlw_ne,
                List.getLast?_eq_some_getLast htrim_ne] at h1
              exact Option.some.inj h1
            have ⟨he1, he2⟩ := htrim_ends htrim_ne
            dsimp [P_fin]
            rw [dif_pos rfl, projLeafPath_u _ _ _ _ _ hlw_ne, projLeafPath_v _ _ _ _ _ hlw_ne]
            cases side <;> cases sd_star
            · simpa [hhead_eq] using he1
            · simpa [hhead_eq] using he2
            · simpa [hlast_eq] using he2
            · simpa [hlast_eq] using he1
          · have hne_c : (i, side) ≠ (i_star, sd_star) := fun hEq ↦ hi (congrArg Prod.fst hEq)
            have hnone_i := hnot_none_other i hi
            have hsup_ne : (P_2 i).walk.support ≠ [] := Walk.support_ne_nil _
            have hlw_ne : unoptionList (P_2 i).walk.support hnone_i ≠ [] := by
              intro hn
              have := map_some_unoptionList (P_2 i).walk.support hnone_i
              rw [hn] at this
              exact hsup_ne this.symm
            dsimp [P_fin]
            rw [dif_neg hi, if_neg hne_c,
              projLeafPath_u _ _ _ _ _ hlw_ne, projLeafPath_v _ _ _ _ _ hlw_ne]
            cases side
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have h1 : ((unoptionList (P_2 i).walk.support hnone_i).map some).head? =
                  (P_2 i).walk.support.head? :=
                congrArg List.head? (map_some_unoptionList _ hnone_i)
              rw [List.head?_map, List.head?_eq_some_head hlw_ne,
                List.head?_eq_some_head hsup_ne, Walk.head_support] at h1
              exact Option.some.inj h1
            · simp only [↓reduceIte]
              have h1 : ((unoptionList (P_2 i).walk.support hnone_i).map some).getLast? =
                  (P_2 i).walk.support.getLast? :=
                congrArg List.getLast? (map_some_unoptionList _ hnone_i)
              rw [List.getLast?_map, List.getLast?_eq_some_getLast hlw_ne,
                List.getLast?_eq_some_getLast hsup_ne, Walk.getLast_support] at h1
              exact Option.some.inj h1
        refine ⟨k, P_fin, ?_, ?_, fun _ ↦ hall_odd _, ?_, ?_⟩
        · intro i₁ i₂ hne
          rw [disjoint_iff_inf_le]
          intro a b ⟨h1, h2⟩
          rw [hP_fin_adj] at h1 h2
          exact disjoint_iff_inf_le.mp (hdisj_2 hne) ⟨h1, h2⟩
        · ext a b
          rw [iSup_adj]
          constructor
          · rintro ⟨i, hi⟩
            exact (P_fin i).graph_le hi
          · intro hab
            have hfull_ab : H_full.Adj (some a) (some b) := Or.inl ⟨a, b, rfl, rfl, hab⟩
            rw [← hsup_2, iSup_adj] at hfull_ab
            obtain ⟨i, hi⟩ := hfull_ab
            exact ⟨i, (hP_fin_adj i a b).mpr hi⟩
        · intro c₁ c₂ hEq
          have hsEq : some (if c₁.2 then (P_fin c₁.1).v else (P_fin c₁.1).u) =
              some (if c₂.2 then (P_fin c₂.1).v else (P_fin c₂.1).u) := congrArg some hEq
          rw [hP_fin_end c₁, hP_fin_end c₂] at hsEq
          by_cases hc1 : c₁ = (i_star, sd_star)
          · rw [if_pos hc1] at hsEq
            by_cases hc2 : c₂ = (i_star, sd_star)
            · exact hc1.trans hc2.symm
            · rw [if_neg hc2] at hsEq
              exact False.elim (hnot_u₀ c₂ hsEq.symm)
          · rw [if_neg hc1] at hsEq
            by_cases hc2 : c₂ = (i_star, sd_star)
            · rw [if_pos hc2] at hsEq
              exact False.elim (hnot_u₀ c₁ hsEq)
            · rw [if_neg hc2] at hsEq
              exact hinj_2 hsEq
        · intro w _
          by_cases hwu₀ : w = u₀
          · subst hwu₀
            refine ⟨(i_star, sd_star), Option.some.inj ?_⟩
            rw [hP_fin_end, if_pos rfl]
          · obtain ⟨c, hc⟩ := hsurj_2 (some w) (by simp [hwu₀])
            have hc_ne : c ≠ (i_star, sd_star) := by
              intro hEq
              rw [hEq, hnone_end] at hc
              simp at hc
            refine ⟨c, Option.some.inj ?_⟩
            rw [hP_fin_end, if_neg hc_ne, hc]

/-- Apex graph on `Option W` connecting `none` to all even-degree vertices of `G₀`. -/
private def apexGraph {W : Type*} (G₀ : SimpleGraph W) : SimpleGraph (Option W) where
  Adj x y :=
    (∃ a b : W, x = some a ∧ y = some b ∧ G₀.Adj a b) ∨
    (∃ a : W, x = some a ∧ y = none ∧ Even (G₀.neighborSet a).ncard) ∨
    (∃ a : W, x = none ∧ y = some a ∧ Even (G₀.neighborSet a).ncard)
  symm := ⟨by
    rintro x y (⟨a, b, rfl, rfl, hab⟩ | ⟨a, rfl, rfl, hev⟩ | ⟨a, rfl, rfl, hev⟩)
    · exact Or.inl ⟨b, a, rfl, rfl, hab.symm⟩
    · exact Or.inr (Or.inr ⟨a, rfl, rfl, hev⟩)
    · exact Or.inr (Or.inl ⟨a, rfl, rfl, hev⟩)⟩
  loopless := ⟨by
    rintro x (⟨a, b, rfl, hEq, hab⟩ | ⟨a, rfl, hEq, _⟩ | ⟨a, rfl, hEq, _⟩)
    · exact hab.ne (Option.some.inj hEq)
    · simp at hEq
    · simp at hEq⟩

@[simp]
private lemma apexGraph_adj {W : Type*} (G₀ : SimpleGraph W) (x y : Option W) :
    (apexGraph G₀).Adj x y ↔
      (∃ a b : W, x = some a ∧ y = some b ∧ G₀.Adj a b) ∨
      (∃ a : W, x = some a ∧ y = none ∧ Even (G₀.neighborSet a).ncard) ∨
      (∃ a : W, x = none ∧ y = some a ∧ Even (G₀.neighborSet a).ncard) := Iff.rfl

private noncomputable def projApexSub {W : Type*} {G₀ : SimpleGraph W}
    (l : List (Option W)) (hnd : l.Nodup) (hnone : none ∉ l)
    (hch : l.IsChain (fun x y ↦ (apexGraph G₀).Adj x y)) : List (SimplePath G₀) :=
  if hlen : 2 ≤ l.length then
    let lw := unoptionList l hnone
    have hmap_eq : lw.map some = l := map_some_unoptionList l hnone
    [SimplePath.ofList lw
      (by rw [← List.length_map some, hmap_eq]; exact hlen)
      ((List.nodup_map_iff (Option.some_injective W)).mp (hmap_eq ▸ hnd))
      (by
        have hch_map : (lw.map some).IsChain (fun x y ↦ (apexGraph G₀).Adj x y) :=
          hmap_eq ▸ hch
        rw [List.isChain_map] at hch_map
        exact hch_map.imp (fun a b hab ↦ by
          rcases hab with ⟨a', b', ha', hb', hab'⟩ | ⟨_, _, h2, _⟩ | ⟨_, h1, _⟩
          · cases ha'; cases hb'; exact hab'
          · simp at h2
          · simp at h1))]
  else
    []

private lemma projApexSub_spec {W : Type*} {G₀ : SimpleGraph W}
    (l : List (Option W)) (hnd : l.Nodup) (hnone : none ∉ l)
    (hch : l.IsChain (fun x y ↦ (apexGraph G₀).Adj x y)) :
    (projApexSub l hnd hnone hch).length ≤ 1 ∧
    (l = [] → projApexSub l hnd hnone hch = []) ∧
    (∀ p₁ ∈ projApexSub l hnd hnone hch, ∀ p₂ ∈ projApexSub l hnd hnone hch, p₁ = p₂) ∧
    (∀ a b : W,
      (∃ p ∈ projApexSub l hnd hnone hch, p.graph.Adj a b) ↔
        memConsecSym l s(some a, some b)) := by
  dsimp [projApexSub]
  by_cases hlen : 2 ≤ l.length
  · rw [dif_pos hlen]
    refine ⟨by simp, fun hnil ↦ by simp [hnil] at hlen, ?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂
      rw [List.mem_singleton] at hp₁ hp₂
      exact hp₁.trans hp₂.symm
    · intro a b
      simp only [List.mem_singleton, exists_eq_left, simplePath_graph_adj_iff_memConsecSym,
        SimplePath.ofList_support]
      rw [← memConsecSym_map_inj (Option.some_injective W), map_some_unoptionList]
  · rw [dif_neg hlen]
    refine ⟨by simp, fun _ ↦ rfl, fun _ hp ↦ False.elim (List.not_mem_nil hp), ?_⟩
    intro a b
    simp only [List.not_mem_nil, false_and, exists_false, false_iff]
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [memConsecSym]
    · simp [memConsecSym]
    · simp at hlen

open scoped Classical in
private noncomputable def splitApexPath {W : Type*} {G₀ : SimpleGraph W}
    (q : SimplePath (apexGraph G₀)) : List (SimplePath G₀) :=
  if hnone : none ∈ q.walk.support then
    let hsp := List.append_of_mem hnone
    let L := Classical.choose hsp
    let R := Classical.choose (Classical.choose_spec hsp)
    have heq : q.walk.support = L ++ none :: R :=
      Classical.choose_spec (Classical.choose_spec hsp)
    have hnd := q.isPath.support_nodup
    have hnd' : L.Nodup ∧ (none ∉ R ∧ R.Nodup) ∧ ∀ x ∈ L, ∀ y ∈ none :: R, x ≠ y := by
      rw [heq, List.nodup_append, List.nodup_cons] at hnd; exact hnd
    have hnone_L : none ∉ L := fun hm ↦ hnd'.2.2 none hm none List.mem_cons_self rfl
    have hch := q.support_isChain
    have hch' : L.IsChain (fun x y ↦ (apexGraph G₀).Adj x y) ∧
        R.IsChain (fun x y ↦ (apexGraph G₀).Adj x y) := by
      rw [heq, List.isChain_append, List.isChain_cons] at hch
      exact ⟨hch.1, hch.2.1.2⟩
    projApexSub L hnd'.1 hnone_L hch'.1 ++ projApexSub R hnd'.2.1.2 hnd'.2.1.1 hch'.2
  else
    projApexSub q.walk.support q.isPath.support_nodup hnone q.support_isChain

open scoped Classical in
private lemma splitApexPath_spec {W : Type*} {G₀ : SimpleGraph W}
    (q : SimplePath (apexGraph G₀)) :
    (splitApexPath q).length ≤ 2 ∧
    (q.u = none ∨ q.v = none → (splitApexPath q).length ≤ 1) ∧
    (∀ a b : W, (∃ p ∈ splitApexPath q, p.graph.Adj a b) ↔
      q.graph.Adj (some a) (some b)) ∧
    List.Pairwise (fun p₁ p₂ ↦ Disjoint p₁.graph p₂.graph) (splitApexPath q) := by
  dsimp [splitApexPath]
  by_cases hnone : none ∈ q.walk.support
  · rw [dif_pos hnone]
    set hsp := List.append_of_mem hnone
    set L := Classical.choose hsp
    set R := Classical.choose (Classical.choose_spec hsp)
    have heq : q.walk.support = L ++ none :: R :=
      Classical.choose_spec (Classical.choose_spec hsp)
    have hnd := q.isPath.support_nodup
    rw [heq, List.nodup_append, List.nodup_cons] at hnd
    have hnone_L : none ∉ L := fun hm ↦ hnd.2.2 none hm none List.mem_cons_self rfl
    have hLR_disj : ∀ x ∈ L, x ∉ R :=
      fun x hxL hxR ↦ hnd.2.2 x hxL x (List.mem_cons_of_mem none hxR) rfl
    have hch := q.support_isChain
    rw [heq, List.isChain_append, List.isChain_cons] at hch
    have hpL := projApexSub_spec L hnd.1 hnone_L hch.1
    have hpR := projApexSub_spec R hnd.2.1.2 hnd.2.1.1 hch.2.1.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add hpL.1 hpR.1
    · intro hend_none
      rcases hend_none with hu_none | hv_none
      · have hL_nil : L = [] := by
          by_contra hL_ne
          have hhead : (L ++ none :: R).head? = some none := by
            rw [← heq, List.head?_eq_some_head (Walk.support_ne_nil _),
              Walk.head_support, hu_none]
          rw [List.head?_append_of_ne_nil _ hL_ne, List.head?_eq_some_head hL_ne] at hhead
          exact hnone_L (Option.some.inj hhead ▸ List.head_mem hL_ne)
        rw [hpL.2.1 hL_nil, List.nil_append]
        exact hpR.1
      · have hR_nil : R = [] := by
          by_contra hR_ne
          have hlast : (L ++ none :: R).getLast? = some none := by
            rw [← heq, List.getLast?_eq_some_getLast (Walk.support_ne_nil _),
              Walk.getLast_support, hv_none]
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil none R),
            List.getLast?_eq_some_getLast (List.cons_ne_nil none R),
            List.getLast_cons hR_ne] at hlast
          exact hnd.2.1.1 (Option.some.inj hlast ▸ List.getLast_mem hR_ne)
        rw [hpR.2.1 hR_nil, List.append_nil]
        exact hpL.1
    · intro a b
      simp only [List.mem_append]
      have hex_split : (∃ p, (p ∈ projApexSub L hnd.1 hnone_L hch.1 ∨
          p ∈ projApexSub R hnd.2.1.2 hnd.2.1.1 hch.2.1.2) ∧ p.graph.Adj a b) ↔
          (∃ p ∈ projApexSub L hnd.1 hnone_L hch.1, p.graph.Adj a b) ∨
          (∃ p ∈ projApexSub R hnd.2.1.2 hnd.2.1.1 hch.2.1.2, p.graph.Adj a b) := by
        constructor
        · rintro ⟨p, hpL' | hpR', hab⟩
          · exact Or.inl ⟨p, hpL', hab⟩
          · exact Or.inr ⟨p, hpR', hab⟩
        · rintro (⟨p, hpL', hab⟩ | ⟨p, hpR', hab⟩)
          · exact ⟨p, Or.inl hpL', hab⟩
          · exact ⟨p, Or.inr hpR', hab⟩
      rw [hex_split, hpL.2.2.2 a b, hpR.2.2.2 a b,
        simplePath_graph_adj_iff_memConsecSym, heq, memConsecSym_append_cons]
      have hnot_none_pair : ∀ z : Option W,
          s(some a, some b) ≠ s(z, none) ∧ s(some a, some b) ≠ s(none, z) := by
        intro z
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · simp at h2
          · simp at h1
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp at h1
          · simp at h2
      have hL_snoc : memConsecSym (L ++ [none]) s(some a, some b) ↔
          memConsecSym L s(some a, some b) := by
        rcases L with _ | ⟨lx, lrest⟩
        · simp [memConsecSym]
        · rw [memConsecSym_snoc _ (by simp)]
          simp [(hnot_none_pair _).1]
      have hR_cons : memConsecSym (none :: R) s(some a, some b) ↔
          memConsecSym R s(some a, some b) := by
        rcases R with _ | ⟨rx, rrest⟩
        · simp [memConsecSym]
        · rw [memConsecSym_cons none _ (by simp)]
          simp [(hnot_none_pair _).2]
      rw [hL_snoc, hR_cons]
    · rw [List.pairwise_append]
      have hpw_L : List.Pairwise (fun p₁ p₂ : SimplePath G₀ ↦ Disjoint p₁.graph p₂.graph)
          (projApexSub L hnd.1 hnone_L hch.1) := by
        have hlen1 := hpL.1
        rcases h_l : projApexSub L hnd.1 hnone_L hch.1 with _ | ⟨p, _ | ⟨q', _⟩⟩
        · exact List.Pairwise.nil
        · exact List.pairwise_singleton _ _
        · rw [h_l] at hlen1; simp at hlen1
      have hpw_R : List.Pairwise (fun p₁ p₂ : SimplePath G₀ ↦ Disjoint p₁.graph p₂.graph)
          (projApexSub R hnd.2.1.2 hnd.2.1.1 hch.2.1.2) := by
        have hlen1 := hpR.1
        rcases h_r : projApexSub R hnd.2.1.2 hnd.2.1.1 hch.2.1.2 with _ | ⟨p, _ | ⟨q', _⟩⟩
        · exact List.Pairwise.nil
        · exact List.pairwise_singleton _ _
        · rw [h_r] at hlen1; simp at hlen1
      refine ⟨hpw_L, hpw_R, ?_⟩
      intro p₁ hp₁ p₂ hp₂
      rw [disjoint_iff_inf_le]
      intro a b ⟨ha₁, ha₂⟩
      have hmL : memConsecSym L s(some a, some b) := (hpL.2.2.2 a b).mp ⟨p₁, hp₁, ha₁⟩
      have hmR : memConsecSym R s(some a, some b) := (hpR.2.2.2 a b).mp ⟨p₂, hp₂, ha₂⟩
      exact hLR_disj (some a) (mem_of_memConsecSym hmL).1 (mem_of_memConsecSym hmR).1
  · rw [dif_neg hnone]
    have hp := projApexSub_spec q.walk.support q.isPath.support_nodup hnone q.support_isChain
    refine ⟨hp.1.trans (by omega), fun _ ↦ hp.1, ?_, ?_⟩
    · intro a b
      rw [hp.2.2.2 a b, ← simplePath_graph_adj_iff_memConsecSym]
    · have hlen1 := hp.1
      rcases h_q : projApexSub q.walk.support q.isPath.support_nodup hnone
          q.support_isChain with _ | ⟨p, _ | ⟨q', _⟩⟩
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
      · rw [h_q] at hlen1; simp at hlen1

open scoped Classical in
/-- **Lovász's Pure Simple-Path Decomposition Theorem (`exists_path_decomp_le_card`)**:
Every finite simple graph `G` on `V` decomposes edge-disjointly into at most `Fintype.card V`
pure `SimplePath G`s (with zero cycles needed!). -/
theorem exists_path_decomp_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ (h : ℕ) (P : Fin h → SimplePath G),
      h ≤ Fintype.card V ∧
      Pairwise (fun i j ↦ Disjoint (P i).graph (P j).graph) ∧
      (⨆ i, (P i).graph) = G := by
  let n := Fintype.card V
  let ev : V ≃ Fin n := Fintype.equivFin V
  let G₀ : SimpleGraph (Fin n) := G.map ev.toEmbedding
  let G_apex : SimpleGraph (Option (Fin n)) := apexGraph G₀
  have hsome_odd : ∀ a : Fin n, Odd (G_apex.neighborSet (some a)).ncard := by
    intro a
    by_cases hev : Even (G₀.neighborSet a).ncard
    · have heq : G_apex.neighborSet (some a) = insert none (some '' G₀.neighborSet a) := by
        ext y
        simp only [mem_neighborSet, G_apex, apexGraph_adj, Set.mem_insert_iff, Set.mem_image]
        constructor
        · rintro (⟨a', b, ha', rfl, hab⟩ | ⟨a', ha', rfl, _⟩ | ⟨a', ha', _⟩)
          · cases ha'; exact Or.inr ⟨b, hab, rfl⟩
          · exact Or.inl rfl
          · simp at ha'
        · rintro (rfl | ⟨b, hab, rfl⟩)
          · exact Or.inr (Or.inl ⟨a, rfl, rfl, hev⟩)
          · exact Or.inl ⟨a, b, rfl, rfl, hab⟩
      rw [heq, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_image_of_injective _ (Option.some_injective (Fin n))]
      obtain ⟨m, hm⟩ := hev
      exact ⟨m, by omega⟩
    · have heq : G_apex.neighborSet (some a) = some '' G₀.neighborSet a := by
        ext y
        simp only [mem_neighborSet, G_apex, apexGraph_adj, Set.mem_image]
        constructor
        · rintro (⟨a', b, ha', rfl, hab⟩ | ⟨a', ha', _, hev'⟩ | ⟨a', ha', _⟩)
          · cases ha'; exact ⟨b, hab, rfl⟩
          · cases ha'; exact False.elim (hev hev')
          · simp at ha'
        · rintro ⟨b, hab, rfl⟩
          exact Or.inl ⟨a, b, rfl, rfl, hab⟩
      rw [heq, Set.ncard_image_of_injective _ (Option.some_injective (Fin n))]
      exact Nat.not_even_iff_odd.mp hev
  have heven_apex_sub :
      Finset.univ.filter (fun x : Option (Fin n) ↦ Even (G_apex.neighborSet x).ncard) ⊆ {none} := by
    rintro (_ | a) hx
    · exact Finset.mem_singleton_self none
    · exact False.elim ((Nat.not_even_iff_odd.mpr (hsome_odd a)) (Finset.mem_filter.mp hx).2)
  have heven_apex_le :
      (Finset.univ.filter (fun x : Option (Fin n) ↦ Even (G_apex.neighborSet x).ncard)).card ≤ 1 :=
    (Finset.card_le_card heven_apex_sub).trans (by simp)
  obtain ⟨k, Q, hQ_disj, hQ_sup, hQ_odd, hQ_inj, hQ_surj⟩ :=
    lovasz_odd_ends_decomp _ (Option (Fin n)) G_apex heven_apex_le le_rfl
  let OddApex := Finset.univ.filter (fun x : Option (Fin n) ↦ Odd (G_apex.neighborSet x).ncard)
  have h2k_card : 2 * k = OddApex.card := by
    let f_end : Fin k × Bool → ↥OddApex := fun c ↦
      ⟨if c.2 then (Q c.1).v else (Q c.1).u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_odd c⟩⟩
    have hf_bij : Function.Bijective f_end :=
      ⟨fun c₁ c₂ hEq ↦ hQ_inj (congrArg Subtype.val hEq),
       fun ⟨x, hx⟩ ↦
         let ⟨c, hc⟩ := hQ_surj x (Finset.mem_filter.mp hx).2
         ⟨c, Subtype.ext hc⟩⟩
    have hc := Fintype.card_of_bijective hf_bij
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] at hc
    omega
  let piecesOf : Fin k → List (SimplePath G₀) := fun i ↦ splitApexPath (Q i)
  have hpieces_spec : ∀ i : Fin k,
      (piecesOf i).length ≤ 2 ∧
      ((Q i).u = none ∨ (Q i).v = none → (piecesOf i).length ≤ 1) ∧
      (∀ a b : Fin n, (∃ p ∈ piecesOf i, p.graph.Adj a b) ↔
        (Q i).graph.Adj (some a) (some b)) ∧
      List.Pairwise (fun p₁ p₂ ↦ Disjoint p₁.graph p₂.graph) (piecesOf i) :=
    fun i ↦ splitApexPath_spec (Q i)
  let allPieces : List (SimplePath G₀) := (List.finRange k).flatMap piecesOf
  have hall_len_le : allPieces.length ≤ n := by
    rw [List.length_flatMap]
    by_cases hnone_odd : Odd (G_apex.neighborSet none).ncard
    · have hcard_odd : OddApex.card = n + 1 := by
        have huniv : OddApex = Finset.univ := by
          ext (_ | a)
          · simp [OddApex, hnone_odd]
          · simp [OddApex, hsome_odd a]
        rw [huniv, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      obtain ⟨⟨i_star, sd_star⟩, hnone_end⟩ := hQ_surj none hnone_odd
      have hi_star_le1 : (piecesOf i_star).length ≤ 1 := by
        apply (hpieces_spec i_star).2.1
        cases sd_star
        · exact Or.inl hnone_end
        · exact Or.inr hnone_end
      have hsum_finset :
          ((List.finRange k).map (fun i ↦ (piecesOf i).length)).sum =
          ∑ i : Fin k, (piecesOf i).length := rfl
      rw [hsum_finset]
      have hsplit_sum :
          ∑ i : Fin k, (piecesOf i).length =
          (piecesOf i_star).length + ∑ i ∈ Finset.univ.erase i_star, (piecesOf i).length :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star)).symm
      have herase_le : ∑ i ∈ Finset.univ.erase i_star, (piecesOf i).length ≤
          2 * (Finset.univ.erase i_star).card := by
        calc
          ∑ i ∈ Finset.univ.erase i_star, (piecesOf i).length
            ≤ ∑ _i ∈ Finset.univ.erase i_star, 2 :=
              Finset.sum_le_sum (fun i _ ↦ (hpieces_spec i).1)
          _ = 2 * (Finset.univ.erase i_star).card := by simp [Nat.mul_comm]
      have hcard_er : (Finset.univ.erase i_star).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i_star), Finset.card_univ, Fintype.card_fin]
      have hk_pos : 1 ≤ k := i_star.pos
      omega
    · have hcard_odd : OddApex.card = n := by
        have heq : OddApex = Finset.univ.image some := by
          ext (_ | a)
          · simp [OddApex, hnone_odd]
          · simp [OddApex, hsome_odd a]
        rw [heq, Finset.card_image_of_injective _ (Option.some_injective (Fin n)),
          Finset.card_univ, Fintype.card_fin]
      have hsum_eq :
          ((List.finRange k).map (fun i ↦ (piecesOf i).length)).sum =
          ∑ i : Fin k, (piecesOf i).length := rfl
      rw [hsum_eq]
      have hle_2k : ∑ i : Fin k, (piecesOf i).length ≤ 2 * k := by
        calc
          ∑ i : Fin k, (piecesOf i).length ≤ ∑ _i : Fin k, 2 :=
            Finset.sum_le_sum (fun i _ ↦ (hpieces_spec i).1)
          _ = 2 * k := by simp [Nat.mul_comm]
      omega
  have hall_pw : List.Pairwise (fun p₁ p₂ : SimplePath G₀ ↦ Disjoint p₁.graph p₂.graph)
      allPieces := by
    dsimp [allPieces]
    rw [List.pairwise_flatMap]
    refine ⟨fun i _ ↦ (hpieces_spec i).2.2.2, ?_⟩
    have hnd_fr : (List.finRange k).Nodup := List.nodup_finRange k
    rw [List.Nodup, List.pairwise_iff_getElem] at hnd_fr
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab p₁ hp₁ p₂ hp₂
    have hi_ne : (List.finRange k)[a] ≠ (List.finRange k)[b] := hnd_fr a b ha hb hab
    rw [disjoint_iff_inf_le]
    intro x y ⟨hx₁, hx₂⟩
    have h1 : (Q (List.finRange k)[a]).graph.Adj (some x) (some y) :=
      ((hpieces_spec _).2.2.1 x y).mp ⟨p₁, hp₁, hx₁⟩
    have h2 : (Q (List.finRange k)[b]).graph.Adj (some x) (some y) :=
      ((hpieces_spec _).2.2.1 x y).mp ⟨p₂, hp₂, hx₂⟩
    exact disjoint_iff_inf_le.mp (hQ_disj hi_ne) ⟨h1, h2⟩
  let φ_back : G₀ →g G :=
    ⟨ev.symm, by
      intro a b hab
      rcases hab with ⟨_, u, v, huv, rfl, rfl⟩
      simpa using huv⟩
  let h := allPieces.length
  let P : Fin h → SimplePath G := fun idx ↦
    (allPieces[idx.1]).map φ_back ev.symm.injective
  refine ⟨h, P, hall_len_le, ?_, ?_⟩
  · intro idx₁ idx₂ hne
    rw [List.pairwise_iff_getElem] at hall_pw
    have hdisj₀ : Disjoint (allPieces[idx₁.1]).graph (allPieces[idx₂.1]).graph := by
      rcases Nat.lt_trichotomy idx₁.1 idx₂.1 with hlt | hEq | hgt
      · exact hall_pw idx₁.1 idx₂.1 idx₁.2 idx₂.2 hlt
      · exact False.elim (hne (Fin.ext hEq))
      · exact (hall_pw idx₂.1 idx₁.1 idx₂.2 idx₁.2 hgt).symm
    rw [disjoint_iff_inf_le]
    intro u v ⟨h1, h2⟩
    dsimp [P] at h1 h2
    rw [SimplePath.map_graph_adj] at h1 h2
    rcases h1 with ⟨a₁, b₁, ha₁, rfl, rfl⟩
    rcases h2 with ⟨a₂, b₂, ha₂, hua, hvb⟩
    have ha_eq : a₂ = a₁ := ev.symm.injective hua
    have hb_eq : b₂ = b₁ := ev.symm.injective hvb
    subst ha_eq; subst hb_eq
    exact disjoint_iff_inf_le.mp hdisj₀ ⟨ha₁, ha₂⟩
  · ext u v
    rw [iSup_adj]
    constructor
    · rintro ⟨idx, hidx⟩
      exact (P idx).graph_le hidx
    · intro huv
      have hG₀_adj : G₀.Adj (ev u) (ev v) := ⟨ev.injective.ne huv.ne, u, v, huv, rfl, rfl⟩
      have hapex_adj : G_apex.Adj (some (ev u)) (some (ev v)) :=
        Or.inl ⟨ev u, ev v, rfl, rfl, hG₀_adj⟩
      rw [← hQ_sup, iSup_adj] at hapex_adj
      obtain ⟨i, hi⟩ := hapex_adj
      obtain ⟨p, hp_mem, hp_adj⟩ := ((hpieces_spec i).2.2.1 (ev u) (ev v)).mpr hi
      have hp_all : p ∈ allPieces :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp_mem⟩
      obtain ⟨idx_n, hidx_lt, hget⟩ := List.getElem_of_mem hp_all
      refine ⟨⟨idx_n, hidx_lt⟩, ?_⟩
      dsimp [P]
      rw [SimplePath.map_graph_adj]
      exact ⟨ev u, ev v, hget ▸ hp_adj, ev.symm_apply_apply u, ev.symm_apply_apply v⟩

/- Section 3C: Sparse-Endpoint Path-and-Edge Decomposition (CFS Lemma 2.5 `sparseends`) -/

open scoped Classical in
/-- Single-edge graph `fromEdgeSet {s(x, y)}` decomposes into at most `1` piece. -/
private lemma hasCycleEdgeDecomp_fromEdgeSet_singleton {V : Type*} [Fintype V] (x y : V) :
    HasCycleEdgeDecomp (SimpleGraph.fromEdgeSet {s(x, y)}) 1 := by
  have hdec := HasCycleEdgeDecomp.of_card_edgeFinset (SimpleGraph.fromEdgeSet {s(x, y)})
  have hle : (SimpleGraph.fromEdgeSet {s(x, y)}).edgeFinset.card ≤ 1 := by
    calc
      (SimpleGraph.fromEdgeSet {s(x, y)}).edgeFinset.card
        ≤ ({s(x, y)} : Finset (Sym2 V)).card := by
          refine Finset.card_le_card ?_
          intro e he
          induction e with
          | h a b =>
            rw [mem_edgeFinset, mem_edgeSet, SimpleGraph.fromEdgeSet_adj,
              Set.mem_singleton_iff] at he
            exact Finset.mem_singleton.mpr he.1
      _ ≤ 1 := by simp
  refine hdec.mono ?_
  convert hle

open scoped Classical in
/-- Endpoint multiplicity of vertex `z` in a path family `P : Fin t → SimplePath G`. -/
private noncomputable def endMult {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (P : Fin t → SimplePath G) (z : V) : ℕ :=
  ((Finset.univ : Finset (Fin t)).filter (fun i ↦ z = (P i).u ∨ z = (P i).v)).card

open scoped Classical in
private lemma sum_endMult {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (P : Fin t → SimplePath G) :
    ∑ z : V, endMult P z = 2 * t := by
  simp only [endMult, Finset.card_filter]
  rw [Finset.sum_comm]
  have hpair : ∀ i : Fin t,
      (∑ z : V, if z = (P i).u ∨ z = (P i).v then 1 else 0) = 2 := by
    intro i
    rw [← Finset.card_filter]
    have heq : (Finset.univ : Finset V).filter (fun z ↦ z = (P i).u ∨ z = (P i).v) =
        {(P i).u, (P i).v} := by
      ext z
      simp
    rw [heq, Finset.card_pair (P i).ne_endpoints]
  simp [hpair, Nat.mul_comm]

open scoped Classical in
private noncomputable def orientPathAt {V : Type*} {G : SimpleGraph V}
    (x : V) (p : SimplePath G) : SimplePath G :=
  if x = p.u then p else p.reverse

private lemma orientPathAt_graph {V : Type*} {G : SimpleGraph V}
    (x : V) (p : SimplePath G) :
    (orientPathAt x p).graph = p.graph := by
  dsimp [orientPathAt]
  split_ifs
  · rfl
  · exact p.reverse_graph

private lemma orientPathAt_ends {V : Type*} {G : SimpleGraph V}
    (x : V) (p : SimplePath G) (z : V) :
    (z = (orientPathAt x p).u ∨ z = (orientPathAt x p).v) ↔ (z = p.u ∨ z = p.v) := by
  dsimp [orientPathAt]
  split_ifs
  · rfl
  · simp [or_comm]

private lemma orientPathAt_u_of_end {V : Type*} {G : SimpleGraph V}
    (x : V) (p : SimplePath G) (hend : x = p.u ∨ x = p.v) :
    (orientPathAt x p).u = x := by
  dsimp [orientPathAt]
  split_ifs with h
  · exact h.symm
  · rcases hend with h1 | h2
    · exact False.elim (h h1)
    · exact h2.symm

private lemma orientPathAt_mem_support {V : Type*} {G : SimpleGraph V}
    (x : V) (p : SimplePath G) {z : V} (hz : z ∈ (orientPathAt x p).walk.support) :
    z ∈ p.walk.support := by
  by_cases h : x = p.u
  · have heq : orientPathAt x p = p := if_pos h
    rwa [heq] at hz
  · have heq : orientPathAt x p = p.reverse := if_neg h
    rw [heq] at hz
    exact (p.mem_support_reverse z).mp hz

private def pathFirstNbr {V : Type*} {G : SimpleGraph V} (q : SimplePath G) : V :=
  q.walk.support[1]'(by
    have h1 := Walk.length_support q.walk
    have h2 := q.length_pos
    omega)

private lemma pathFirstNbr_adj_of_u_eq {V : Type*} {G : SimpleGraph V}
    {q : SimplePath G} {x : V} (hu : q.u = x) :
    q.graph.Adj x (pathFirstNbr q) := by
  rcases h_sup : q.walk.support with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact False.elim (Walk.support_ne_nil _ h_sup)
  · have hlen := Walk.length_support q.walk
    have hp := q.length_pos
    rw [h_sup] at hlen
    simp only [List.length_singleton] at hlen
    omega
  · have ha : a = x := by
      have hh : q.walk.support.head? = some x := by
        rw [List.head?_eq_some_head (Walk.support_ne_nil _), Walk.head_support, hu]
      rw [h_sup, List.head?_cons] at hh
      exact Option.some.inj hh
    have hb : pathFirstNbr q = b := by
      simp [pathFirstNbr, h_sup]
    subst ha
    rw [hb, simplePath_graph_adj_iff_memConsecSym, h_sup]
    exact Or.inl rfl

open scoped Classical in
private lemma sparse_endMult_peel_loop {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r h : ℕ} (hr_pos : 1 ≤ r) (hr_sq : 2 * h < r * r) :
    ∀ (M : ℕ) {t : ℕ} (_ : t ≤ h) (P : Fin t → SimplePath G)
      (_ : Pairwise (fun i j ↦ Disjoint (P i).graph (P j).graph))
      (_ : (∑ z : V, (endMult P z - r)) ≤ M),
      ∃ (t' : ℕ) (P' : Fin t' → SimplePath G) (G_ex : SimpleGraph V),
        t' ≤ t ∧
        Pairwise (fun i j ↦ Disjoint (P' i).graph (P' j).graph) ∧
        Disjoint (⨆ i, (P' i).graph) G_ex ∧
        (⨆ i, (P' i).graph) ⊔ G_ex = (⨆ i, (P i).graph) ∧
        HasCycleEdgeDecomp G_ex M ∧
        (∀ i' : Fin t', ∃ i : Fin t, ∀ z ∈ (P' i').walk.support, z ∈ (P i).walk.support) ∧
        ∀ v : V, endMult P' v ≤ r := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro t ht_le P hP_disj hM
    by_cases hall : ∀ v : V, endMult P v ≤ r
    · refine ⟨t, P, ⊥, le_rfl, hP_disj, disjoint_bot_right, by simp,
        HasCycleEdgeDecomp.bot.mono (Nat.zero_le M),
        fun i ↦ ⟨i, fun _ hz ↦ hz⟩, hall⟩
    push Not at hall
    obtain ⟨x, hx_gt⟩ := hall
    have hx_ge : r + 1 ≤ endMult P x := hx_gt
    -- Indices `I_x` of paths having `x` as an endpoint.
    let I_x : Finset (Fin t) := Finset.univ.filter (fun i ↦ x = (P i).u ∨ x = (P i).v)
    have hIx_card : r + 1 ≤ I_x.card := hx_ge
    let yOf : Fin t → V := fun i ↦ pathFirstNbr (orientPathAt x (P i))
    have hyOf_adj : ∀ i ∈ I_x, (P i).graph.Adj x (yOf i) := by
      intro i hi
      rw [← orientPathAt_graph x (P i)]
      exact pathFirstNbr_adj_of_u_eq (orientPathAt_u_of_end x (P i) (Finset.mem_filter.mp hi).2)
    have hyOf_inj : Set.InjOn yOf (I_x : Set (Fin t)) := by
      intro i₁ hi₁ i₂ hi₂ hEq
      by_contra hne
      have h1 : (P i₁).graph.Adj x (yOf i₁) := hyOf_adj i₁ hi₁
      have h2 : (P i₂).graph.Adj x (yOf i₁) := hEq ▸ hyOf_adj i₂ hi₂
      exact disjoint_iff_inf_le.mp (hP_disj hne) ⟨h1, h2⟩
    -- Markov bound on `Heavy = {z | r ≤ endMult P z}`: `Heavy.card < r < (I_x.image yOf).card`.
    let Heavy : Finset V := Finset.univ.filter (fun z ↦ r ≤ endMult P z)
    have hHeavy_lt : Heavy.card < r := by
      have hmul : Heavy.card * r ≤ 2 * h := by
        calc
          Heavy.card * r = ∑ _z ∈ Heavy, r := by simp [Nat.mul_comm]
          _ ≤ ∑ z ∈ Heavy, endMult P z :=
            Finset.sum_le_sum (fun z hz ↦ (Finset.mem_filter.mp hz).2)
          _ ≤ ∑ z : V, endMult P z :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
          _ = 2 * t := sum_endMult P
          _ ≤ 2 * h := Nat.mul_le_mul_left 2 ht_le
      have hlt_mul : Heavy.card * r < r * r := lt_of_le_of_lt hmul hr_sq
      exact (Nat.mul_lt_mul_right hr_pos).mp hlt_mul
    have himg_card : (I_x.image yOf).card = I_x.card := Finset.card_image_of_injOn hyOf_inj
    have hnot_sub : ¬ (I_x.image yOf ⊆ Heavy) := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    obtain ⟨y₀, hy₀_img, hy₀_not_H⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨i₀, hi₀_mem, rfl⟩ := Finset.mem_image.mp hy₀_img
    set y₀ := yOf i₀
    have hy₀_lt_r : endMult P y₀ < r := by
      simp only [Heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy₀_not_H
      exact hy₀_not_H
    have hadj_xy₀ : (P i₀).graph.Adj x y₀ := hyOf_adj i₀ hi₀_mem
    have hxy₀_ne : x ≠ y₀ := ((P i₀).graph_le hadj_xy₀).ne
    let Q₀ := orientPathAt x (P i₀)
    have hQ₀_u : Q₀.u = x := orientPathAt_u_of_end x (P i₀) (Finset.mem_filter.mp hi₀_mem).2
    have hQ₀_graph : Q₀.graph = (P i₀).graph := orientPathAt_graph x (P i₀)
    have hQ₀_ends : ∀ z : V, (z = Q₀.u ∨ z = Q₀.v) ↔ (z = (P i₀).u ∨ z = (P i₀).v) :=
      orientPathAt_ends x (P i₀)
    have hQ₀_supp_sub : ∀ z ∈ Q₀.walk.support, z ∈ (P i₀).walk.support :=
      fun _ hz ↦ orientPathAt_mem_support x (P i₀) hz
    -- Inspect `Q₀.walk.support = x :: y₀ :: rest₀`.
    rcases h_sup : Q₀.walk.support with _ | ⟨a₀, _ | ⟨b₀, rest₀⟩⟩
    · exact False.elim (Walk.support_ne_nil _ h_sup)
    · have hlen := Walk.length_support Q₀.walk
      have hp := Q₀.length_pos
      rw [h_sup] at hlen
      simp only [List.length_singleton] at hlen
      omega
    · have ha₀ : a₀ = x := by
        have hh : Q₀.walk.support.head? = some x := by
          rw [List.head?_eq_some_head (Walk.support_ne_nil _), Walk.head_support, hQ₀_u]
        rw [h_sup, List.head?_cons] at hh
        exact Option.some.inj hh
      have hb₀ : b₀ = y₀ := by
        have : y₀ = pathFirstNbr Q₀ := rfl
        rw [this]
        simp [pathFirstNbr, h_sup]
      subst a₀; subst b₀
      let E₀ : SimpleGraph V := SimpleGraph.fromEdgeSet {s(x, y₀)}
      have hE₀_dec : HasCycleEdgeDecomp E₀ 1 := hasCycleEdgeDecomp_fromEdgeSet_singleton x y₀
      have hE₀_le_i₀ : E₀ ≤ (P i₀).graph := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hab
        rcases Sym2.eq_iff.mp hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj_xy₀
        · exact hadj_xy₀.symm
      by_cases hrest_nil : rest₀ = []
      · -- Case A (`rest₀ = []`): `Q₀` is the single edge `s(x, y₀)`; delete `P i₀`!
        subst hrest_nil
        have hQ₀_v : Q₀.v = y₀ := by
          have hl : Q₀.walk.support.getLast? = some Q₀.v := by
            rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]
          rw [h_sup] at hl
          exact (Option.some.inj hl).symm
        have hPi₀_eq_E₀ : (P i₀).graph = E₀ := by
          rw [← hQ₀_graph]
          ext a b
          rw [simplePath_graph_adj_iff_memConsecSym, h_sup, memConsecSym, memConsecSym, or_false,
            SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
          refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
          intro hab_eq
          subst hab_eq
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hxy₀_ne (h1.symm.trans h2)
          · exact hxy₀_ne (h2.symm.trans h1)
        have ht_pos : t ≠ 0 := fun h0 ↦ by subst h0; exact Fin.elim0 i₀
        obtain ⟨t₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos
        let P₁ : Fin t₁ → SimplePath G := fun j ↦ P (i₀.succAbove j)
        have hP₁_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (P₁ j₁).graph (P₁ j₂).graph) :=
          fun _ _ hne ↦ hP_disj (Fin.succAbove_right_injective.ne hne)
        have hmult_P₁ : ∀ z : V,
            endMult P z = endMult P₁ z + (if z = x ∨ z = y₀ then 1 else 0) := by
          intro z
          simp only [endMult]
          have huniv : (Finset.univ : Finset (Fin (t₁ + 1))) =
              insert i₀ (Finset.univ.image i₀.succAbove) := by
            ext k
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
            by_cases hk : k = i₀
            · exact Or.inl hk
            · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk
              exact Or.inr ⟨j, hj⟩
          have hnot_mem : i₀ ∉ (Finset.univ : Finset (Fin t₁)).image i₀.succAbove := by
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            rintro ⟨j, hj⟩
            exact Fin.succAbove_ne i₀ j hj
          rw [huniv, Finset.filter_insert]
          have hfilter_img :
              ((Finset.univ : Finset (Fin t₁)).image i₀.succAbove).filter
                (fun i ↦ z = (P i).u ∨ z = (P i).v) =
              ((Finset.univ : Finset (Fin t₁)).filter
                (fun j ↦ z = (P₁ j).u ∨ z = (P₁ j).v)).image i₀.succAbove := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, P₁]
            constructor
            · rintro ⟨⟨j, rfl⟩, hz⟩
              exact ⟨j, hz, rfl⟩
            · rintro ⟨j, hz, rfl⟩
              exact ⟨⟨j, rfl⟩, hz⟩
          have hcard_img :
              (((Finset.univ : Finset (Fin t₁)).image i₀.succAbove).filter
                (fun i ↦ z = (P i).u ∨ z = (P i).v)).card =
              ((Finset.univ : Finset (Fin t₁)).filter
                (fun j ↦ z = (P₁ j).u ∨ z = (P₁ j).v)).card := by
            rw [hfilter_img, Finset.card_image_of_injective _ Fin.succAbove_right_injective]
          have hi₀_iff : (z = (P i₀).u ∨ z = (P i₀).v) ↔ (z = x ∨ z = y₀) := by
            rw [← hQ₀_ends z, hQ₀_u, hQ₀_v]
          split_ifs with hz_i₀ hz_xy₀ hz_xy₀
          · rw [Finset.card_insert_of_notMem (fun hm ↦ hnot_mem (Finset.mem_of_mem_filter _ hm)),
              hcard_img]
          · exact False.elim (hz_xy₀ (hi₀_iff.mp hz_i₀))
          · exact False.elim (hz_i₀ (hi₀_iff.mpr hz_xy₀))
          · rw [hcard_img, Nat.add_zero]
        have hpot_dec : (∑ z : V, (endMult P₁ z - r)) + 1 = ∑ z : V, (endMult P z - r) := by
          have hterm_x : (endMult P₁ x - r) + 1 = endMult P x - r := by
            have := hmult_P₁ x
            simp only [true_or, ↓reduceIte] at this
            omega
          have hterm_other : ∀ z : V, z ≠ x → endMult P₁ z - r = endMult P z - r := by
            intro z hzx
            have := hmult_P₁ z
            by_cases hzy : z = y₀
            · subst z; omega
            · simp only [hzx, hzy, or_self, ↓reduceIte, Nat.add_zero] at this
              rw [this]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          have hsum_er :
              ∑ z ∈ Finset.univ.erase x, (endMult P₁ z - r) =
              ∑ z ∈ Finset.univ.erase x, (endMult P z - r) :=
            Finset.sum_congr rfl (fun z hz ↦ hterm_other z (Finset.ne_of_mem_erase hz))
          rw [hsum_er]
          omega
        have hM₁ : ∑ z : V, (endMult P₁ z - r) < M := by omega
        obtain ⟨t', P', G_ex₁, ht'_le, hP'_disj, hdisj_ex₁, hsup_ex₁, hdec_ex₁, hsupp₁, hall₁⟩ :=
          ih (M - 1) (by omega) (by omega) P₁ hP₁_disj (by omega)
        have hE₀_disj_P₁ : Disjoint (⨆ j : Fin t₁, (P₁ j).graph) E₀ := by
          rw [disjoint_iff_inf_le]
          intro a b ⟨h1, h2⟩
          rw [iSup_adj] at h1
          obtain ⟨j, hj⟩ := h1
          rw [← hPi₀_eq_E₀] at h2
          exact disjoint_iff_inf_le.mp (hP_disj (Fin.succAbove_ne i₀ j)) ⟨hj, h2⟩
        have hE₀_disj_P' : Disjoint (⨆ k, (P' k).graph) E₀ :=
          hE₀_disj_P₁.mono_left (le_sup_left.trans_eq hsup_ex₁)
        have hE₀_disj_ex₁ : Disjoint G_ex₁ E₀ :=
          hE₀_disj_P₁.mono_left (le_sup_right.trans_eq hsup_ex₁)
        refine ⟨t', P', G_ex₁ ⊔ E₀, ht'_le.trans (Nat.le_succ t₁), hP'_disj, ?_, ?_, ?_, ?_, hall₁⟩
        · rw [disjoint_iff_inf_le]
          intro a b ⟨h1, h2⟩
          rcases h2 with h2a | h2b
          · exact disjoint_iff_inf_le.mp hdisj_ex₁ ⟨h1, h2a⟩
          · exact disjoint_iff_inf_le.mp hE₀_disj_P' ⟨h1, h2b⟩
        · calc
            (⨆ k, (P' k).graph) ⊔ (G_ex₁ ⊔ E₀)
              = ((⨆ k, (P' k).graph) ⊔ G_ex₁) ⊔ E₀ := (sup_assoc _ _ _).symm
            _ = (⨆ j, (P₁ j).graph) ⊔ (P i₀).graph := by rw [hsup_ex₁, hPi₀_eq_E₀]
            _ = ⨆ i, (P i).graph := by
              ext a b
              simp only [sup_adj, iSup_adj, P₁]
              constructor
              · rintro (⟨j, hj⟩ | hi₀)
                · exact ⟨i₀.succAbove j, hj⟩
                · exact ⟨i₀, hi₀⟩
              · rintro ⟨i, hi⟩
                by_cases hEq : i = i₀
                · subst i; exact Or.inr hi
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hEq
                  exact Or.inl ⟨j, hi⟩
        · exact (hdec_ex₁.sup_disjoint hE₀_disj_ex₁ hE₀_dec).mono (by omega)
        · intro i'
          obtain ⟨j, hj⟩ := hsupp₁ i'
          exact ⟨i₀.succAbove j, hj⟩
      · -- Case B (`rest₀ ≠ []`): Peel `x` from `Q₀`, replacing `P i₀` with `Q' = ofList (y₀ :: rest₀)`!
        have hnd := Q₀.isPath.support_nodup
        rw [h_sup, List.nodup_cons] at hnd
        have hch := Q₀.support_isChain
        rw [h_sup, List.isChain_cons_cons] at hch
        have hlen_tail : 2 ≤ (y₀ :: rest₀).length := by
          have := List.length_pos_iff_ne_nil.mpr hrest_nil
          simp; omega
        let Q' : SimplePath G := SimplePath.ofList (y₀ :: rest₀) hlen_tail hnd.2 hch.2
        have hQ'_u : Q'.u = y₀ := rfl
        have hQ'_v : Q'.v = Q₀.v := by
          have hl : Q₀.walk.support.getLast? = some Q₀.v := by
            rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]
          rw [h_sup, List.getLast?_eq_some_getLast (by simp),
            List.getLast_cons (by simp)] at hl
          exact Option.some.inj hl
        have hQ'_disj_E₀ : Disjoint Q'.graph E₀ := by
          rw [disjoint_iff_inf_le]
          intro a b ⟨h1, h2⟩
          rw [simplePath_graph_adj_iff_memConsecSym, SimplePath.ofList_support] at h1
          rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h2
          have hx_mem : x ∈ y₀ :: rest₀ := by
            rcases Sym2.eq_iff.mp h2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (mem_of_memConsecSym h1).1
            · exact (mem_of_memConsecSym h1).2
          exact hnd.1 hx_mem
        have hQ'_sup_E₀ : Q'.graph ⊔ E₀ = (P i₀).graph := by
          rw [← hQ₀_graph]
          ext a b
          rw [sup_adj, simplePath_graph_adj_iff_memConsecSym, SimplePath.ofList_support,
            simplePath_graph_adj_iff_memConsecSym, h_sup, memConsecSym,
            SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
          constructor
          · rintro (h1 | ⟨h2, _⟩)
            · exact Or.inr h1
            · exact Or.inl h2
          · rintro (h2 | h1)
            · refine Or.inr ⟨h2, ?_⟩
              intro hab_eq
              subst hab_eq
              rcases Sym2.eq_iff.mp h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact hxy₀_ne (h1'.symm.trans h2')
              · exact hxy₀_ne (h2'.symm.trans h1')
            · exact Or.inl h1
        have hQ'_le_i₀ : Q'.graph ≤ (P i₀).graph := le_sup_left.trans_eq hQ'_sup_E₀
        let P₁ : Fin t → SimplePath G := Function.update P i₀ Q'
        have hP₁_disj : Pairwise (fun i j ↦ Disjoint (P₁ i).graph (P₁ j).graph) := by
          intro i j hne
          dsimp [P₁]
          by_cases hi : i = i₀ <;> by_cases hj : j = i₀
          · exact False.elim (hne (hi.trans hj.symm))
          · subst i
            rw [Function.update_self, Function.update_of_ne hj]
            exact (hP_disj hne).mono_left hQ'_le_i₀
          · subst j
            rw [Function.update_of_ne hi, Function.update_self]
            exact (hP_disj hne).mono_right hQ'_le_i₀
          · rw [Function.update_of_ne hi, Function.update_of_ne hj]
            exact hP_disj hne
        -- Endpoint multiplicity comparison between `P₁` and `P`!
        have hv_ne_x : Q₀.v ≠ x := fun hEq ↦ Q₀.ne_endpoints (hQ₀_u.trans hEq.symm)
        have hv_ne_y₀ : Q₀.v ≠ y₀ := fun hEq ↦ Q'.ne_endpoints (hQ'_u.trans (hQ'_v.trans hEq).symm)
        have hpot_dec : (∑ z : V, (endMult P₁ z - r)) + 1 = ∑ z : V, (endMult P z - r) := by
          have hsplit_card : ∀ z : V,
              endMult P z =
                ((Finset.univ.erase i₀).filter (fun i ↦ z = (P i).u ∨ z = (P i).v)).card +
                (if z = x ∨ z = Q₀.v then 1 else 0) ∧
              endMult P₁ z =
                ((Finset.univ.erase i₀).filter (fun i ↦ z = (P i).u ∨ z = (P i).v)).card +
                (if z = y₀ ∨ z = Q₀.v then 1 else 0) := by
            intro z
            have huniv : (Finset.univ : Finset (Fin t)) = insert i₀ (Finset.univ.erase i₀) :=
              (Finset.insert_erase (Finset.mem_univ i₀)).symm
            have herase_eq :
                (Finset.univ.erase i₀).filter (fun i ↦ z = (P₁ i).u ∨ z = (P₁ i).v) =
                (Finset.univ.erase i₀).filter (fun i ↦ z = (P i).u ∨ z = (P i).v) := by
              refine Finset.filter_congr fun i hi ↦ ?_
              dsimp only [P₁]
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            have hi₀_P : (z = (P i₀).u ∨ z = (P i₀).v) ↔ (z = x ∨ z = Q₀.v) := by
              rw [← hQ₀_ends z, hQ₀_u]
            have hi₀_P₁ : (z = (P₁ i₀).u ∨ z = (P₁ i₀).v) ↔ (z = y₀ ∨ z = Q₀.v) := by
              simp only [P₁, Function.update_self, hQ'_u, hQ'_v]
            constructor
            · simp only [endMult]
              conv_lhs => rw [huniv, Finset.filter_insert]
              by_cases h1 : z = (P i₀).u ∨ z = (P i₀).v
              · rw [if_pos h1, if_pos (hi₀_P.mp h1),
                  Finset.card_insert_of_notMem (fun hm ↦
                    (Finset.notMem_erase i₀ _) (Finset.mem_of_mem_filter _ hm))]
              · rw [if_neg h1, if_neg (fun h2 ↦ h1 (hi₀_P.mpr h2)), Nat.add_zero]
            · simp only [endMult]
              conv_lhs => rw [huniv, Finset.filter_insert]
              by_cases h1 : z = (P₁ i₀).u ∨ z = (P₁ i₀).v
              · rw [if_pos h1, if_pos (hi₀_P₁.mp h1),
                  Finset.card_insert_of_notMem (fun hm ↦
                    (Finset.notMem_erase i₀ _) (Finset.mem_of_mem_filter _ hm)), herase_eq]
              · rw [if_neg h1, if_neg (fun h2 ↦ h1 (hi₀_P₁.mpr h2)), Nat.add_zero, herase_eq]
          have hterm_x : (endMult P₁ x - r) + 1 = endMult P x - r := by
            have ⟨h1, h2⟩ := hsplit_card x
            rw [if_pos (Or.inl rfl)] at h1
            rw [if_neg (fun h ↦ h.elim (fun ha ↦ hxy₀_ne ha) (fun hb ↦ hv_ne_x hb.symm))] at h2
            omega
          have hterm_other : ∀ z : V, z ≠ x → endMult P₁ z - r = endMult P z - r := by
            intro z hzx
            have ⟨h1, h2⟩ := hsplit_card z
            by_cases hzy : z = y₀
            · subst z
              rw [if_neg (fun h ↦ h.elim (fun ha ↦ hzx ha) (fun hb ↦ hv_ne_y₀ hb.symm))] at h1
              rw [if_pos (Or.inl rfl)] at h2
              omega
            · have heq_if : (z = y₀ ∨ z = Q₀.v) ↔ (z = x ∨ z = Q₀.v) := by
                simp [hzx, hzy]
              by_cases hvz : z = Q₀.v
              · rw [if_pos (Or.inr hvz)] at h1 h2; omega
              · rw [if_neg (by simp [hzx, hvz])] at h1
                rw [if_neg (by simp [hzy, hvz])] at h2
                omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          have hsum_er :
              ∑ z ∈ Finset.univ.erase x, (endMult P₁ z - r) =
              ∑ z ∈ Finset.univ.erase x, (endMult P z - r) :=
            Finset.sum_congr rfl (fun z hz ↦ hterm_other z (Finset.ne_of_mem_erase hz))
          rw [hsum_er]
          omega
        obtain ⟨t', P', G_ex₁, ht'_le, hP'_disj, hdisj_ex₁, hsup_ex₁, hdec_ex₁, hsupp₁, hall₁⟩ :=
          ih (M - 1) (by omega) ht_le P₁ hP₁_disj (by omega)
        have hE₀_disj_P₁ : Disjoint (⨆ i, (P₁ i).graph) E₀ := by
          rw [disjoint_iff_inf_le]
          intro a b ⟨h1, h2⟩
          rw [iSup_adj] at h1
          obtain ⟨i, hi⟩ := h1
          by_cases hEq : i = i₀
          · subst i
            simp only [P₁, Function.update_self] at hi
            exact disjoint_iff_inf_le.mp hQ'_disj_E₀ ⟨hi, h2⟩
          · simp only [P₁, Function.update_of_ne hEq] at hi
            exact disjoint_iff_inf_le.mp (hP_disj hEq) ⟨hi, hE₀_le_i₀ h2⟩
        have hE₀_disj_P' : Disjoint (⨆ k, (P' k).graph) E₀ :=
          hE₀_disj_P₁.mono_left (le_sup_left.trans_eq hsup_ex₁)
        have hE₀_disj_ex₁ : Disjoint G_ex₁ E₀ :=
          hE₀_disj_P₁.mono_left (le_sup_right.trans_eq hsup_ex₁)
        refine ⟨t', P', G_ex₁ ⊔ E₀, ht'_le, hP'_disj, ?_, ?_, ?_, ?_, hall₁⟩
        · rw [disjoint_iff_inf_le]
          intro a b ⟨h1, h2⟩
          rcases h2 with h2a | h2b
          · exact disjoint_iff_inf_le.mp hdisj_ex₁ ⟨h1, h2a⟩
          · exact disjoint_iff_inf_le.mp hE₀_disj_P' ⟨h1, h2b⟩
        · calc
            (⨆ k, (P' k).graph) ⊔ (G_ex₁ ⊔ E₀)
              = ((⨆ k, (P' k).graph) ⊔ G_ex₁) ⊔ E₀ := (sup_assoc _ _ _).symm
            _ = (⨆ i, (P₁ i).graph) ⊔ E₀ := by rw [hsup_ex₁]
            _ = ⨆ i, (P i).graph := by
              ext a b
              simp only [sup_adj, iSup_adj]
              constructor
              · rintro (⟨i, hi⟩ | he₀)
                · by_cases hEq : i = i₀
                  · subst i
                    simp only [P₁, Function.update_self] at hi
                    exact ⟨i₀, hQ'_le_i₀ hi⟩
                  · simp only [P₁, Function.update_of_ne hEq] at hi
                    exact ⟨i, hi⟩
                · exact ⟨i₀, hE₀_le_i₀ he₀⟩
              · rintro ⟨i, hi⟩
                by_cases hEq : i = i₀
                · subst i
                  rw [← hQ'_sup_E₀, sup_adj] at hi
                  rcases hi with hq | he₀
                  · refine Or.inl ⟨i₀, ?_⟩
                    simpa [P₁] using hq
                  · exact Or.inr he₀
                · refine Or.inl ⟨i, ?_⟩
                  simpa [P₁, hEq] using hi
        · exact (hdec_ex₁.sup_disjoint hE₀_disj_ex₁ hE₀_dec).mono (by omega)
        · intro i'
          obtain ⟨i, hi⟩ := hsupp₁ i'
          by_cases hEq : i = i₀
          · subst i
            refine ⟨i₀, fun z hz ↦ ?_⟩
            have hP₁_eq : P₁ i₀ = Q' := Function.update_self i₀ Q' P
            have hz₁ : z ∈ Q'.walk.support := hP₁_eq ▸ hi z hz
            rw [SimplePath.ofList_support] at hz₁
            exact hQ₀_supp_sub z (h_sup ▸ List.mem_cons_of_mem x hz₁)
          · refine ⟨i, fun z hz ↦ ?_⟩
            have hz₁ : z ∈ (P₁ i).walk.support := hi z hz
            dsimp only [P₁] at hz₁
            rwa [Function.update_of_ne hEq] at hz₁

open scoped Classical in
/-- **Parametric Sparse-Endpoint Path-and-Edge Decomposition**:
Given any edge-disjoint path family `P₀ : Fin h → SimplePath G` covering `G` and any threshold
`r ≥ 1` with `2 * h < r * r`, peels at most `2 * h` single edges into `G_extra` so every vertex
has endpoint multiplicity `≤ r` in the remaining `t ≤ h` simple paths. -/
theorem exists_sparse_path_edge_decomp_of_paths {V : Type*} [Fintype V]
    {G : SimpleGraph V} {h : ℕ} (P₀ : Fin h → SimplePath G)
    (hP₀_disj : Pairwise (fun i j ↦ Disjoint (P₀ i).graph (P₀ j).graph))
    (hP₀_sup : (⨆ i, (P₀ i).graph) = G)
    {r : ℕ} (hr_pos : 1 ≤ r) (hr_sq : 2 * h < r * r) :
    ∃ (t : ℕ) (P : Fin t → SimplePath G) (G_extra : SimpleGraph V),
      t ≤ h ∧
      Pairwise (fun i j ↦ Disjoint (P i).graph (P j).graph) ∧
      Disjoint (⨆ i, (P i).graph) G_extra ∧
      (⨆ i, (P i).graph) ⊔ G_extra = G ∧
      HasCycleEdgeDecomp G_extra (2 * h) ∧
      (∀ i' : Fin t, ∃ i : Fin h, ∀ z ∈ (P i').walk.support, z ∈ (P₀ i).walk.support) ∧
      ∀ v : V,
        ((Finset.univ : Finset (Fin t)).filter (fun i ↦ v = (P i).u ∨ v = (P i).v)).card ≤ r := by
  have hpot_le : (∑ z : V, (endMult P₀ z - r)) ≤ 2 * h := by
    calc
      ∑ z : V, (endMult P₀ z - r) ≤ ∑ z : V, endMult P₀ z :=
        Finset.sum_le_sum (fun _ _ ↦ Nat.sub_le _ _)
      _ = 2 * h := sum_endMult P₀
  obtain ⟨t, P, G_extra, ht, hdisj, hdisj_ex, hsup_ex, hdec_ex, hsupp, hall⟩ :=
    sparse_endMult_peel_loop hr_pos hr_sq (2 * h) le_rfl P₀ hP₀_disj hpot_le
  exact ⟨t, P, G_extra, ht, hdisj, hdisj_ex, hsup_ex.trans hP₀_sup, hdec_ex, hsupp, hall⟩

open scoped Classical in
/-- **Conlon–Fox–Sudakov Sparse-Endpoint Decomposition (`exists_sparse_path_edge_decomp`)**:
Every finite simple graph `G` on `V` decomposes edge-disjointly into `t ≤ Fintype.card V`
pairwise edge-disjoint `SimplePath G`s of per-vertex endpoint multiplicity at most
`Nat.sqrt (2 * Fintype.card V) + 1`, plus a subgraph `G_extra` admitting a cycle/edge
decomposition of size at most `2 * Fintype.card V`. -/
theorem exists_sparse_path_edge_decomp {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ (t : ℕ) (P : Fin t → SimplePath G) (G_extra : SimpleGraph V),
      t ≤ Fintype.card V ∧
      Pairwise (fun i j ↦ Disjoint (P i).graph (P j).graph) ∧
      Disjoint (⨆ i, (P i).graph) G_extra ∧
      (⨆ i, (P i).graph) ⊔ G_extra = G ∧
      HasCycleEdgeDecomp G_extra (2 * Fintype.card V) ∧
      ∀ v : V,
        ((Finset.univ : Finset (Fin t)).filter (fun i ↦ v = (P i).u ∨ v = (P i).v)).card ≤
          Nat.sqrt (2 * Fintype.card V) + 1 := by
  obtain ⟨h, P₀, hh_le, hP₀_disj, hP₀_sup⟩ := exists_path_decomp_le_card G
  let r := Nat.sqrt (2 * Fintype.card V) + 1
  have hr_pos : 1 ≤ r := Nat.le_add_left 1 _
  have hr_sq : 2 * h < r * r := by
    have h1 : 2 * h ≤ 2 * Fintype.card V := Nat.mul_le_mul_left 2 hh_le
    have h2 : 2 * Fintype.card V < r * r := Nat.lt_succ_sqrt (2 * Fintype.card V)
    exact lt_of_le_of_lt h1 h2
  obtain ⟨t, P, G_extra, ht_le, hdisj, hdisj_ex, hsup_ex, hdec_ex, _, hall⟩ :=
    exists_sparse_path_edge_decomp_of_paths P₀ hP₀_disj hP₀_sup hr_pos hr_sq
  exact ⟨t, P, G_extra, ht_le.trans hh_le, hdisj, hdisj_ex, hsup_ex,
    hdec_ex.mono (Nat.mul_le_mul_left 2 hh_le), hall⟩

/- Section 4: Complete Bipartite Hamilton-Cycle Decomposition (`completeBipartiteOn`) -/

/-- Complete bipartite graph on ambient vertex type `V` between `U` and `S`. -/
def completeBipartiteOn {V : Type*} (U S : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x ∈ U ∧ y ∈ S) ∨ (x ∈ S ∧ y ∈ U))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩)
    (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma completeBipartiteOn_adj {V : Type*} (U S : Finset V) (x y : V) :
    (completeBipartiteOn U S).Adj x y ↔ x ≠ y ∧ ((x ∈ U ∧ y ∈ S) ∨ (x ∈ S ∧ y ∈ U)) := Iff.rfl

lemma completeBipartiteOn_symm {V : Type*} (U S : Finset V) :
    completeBipartiteOn U S = completeBipartiteOn S U := by
  ext x y
  simp [or_comm]

lemma completeBipartiteOn_empty_right {V : Type*} (U : Finset V) :
    completeBipartiteOn U ∅ = ⊥ := by
  ext x y
  simp

/-- Canonical complete bipartite graph on `Fin m ⊕ Fin m`. -/
private def completeBipartiteSum (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj a b := (∃ x y, a = Sum.inl x ∧ b = Sum.inr y) ∨ (∃ x y, a = Sum.inr x ∧ b = Sum.inl y)
  symm := ⟨by
    rintro a b (⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩)
    · exact Or.inr ⟨y, x, rfl, rfl⟩
    · exact Or.inl ⟨y, x, rfl, rfl⟩⟩
  loopless := ⟨by
    rintro a (⟨x, y, h1, h2⟩ | ⟨x, y, h1, h2⟩) <;> simp [h1] at h2⟩

@[simp]
private lemma completeBipartiteSum_adj (m : ℕ) (a b : Fin m ⊕ Fin m) :
    (completeBipartiteSum m).Adj a b ↔
      (∃ x y, a = Sum.inl x ∧ b = Sum.inr y) ∨ (∃ x y, a = Sum.inr x ∧ b = Sum.inl y) := Iff.rfl

private def bipYVal (t c k : ℕ) : ℕ :=
  if k ≤ 2 * c then 2 * c - k else 2 * c + 2 * t - k

private def bipEdgeIdx (t x y : ℕ) : ℕ :=
  (if x + y < 2 * t then x + y else x + y - 2 * t) / 2

private lemma bipYVal_lt {t c k : ℕ} (hc : c < t) (hk : k < 2 * t) :
    bipYVal t c k < 2 * t := by
  dsimp [bipYVal]
  split_ifs <;> omega

private lemma bipYVal_inj {t c k₁ k₂ : ℕ} (_hc : c < t) (hk₁ : k₁ < 2 * t) (hk₂ : k₂ < 2 * t)
    (heq : bipYVal t c k₁ = bipYVal t c k₂) : k₁ = k₂ := by
  dsimp [bipYVal] at heq
  split_ifs at heq <;> omega

private lemma bipEdgeIdx_lt {t x y : ℕ} (hx : x < 2 * t) (hy : y < 2 * t) :
    bipEdgeIdx t x y < t := by
  dsimp [bipEdgeIdx]
  split_ifs <;> omega

private lemma bipEdgeIdx_intra {t c k : ℕ} (hc : c < t) (hk : k < 2 * t) :
    bipEdgeIdx t k (bipYVal t c k) = c := by
  dsimp [bipEdgeIdx, bipYVal]
  split_ifs <;> omega

private lemma bipEdgeIdx_inter {t c k : ℕ} (hc : c < t) (hk1 : k + 1 < 2 * t) :
    bipEdgeIdx t (k + 1) (bipYVal t c k) = c := by
  dsimp [bipEdgeIdx, bipYVal]
  split_ifs <;> omega

private lemma bipEdgeIdx_close {t c : ℕ} (hc : c < t) :
    bipEdgeIdx t 0 (bipYVal t c (2 * t - 1)) = c := by
  dsimp [bipEdgeIdx, bipYVal]
  split_ifs <;> omega

private lemma bipEdgeIdx_converse {t c x y : ℕ} (hc : c < t) (hx : x < 2 * t) (hy : y < 2 * t)
    (hidx : bipEdgeIdx t x y = c) :
    y = bipYVal t c x ∨
    (x = 0 ∧ y = bipYVal t c (2 * t - 1)) ∨
    (1 ≤ x ∧ y = bipYVal t c (x - 1)) := by
  dsimp [bipEdgeIdx] at hidx
  dsimp [bipYVal]
  split_ifs at hidx ⊢ <;> omega

private lemma memConsecSym_iff_getElem {α : Type*} :
    ∀ (l : List α) (e : Sym2 α),
      memConsecSym l e ↔ ∃ (i : ℕ) (hi : i + 1 < l.length),
        e = s(l[i]'(Nat.lt_of_succ_lt hi), l[i + 1]'hi)
  | [], _ => by simp [memConsecSym]
  | [_], _ => by simp [memConsecSym]
  | a :: b :: rest, e => by
    simp only [memConsecSym, List.length_cons]
    rw [memConsecSym_iff_getElem (b :: rest) e]
    constructor
    · rintro (heq | ⟨i, hi, heq⟩)
      · exact ⟨0, by simp, heq⟩
      · exact ⟨i + 1, Nat.add_lt_add_right hi 1, heq⟩
    · rintro ⟨_ | i, hi, heq⟩
      · exact Or.inl heq
      · exact Or.inr ⟨i, Nat.lt_of_add_lt_add_right hi, heq⟩

private def bipCycleFn {t : ℕ} (c : Fin t) (i : Fin (4 * t)) : Fin (2 * t) ⊕ Fin (2 * t) :=
  if i.1 % 2 = 0 then
    Sum.inl ⟨i.1 / 2, by omega⟩
  else
    Sum.inr ⟨bipYVal t c.1 (i.1 / 2), bipYVal_lt c.2 (by omega)⟩

open scoped Classical in
/-- `K_{2t, 2t}` on `Fin (2 * t) ⊕ Fin (2 * t)` decomposes into `t` Hamilton cycles for `1 ≤ t`. -/
private lemma completeBipartiteSum_even_decomp {t : ℕ} (ht : 1 ≤ t) :
    HasCycleEdgeDecomp (completeBipartiteSum (2 * t)) t := by
  let L : Fin t → List (Fin (2 * t) ⊕ Fin (2 * t)) := fun c ↦ List.ofFn (bipCycleFn c)
  have hL_len : ∀ c : Fin t, 2 ≤ (L c).length := by
    intro c; simp [L]; omega
  have hL_nd : ∀ c : Fin t, (L c).Nodup := by
    intro c
    rw [List.nodup_ofFn]
    intro i j hij
    dsimp [bipCycleFn] at hij
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;>
      simp only [hi, hj, ↓reduceIte] at hij
    · injection hij with hfin
      have hdiv : i.1 / 2 = j.1 / 2 := congrArg Fin.val hfin
      apply Fin.ext; omega
    · simp at hij
    · simp at hij
    · injection hij with hfin
      have hy : bipYVal t c.1 (i.1 / 2) = bipYVal t c.1 (j.1 / 2) := congrArg Fin.val hfin
      have hdiv := bipYVal_inj c.2 (by omega) (by omega) hy
      apply Fin.ext; omega
  have hL_ch : ∀ c : Fin t, (L c).IsChain (completeBipartiteSum (2 * t)).Adj := by
    intro c
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [L, List.length_ofFn, List.getElem_ofFn] at hi ⊢
    dsimp [bipCycleFn]
    by_cases hpar : i % 2 = 0
    · have hpar1 : (i + 1) % 2 ≠ 0 := by omega
      rw [if_pos hpar, if_neg hpar1]
      exact Or.inl ⟨_, _, rfl, rfl⟩
    · have hpar1 : (i + 1) % 2 = 0 := by omega
      rw [if_neg hpar, if_pos hpar1]
      exact Or.inr ⟨_, _, rfl, rfl⟩
  let P : Fin t → SimplePath (completeBipartiteSum (2 * t)) :=
    fun c ↦ SimplePath.ofList (L c) (hL_len c) (hL_nd c) (hL_ch c)
  have hP_u : ∀ c : Fin t, (P c).u = Sum.inl ⟨0, by omega⟩ := by
    intro c
    have hne : L c ≠ [] := by intro hn; have := hL_len c; simp [hn] at this
    have h0 : (L c)[0]'(by simp [L]; omega) = Sum.inl ⟨0, by omega⟩ := by
      simp [L, bipCycleFn]
    rcases h_l : L c with _ | ⟨hd, tl⟩
    · exact False.elim (hne h_l)
    · have hu_hd : (P c).u = hd := by
        have hh : (L c).head? = some (P c).u := List.head?_eq_some_head hne
        rw [h_l, List.head?_cons] at hh
        exact (Option.some.inj hh).symm
      have h0_hd : (L c)[0]'(by simp [L]; omega) = hd := by simp [h_l]
      exact hu_hd.trans (h0_hd.symm.trans h0)
  have hP_v : ∀ c : Fin t,
      (P c).v = Sum.inr ⟨bipYVal t c.1 (2 * t - 1), bipYVal_lt c.2 (by omega)⟩ := by
    intro c
    have hne : L c ≠ [] := by intro hn; have := hL_len c; simp [hn] at this
    have hlast : (L c).getLast hne = (L c)[(L c).length - 1]'(by
        have := hL_len c; omega) := List.getLast_eq_getElem hne
    have hval : (L c)[(L c).length - 1]'(by have := hL_len c; omega) =
        Sum.inr ⟨bipYVal t c.1 (2 * t - 1), bipYVal_lt c.2 (by omega)⟩ := by
      simp only [L, List.length_ofFn, List.getElem_ofFn, bipCycleFn]
      have hodd : (4 * t - 1) % 2 ≠ 0 := by omega
      have hdiv : (4 * t - 1) / 2 = 2 * t - 1 := by omega
      rw [if_neg hodd]
      congr 1; apply Fin.ext; simp [hdiv]
    exact hlast.trans hval
  have hadj_vu : ∀ c : Fin t, (completeBipartiteSum (2 * t)).Adj (P c).v (P c).u := by
    intro c
    rw [hP_v c, hP_u c]
    exact Or.inr ⟨_, _, rfl, rfl⟩
  let Q : Fin t → SimplePath (completeBipartiteSum (2 * t)) :=
    fun c ↦ SimplePath.ofAdj (hadj_vu c)
  let C : Fin t → SimpleGraph (Fin (2 * t) ⊕ Fin (2 * t)) :=
    fun c ↦ (P c).graph ⊔ (Q c).graph
  -- Characterize edges of `C c`: `Sum.inl x ~ Sum.inr y` iff `bipEdgeIdx t x.1 y.1 = c.1`!
  have hP_idx : ∀ (c : Fin t) (x y : Fin (2 * t)),
      (P c).graph.Adj (Sum.inl x) (Sum.inr y) →
        bipEdgeIdx t x.1 y.1 = c.1 ∧
        ¬ (x.1 = 0 ∧ y.1 = bipYVal t c.1 (2 * t - 1)) := by
    intro c x y hadj
    rw [simplePath_graph_adj_iff_memConsecSym, SimplePath.ofList_support,
      memConsecSym_iff_getElem] at hadj
    obtain ⟨i, hi, heq⟩ := hadj
    simp only [L, List.length_ofFn, List.getElem_ofFn] at hi heq
    by_cases hpar : i % 2 = 0
    · have hpar1 : (i + 1) % 2 ≠ 0 := by omega
      have hdiv1 : (i + 1) / 2 = i / 2 := by omega
      have hk : i / 2 < 2 * t := by omega
      have h0 : bipCycleFn c ⟨i, by omega⟩ = Sum.inl ⟨i / 2, hk⟩ := by
        simp [bipCycleFn, hpar]
      have h1 : bipCycleFn c ⟨i + 1, hi⟩ =
          Sum.inr ⟨bipYVal t c.1 (i / 2), bipYVal_lt c.2 hk⟩ := by
        simp only [bipCycleFn, hpar1, ↓reduceIte]
        congr 1; apply Fin.ext; simp [hdiv1]
      rw [h0, h1] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, _⟩
      · injection hx_eq with hx'
        injection hy_eq with hy'
        have hx_v : x.1 = i / 2 := congrArg Fin.val hx'
        have hy_v : y.1 = bipYVal t c.1 (i / 2) := congrArg Fin.val hy'
        rw [hx_v, hy_v]
        refine ⟨bipEdgeIdx_intra c.2 hk, ?_⟩
        rintro ⟨hi0, hy0⟩
        have := bipYVal_inj c.2 hk (by omega) hy0
        omega
      · simp at hx_eq
    · have hpar1 : (i + 1) % 2 = 0 := by omega
      have hdiv1 : (i + 1) / 2 = i / 2 + 1 := by omega
      have hk1 : i / 2 + 1 < 2 * t := by omega
      have h0 : bipCycleFn c ⟨i, by omega⟩ =
          Sum.inr ⟨bipYVal t c.1 (i / 2), bipYVal_lt c.2 (by omega)⟩ := by
        simp [bipCycleFn, hpar]
      have h1 : bipCycleFn c ⟨i + 1, hi⟩ = Sum.inl ⟨i / 2 + 1, hk1⟩ := by
        simp only [bipCycleFn, hpar1, ↓reduceIte]
        congr 1; apply Fin.ext; simp [hdiv1]
      rw [h0, h1] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hx_eq, _⟩ | ⟨hx_eq, hy_eq⟩
      · simp at hx_eq
      · injection hx_eq with hx'
        injection hy_eq with hy'
        have hx_v : x.1 = i / 2 + 1 := congrArg Fin.val hx'
        have hy_v : y.1 = bipYVal t c.1 (i / 2) := congrArg Fin.val hy'
        rw [hx_v, hy_v]
        exact ⟨bipEdgeIdx_inter c.2 hk1, fun ⟨hcontra, _⟩ ↦ by omega⟩
  have hPQ_disj : ∀ c : Fin t, Disjoint (P c).graph (Q c).graph := by
    intro c
    rw [disjoint_iff_inf_le]
    intro a b ⟨h1, h2⟩
    rw [SimplePath.ofAdj_graph_adj, hP_v c, hP_u c] at h2
    rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hP_idx c _ _ h1.symm).2 ⟨rfl, rfl⟩
    · exact (hP_idx c _ _ h1).2 ⟨rfl, rfl⟩
  have hC_dec : ∀ c : Fin t, HasCycleEdgeDecomp (C c) 1 := by
    intro c
    refine SimplePath.close_cycle (P c) (Q c) rfl rfl (hPQ_disj c) ?_
    intro z _ hzQ
    simp only [Q, SimplePath.ofAdj_support, List.mem_cons, List.not_mem_nil, or_false] at hzQ
    exact hzQ.symm
  have hC_char : ∀ (c : Fin t) (x y : Fin (2 * t)),
      (C c).Adj (Sum.inl x) (Sum.inr y) ↔ bipEdgeIdx t x.1 y.1 = c.1 := by
    intro c x y
    simp only [C, sup_adj]
    constructor
    · rintro (hp | hq)
      · exact (hP_idx c x y hp).1
      · rw [SimplePath.ofAdj_graph_adj, hP_v c, hP_u c] at hq
        rcases Sym2.eq_iff.mp hq with ⟨hcontra, _⟩ | ⟨hy_eq, hx_eq⟩
        · simp at hcontra
        · injection hx_eq with hx'
          injection hy_eq with hy'
          rw [congrArg Fin.val hx', congrArg Fin.val hy']
          exact bipEdgeIdx_close c.2
    · intro hidx
      rcases bipEdgeIdx_converse c.2 x.2 y.2 hidx with hy_eq | ⟨hx0, hy_eq⟩ | ⟨hx1, hy_eq⟩
      · left
        rw [simplePath_graph_adj_iff_memConsecSym, SimplePath.ofList_support,
          memConsecSym_iff_getElem]
        refine ⟨2 * x.1, by simp [L]; omega, ?_⟩
        simp only [L, List.getElem_ofFn, bipCycleFn]
        have hev : (2 * x.1) % 2 = 0 := by omega
        have hodd : (2 * x.1 + 1) % 2 ≠ 0 := by omega
        have hdiv0 : (2 * x.1) / 2 = x.1 := by omega
        have hdiv1 : (2 * x.1 + 1) / 2 = x.1 := by omega
        rw [if_pos hev, if_neg hodd]
        apply Sym2.eq_iff.mpr; left
        constructor <;> congr 1 <;> apply Fin.ext <;> simp [hdiv0, hdiv1, hy_eq]
      · right
        rw [SimplePath.ofAdj_graph_adj, hP_v c, hP_u c]
        apply Sym2.eq_iff.mpr; right
        constructor <;> congr 1 <;> apply Fin.ext <;> simp [hx0, hy_eq]
      · left
        rw [simplePath_graph_adj_iff_memConsecSym, SimplePath.ofList_support,
          memConsecSym_iff_getElem]
        refine ⟨2 * (x.1 - 1) + 1, by simp [L]; omega, ?_⟩
        simp only [L, List.getElem_ofFn, bipCycleFn]
        have hodd : (2 * (x.1 - 1) + 1) % 2 ≠ 0 := by omega
        have hev : (2 * (x.1 - 1) + 1 + 1) % 2 = 0 := by omega
        have hdiv0 : (2 * (x.1 - 1) + 1) / 2 = x.1 - 1 := by omega
        have hdiv1 : (2 * (x.1 - 1) + 1 + 1) / 2 = x.1 := by omega
        rw [if_neg hodd, if_pos hev]
        apply Sym2.eq_iff.mpr; right
        constructor <;> congr 1 <;> apply Fin.ext <;> simp [hdiv0, hdiv1, hy_eq]
  have hC_disj : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint C := by
    intro c₁ _ c₂ _ hne
    show Disjoint (C c₁) (C c₂)
    rw [disjoint_iff_inf_le]
    intro a b ⟨h1, h2⟩
    have hb_le : (C c₁).Adj a b → (completeBipartiteSum (2 * t)).Adj a b := by
      rintro (hp | hq)
      · exact (P c₁).graph_le hp
      · exact (Q c₁).graph_le hq
    rcases hb_le h1 with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
    · have hc1 := (hC_char c₁ x y).mp h1
      have hc2 := (hC_char c₂ x y).mp h2
      exact hne (Fin.ext (hc1.symm.trans hc2))
    · have hc1 := (hC_char c₁ y x).mp h1.symm
      have hc2 := (hC_char c₂ y x).mp h2.symm
      exact hne (Fin.ext (hc1.symm.trans hc2))
  have hC_sup : (⨆ c ∈ (Finset.univ : Finset (Fin t)), C c) = completeBipartiteSum (2 * t) := by
    ext a b
    simp only [Finset.mem_univ, iSup_pos, iSup_adj]
    constructor
    · rintro ⟨c, hp | hq⟩
      · exact (P c).graph_le hp
      · exact (Q c).graph_le hq
    · rintro (⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩)
      · exact ⟨⟨bipEdgeIdx t x.1 y.1, bipEdgeIdx_lt x.2 y.2⟩, (hC_char _ x y).mpr rfl⟩
      · refine ⟨⟨bipEdgeIdx t y.1 x.1, bipEdgeIdx_lt y.2 x.2⟩, ?_⟩
        exact ((hC_char _ y x).mpr rfl).symm
  have hbi := HasCycleEdgeDecomp.biSup_disjoint Finset.univ C (fun _ ↦ 1) hC_disj
    (fun c _ ↦ hC_dec c)
  rw [hC_sup] at hbi
  simpa using hbi

open scoped Classical in
/-- Disjoint `A, B : Finset V` with `A.card = 2 * t` and `B.card = 2 * t` satisfy
`HasCycleEdgeDecomp (completeBipartiteOn A B) t`. -/
lemma completeBipartiteOn_even_eq {V : Type*} [Fintype V] {A B : Finset V}
    (hdisj : Disjoint A B) {t : ℕ} (hA : A.card = 2 * t) (hB : B.card = 2 * t) :
    HasCycleEdgeDecomp (completeBipartiteOn A B) t := by
  by_cases ht0 : t = 0
  · subst ht0
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA0
    rw [completeBipartiteOn_symm, completeBipartiteOn_empty_right]
    exact HasCycleEdgeDecomp.bot
  have ht : 1 ≤ t := Nat.pos_of_ne_zero ht0
  let eA : Fin (2 * t) ≃ ↥A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let eB : Fin (2 * t) ≃ ↥B := (Fintype.equivFinOfCardEq (by simp [hB])).symm
  let emb : Fin (2 * t) ⊕ Fin (2 * t) ↪ V :=
    ⟨fun s ↦ match s with | Sum.inl x => (eA x).1 | Sum.inr y => (eB y).1, by
      rintro (x₁ | y₁) (x₂ | y₂) hEq
      · exact congrArg Sum.inl (eA.injective (Subtype.ext hEq))
      · dsimp only at hEq
        have hm : (eB y₂).1 ∈ B := (eB y₂).2
        rw [← hEq] at hm
        exact False.elim (Finset.disjoint_left.mp hdisj (eA x₁).2 hm)
      · dsimp only at hEq
        have hm : (eA x₂).1 ∈ A := (eA x₂).2
        rw [← hEq] at hm
        exact False.elim (Finset.disjoint_left.mp hdisj hm (eB y₁).2)
      · exact congrArg Sum.inr (eB.injective (Subtype.ext hEq))⟩
  have hmap_eq : (completeBipartiteSum (2 * t)).map emb = completeBipartiteOn A B := by
    ext u v
    rw [SimpleGraph.map_adj, completeBipartiteOn_adj]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      have hne : emb a ≠ emb b := fun hEq ↦
        (completeBipartiteSum (2 * t)).ne_of_adj hab (emb.injective hEq)
      rcases hab with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
      · exact ⟨hne, Or.inl ⟨(eA x).2, (eB y).2⟩⟩
      · exact ⟨hne, Or.inr ⟨(eB x).2, (eA y).2⟩⟩
    · rintro ⟨_, ⟨huA, hvB⟩ | ⟨huB, hvA⟩⟩
      · exact ⟨Sum.inl (eA.symm ⟨u, huA⟩), Sum.inr (eB.symm ⟨v, hvB⟩),
          Or.inl ⟨_, _, rfl, rfl⟩,
          by dsimp [emb]; exact congrArg Subtype.val (eA.apply_symm_apply ⟨u, huA⟩),
          by dsimp [emb]; exact congrArg Subtype.val (eB.apply_symm_apply ⟨v, hvB⟩)⟩
      · exact ⟨Sum.inr (eB.symm ⟨u, huB⟩), Sum.inl (eA.symm ⟨v, hvA⟩),
          Or.inr ⟨_, _, rfl, rfl⟩,
          by dsimp [emb]; exact congrArg Subtype.val (eB.apply_symm_apply ⟨u, huB⟩),
          by dsimp [emb]; exact congrArg Subtype.val (eA.apply_symm_apply ⟨v, hvA⟩)⟩
  rw [← hmap_eq]
  exact (completeBipartiteSum_even_decomp ht).map_emb emb

open scoped Classical in
/-- Edge-count bound on `completeBipartiteOn U S` (`card ≤ U.card * S.card`). -/
private lemma completeBipartiteOn_card_edges_le {V : Type*} [Fintype V] (U S : Finset V) :
    (completeBipartiteOn U S).edgeFinset.card ≤ U.card * S.card := by
  let f : U ×ˢ S → Sym2 V := fun p ↦ s(p.1.1, p.1.2)
  have hsub : (completeBipartiteOn U S).edgeFinset ⊆
      (U ×ˢ S).image (fun p : V × V ↦ s(p.1, p.2)) := by
    intro e he
    induction e with
    | h x y =>
      rw [mem_edgeFinset, mem_edgeSet, completeBipartiteOn_adj] at he
      rcases he.2 with ⟨hxU, hyS⟩ | ⟨hxS, hyU⟩
      · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxU, hyS⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hyU, hxS⟩, Sym2.eq_swap⟩
  calc
    (completeBipartiteOn U S).edgeFinset.card
      ≤ ((U ×ˢ S).image (fun p : V × V ↦ s(p.1, p.2))).card := Finset.card_le_card hsub
    _ ≤ (U ×ˢ S).card := Finset.card_image_le
    _ = U.card * S.card := Finset.card_product U S

open scoped Classical in
private lemma completeBipartiteOn_split_left {V : Type*} {A₁ A₂ B : Finset V}
    (hdisj12 : Disjoint A₁ A₂) (hdisjB : Disjoint (A₁ ∪ A₂) B) :
    Disjoint (completeBipartiteOn A₁ B) (completeBipartiteOn A₂ B) ∧
    completeBipartiteOn A₁ B ⊔ completeBipartiteOn A₂ B = completeBipartiteOn (A₁ ∪ A₂) B := by
  have hdisj1B : Disjoint A₁ B := Disjoint.mono_left Finset.subset_union_left hdisjB
  have hdisj2B : Disjoint A₂ B := Disjoint.mono_left Finset.subset_union_right hdisjB
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    intro x y ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    rcases h1 with ⟨hx1, _⟩ | ⟨hxB, hy1⟩ <;> rcases h2 with ⟨hx2, hyB⟩ | ⟨hxB2, hy2⟩
    · exact Finset.disjoint_left.mp hdisj12 hx1 hx2
    · exact Finset.disjoint_left.mp hdisj1B hx1 hxB2
    · exact Finset.disjoint_left.mp hdisj2B hx2 hxB
    · exact Finset.disjoint_left.mp hdisj12 hy1 hy2
  · ext x y
    simp only [sup_adj, completeBipartiteOn_adj, Finset.mem_union]
    tauto

open scoped Classical in
/-- Peeling `q` blocks of size `2 * t` from `U` against `B` (`B.card = 2 * t`, `1 ≤ t`) yields
`q * t` cycles plus a remainder `U_rem ⊆ U` of size `U.card % (2 * t)`. -/
private lemma completeBipartiteOn_even_div {V : Type*} [Fintype V] {B : Finset V}
    {t : ℕ} (ht : 1 ≤ t) (hB : B.card = 2 * t) :
    ∀ (q : ℕ) (U : Finset V), Disjoint U B → U.card / (2 * t) = q →
      ∃ U_rem : Finset V,
        U_rem ⊆ U ∧
        U_rem.card = U.card % (2 * t) ∧
        ∃ G_blocks : SimpleGraph V,
          Disjoint G_blocks (completeBipartiteOn U_rem B) ∧
          G_blocks ⊔ completeBipartiteOn U_rem B = completeBipartiteOn U B ∧
          HasCycleEdgeDecomp G_blocks (q * t) := by
  intro q
  induction q with
  | zero =>
    intro U _ hdiv0
    refine ⟨U, Finset.Subset.refl U, ?_, ⊥, disjoint_bot_left, by simp,
      HasCycleEdgeDecomp.bot.mono (by simp)⟩
    have hlt : U.card < 2 * t := Nat.lt_of_div_eq_zero (by omega) hdiv0
    exact (Nat.mod_eq_of_lt hlt).symm
  | succ q ih =>
    intro U hdisjUB hdiv
    have hge : 2 * t ≤ U.card := by
      by_contra hlt
      push Not at hlt
      have := Nat.div_eq_of_lt hlt
      omega
    obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq hge
    let U' := U \ A₁
    have hdisj_A₁_U' : Disjoint A₁ U' := disjoint_sdiff_self_right
    have hunion_A₁_U' : A₁ ∪ U' = U := Finset.union_sdiff_of_subset hA₁_sub
    have hU'_card : U'.card + 2 * t = U.card := by
      have hc := Finset.card_union_of_disjoint hdisj_A₁_U'
      rw [hunion_A₁_U', hA₁_card] at hc
      omega
    have hU'_div : U'.card / (2 * t) = q := by
      have hd := Nat.add_mul_div_right U'.card 1 (by omega : 0 < 2 * t)
      simp only [one_mul, hU'_card] at hd
      omega
    have hU'_mod : U'.card % (2 * t) = U.card % (2 * t) := by
      have hm := Nat.add_mul_mod_self_right U'.card 1 (2 * t)
      simpa [hU'_card] using hm.symm
    obtain ⟨U_rem, hrem_sub, hrem_card, G_b', hdisj_b', hsup_b', hdec_b'⟩ :=
      ih U' (Disjoint.mono_left Finset.sdiff_subset hdisjUB) hU'_div
    obtain ⟨hdisj_top, hsup_top⟩ :=
      completeBipartiteOn_split_left hdisj_A₁_U' (hunion_A₁_U'.symm ▸ hdisjUB)
    rw [hunion_A₁_U'] at hsup_top
    have hdec_A₁ : HasCycleEdgeDecomp (completeBipartiteOn A₁ B) t :=
      completeBipartiteOn_even_eq (Disjoint.mono_left hA₁_sub hdisjUB) hA₁_card hB
    have hA₁_disj_b' : Disjoint (completeBipartiteOn A₁ B) G_b' :=
      hdisj_top.mono_right (le_sup_left.trans_eq hsup_b')
    have hA₁_disj_rem : Disjoint (completeBipartiteOn A₁ B) (completeBipartiteOn U_rem B) :=
      hdisj_top.mono_right (le_sup_right.trans_eq hsup_b')
    refine ⟨U_rem, hrem_sub.trans Finset.sdiff_subset, hrem_card.trans hU'_mod,
      completeBipartiteOn A₁ B ⊔ G_b', ?_, ?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      intro x y ⟨h1, h2⟩
      rcases h1 with h1a | h1b
      · exact disjoint_iff_inf_le.mp hA₁_disj_rem ⟨h1a, h2⟩
      · exact disjoint_iff_inf_le.mp hdisj_b' ⟨h1b, h2⟩
    · rw [sup_assoc, hsup_b', hsup_top]
    · exact (hdec_A₁.sup_disjoint hA₁_disj_b' hdec_b').mono (by ring_nf; omega)

open scoped Classical in
/-- **Quadratic-Slack Complete Bipartite Decomposition (`completeBipartite_decomp_sq`)**:
For disjoint `U, S : Finset V`, `completeBipartiteOn U S` decomposes into at most
`3 * U.card / 2 + S.card ^ 2` cycles and single edges. -/
theorem completeBipartite_decomp_sq {V : Type*} [Fintype V] {U S : Finset V}
    (hdisj : Disjoint U S) :
    HasCycleEdgeDecomp (completeBipartiteOn U S) (3 * U.card / 2 + S.card ^ 2) := by
  by_cases hS1 : S.card ≤ 1
  · have hed := completeBipartiteOn_card_edges_le U S
    have hmul_le : U.card * S.card ≤ 3 * U.card / 2 + S.card ^ 2 := by
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [h0]; simp
      · have hs1 : S.card = 1 := by omega
        rw [hs1]; simp; omega
    exact (HasCycleEdgeDecomp.of_card_edgeFinset _).mono (hed.trans hmul_le)
  push Not at hS1
  let t := S.card / 2
  have ht : 1 ≤ t := by omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq (s := S) (n := 2 * t) (by omega)
  let S₁ := S \ S₀
  have hdisj_S₀₁ : Disjoint S₀ S₁ := disjoint_sdiff_self_right
  have hS_union : S₀ ∪ S₁ = S := Finset.union_sdiff_of_subset hS₀_sub
  have hS₁_card : S₁.card ≤ 1 := by
    have hc := Finset.card_union_of_disjoint hdisj_S₀₁
    rw [hS_union, hS₀_card] at hc
    omega
  obtain ⟨hdisj_S, hsup_S⟩ :=
    completeBipartiteOn_split_left hdisj_S₀₁ (hS_union.symm ▸ hdisj.symm)
  rw [hS_union, completeBipartiteOn_symm S₀ U, completeBipartiteOn_symm S₁ U,
    completeBipartiteOn_symm S U] at hsup_S
  rw [completeBipartiteOn_symm S₀ U, completeBipartiteOn_symm S₁ U] at hdisj_S
  -- Decompose `completeBipartiteOn U S₁` into `≤ U.card` single edges.
  have hdec_S₁ : HasCycleEdgeDecomp (completeBipartiteOn U S₁) U.card := by
    have hed := completeBipartiteOn_card_edges_le U S₁
    have hle : U.card * S₁.card ≤ U.card := by
      calc
        U.card * S₁.card ≤ U.card * 1 := Nat.mul_le_mul_left _ hS₁_card
        _ = U.card := Nat.mul_one _
    exact (HasCycleEdgeDecomp.of_card_edgeFinset _).mono (hed.trans hle)
  -- Decompose `completeBipartiteOn U S₀` via `completeBipartiteOn_even_div`!
  let q := U.card / (2 * t)
  obtain ⟨U_rem, _, hrem_card, G_b, hdisj_b, hsup_b, hdec_b⟩ :=
    completeBipartiteOn_even_div ht hS₀_card q U (Disjoint.mono_right hS₀_sub hdisj) rfl
  have hrem_lt : U_rem.card < 2 * t := by
    rw [hrem_card]
    exact Nat.mod_lt U.card (by omega)
  have hdec_rem : HasCycleEdgeDecomp (completeBipartiteOn U_rem S₀) (S.card ^ 2) := by
    have hed := completeBipartiteOn_card_edges_le U_rem S₀
    have hle : U_rem.card * S₀.card ≤ S.card ^ 2 := by
      rw [hS₀_card, sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact (HasCycleEdgeDecomp.of_card_edgeFinset _).mono (hed.trans hle)
  have hdec_S₀ : HasCycleEdgeDecomp (completeBipartiteOn U S₀) (q * t + S.card ^ 2) := by
    rw [← hsup_b]
    exact hdec_b.sup_disjoint hdisj_b hdec_rem
  have hqt_le : q * t ≤ U.card / 2 := by
    have hmul : q * (2 * t) ≤ U.card := Nat.div_mul_le_self U.card (2 * t)
    have heq : q * (2 * t) = 2 * (q * t) := by ring
    omega
  rw [← hsup_S]
  exact (hdec_S₀.sup_disjoint hdisj_S hdec_S₁).mono (by omega)

open scoped Classical in
/-- **Linear Complete Bipartite Decomposition (`completeBipartite_decomp`)**:
For disjoint `U, S : Finset V`, `completeBipartiteOn U S` decomposes into at most
`4 * (U.card + S.card)` cycles and single edges (via 1-step Euclidean division on `K_{2t, 2t}`). -/
theorem completeBipartite_decomp {V : Type*} [Fintype V] {U S : Finset V}
    (hdisj : Disjoint U S) :
    HasCycleEdgeDecomp (completeBipartiteOn U S) (4 * (U.card + S.card)) := by
  suffices hmain : ∀ (M : ℕ) (A B : Finset V),
      Disjoint A B → A.card + B.card ≤ M →
      HasCycleEdgeDecomp (completeBipartiteOn A B) (4 * (A.card + B.card)) from
    hmain (U.card + S.card) U S hdisj le_rfl
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro A B hAB hM
    -- WLOG `B.card ≤ A.card` by symmetry of `completeBipartiteOn`!
    suffices hord : ∀ (X Y : Finset V), Disjoint X Y → Y.card ≤ X.card → X.card + Y.card ≤ M →
        HasCycleEdgeDecomp (completeBipartiteOn X Y) (4 * (X.card + Y.card)) by
      by_cases hle : B.card ≤ A.card
      · exact hord A B hAB hle hM
      · rw [completeBipartiteOn_symm, Nat.add_comm A.card B.card]
        exact hord B A hAB.symm (by omega) (by omega)
    intro X Y hXY hYX hM_XY
    by_cases hY1 : Y.card ≤ 1
    · have hed := completeBipartiteOn_card_edges_le X Y
      have hle : X.card * Y.card ≤ 4 * (X.card + Y.card) := by
        have : X.card * Y.card ≤ X.card * 1 := Nat.mul_le_mul_left _ hY1
        omega
      exact (HasCycleEdgeDecomp.of_card_edgeFinset _).mono (hed.trans hle)
    push Not at hY1
    let t := Y.card / 2
    have ht : 1 ≤ t := by omega
    obtain ⟨Y₀, hY₀_sub, hY₀_card⟩ := Finset.exists_subset_card_eq (s := Y) (n := 2 * t) (by omega)
    let Y₁ := Y \ Y₀
    have hdisj_Y₀₁ : Disjoint Y₀ Y₁ := disjoint_sdiff_self_right
    have hY_union : Y₀ ∪ Y₁ = Y := Finset.union_sdiff_of_subset hY₀_sub
    have hY₁_card : Y₁.card ≤ 1 := by
      have hc := Finset.card_union_of_disjoint hdisj_Y₀₁
      rw [hY_union, hY₀_card] at hc
      omega
    obtain ⟨hdisj_Y, hsup_Y⟩ :=
      completeBipartiteOn_split_left hdisj_Y₀₁ (hY_union.symm ▸ hXY.symm)
    rw [hY_union, completeBipartiteOn_symm Y₀ X, completeBipartiteOn_symm Y₁ X,
      completeBipartiteOn_symm Y X] at hsup_Y
    rw [completeBipartiteOn_symm Y₀ X, completeBipartiteOn_symm Y₁ X] at hdisj_Y
    have hdec_Y₁ : HasCycleEdgeDecomp (completeBipartiteOn X Y₁) X.card := by
      have hed := completeBipartiteOn_card_edges_le X Y₁
      have hle : X.card * Y₁.card ≤ X.card := by
        calc
          X.card * Y₁.card ≤ X.card * 1 := Nat.mul_le_mul_left _ hY₁_card
          _ = X.card := Nat.mul_one _
      exact (HasCycleEdgeDecomp.of_card_edgeFinset _).mono (hed.trans hle)
    let q := X.card / (2 * t)
    have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
    obtain ⟨X_rem, hrem_sub, hrem_card, G_b, hdisj_b, hsup_b, hdec_b⟩ :=
      completeBipartiteOn_even_div ht hY₀_card q X (Disjoint.mono_right hY₀_sub hXY) rfl
    have hX_div_eq : 2 * t * q + X_rem.card = X.card := by
      rw [hrem_card]
      exact Nat.div_add_mod X.card (2 * t)
    have hrem_lt : X_rem.card < 2 * t := by
      rw [hrem_card]
      exact Nat.mod_lt X.card (by omega)
    have h2t_le_qt : 2 * t ≤ 2 * t * q := Nat.le_mul_of_pos_right (2 * t) hq_pos
    have hM' : X_rem.card + Y₀.card < M := by
      rw [hY₀_card]
      omega
    have hdec_rem : HasCycleEdgeDecomp (completeBipartiteOn X_rem Y₀)
        (4 * (X_rem.card + Y₀.card)) :=
      ih (X_rem.card + Y₀.card) hM' X_rem Y₀
        (Disjoint.mono hrem_sub hY₀_sub hXY) le_rfl
    have hdec_Y₀ : HasCycleEdgeDecomp (completeBipartiteOn X Y₀)
        (q * t + 4 * (X_rem.card + Y₀.card)) := by
      rw [← hsup_b]
      exact hdec_b.sup_disjoint hdisj_b hdec_rem
    -- Key algebraic bound: `(q * t + 4 * (r + 2 * t)) + X.card ≤ 4 * (X.card + Y.card)`!
    have hbudget : (q * t + 4 * (X_rem.card + Y₀.card)) + X.card ≤ 4 * (X.card + Y.card) := by
      have hqt_mul : 2 * (q * t) = 2 * t * q := by ring
      have h5tq : 2 * t ≤ 5 * (q * t) := by
        have : 1 * t ≤ q * t := Nat.mul_le_mul_right t hq_pos
        omega
      rw [hY₀_card]
      omega
    rw [← hsup_Y]
    exact (hdec_Y₀.sup_disjoint hdisj_Y hdec_Y₁).mono hbudget

end Erdos184Proof

