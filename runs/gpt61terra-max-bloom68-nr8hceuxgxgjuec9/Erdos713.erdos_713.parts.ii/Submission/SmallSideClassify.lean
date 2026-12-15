import Submission.ForestResearch
import Submission.C4Upper
import Submission.C4Lower

/-!
# Bipartite graphs with one side of size at most two

The copies in this file are *not necessarily induced*.  Mathlib's
`IsBipartiteWith` does not require its two sets to cover the vertex set, so we
also take care of vertices that are isolated and lie outside both sets.
No declaration from `Submission.Spec` is used.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos713SmallSide

/-- Completing one side by all remaining vertices preserves bipartiteness.
This also assigns any previously unassigned isolated vertices. -/
theorem bipartiteWith_compl {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (h : G.IsBipartiteWith s t) : G.IsBipartiteWith s sᶜ := by
  refine ⟨disjoint_compl_right, ?_⟩
  intro x y hxy
  rcases h.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl ⟨hx, Set.disjoint_right.mp h.disjoint hy⟩
  · exact Or.inr ⟨Set.disjoint_right.mp h.disjoint hx, hy⟩

/-- If a cycle starts on a bipartition side with at most two vertices,
its length is exactly four. -/
theorem cycle_length_four_of_start {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : Set V} (h : G.IsBipartiteWith s t) (hs : s.ncard ≤ 2)
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) (hu : u ∈ s) : p.length = 4 := by
  classical
  have hthree : 3 ≤ p.length := hp.three_le_length
  have h0 : p.getVert 0 ∈ s := by simpa using hu
  have h1 : p.getVert 1 ∈ t := by
    apply h.mem_of_mem_adj h0
    simpa using p.adj_getVert_succ (i := 0) (by omega)
  have h2 : p.getVert 2 ∈ s := by
    apply h.symm.mem_of_mem_adj h1
    simpa using p.adj_getVert_succ (i := 1) (by omega)
  have hle : p.length ≤ 4 := by
    by_contra hn
    have hlong : 4 < p.length := Nat.lt_of_not_ge hn
    have h3 : p.getVert 3 ∈ t := by
      apply h.mem_of_mem_adj h2
      simpa using p.adj_getVert_succ (i := 2) (by omega)
    have h4 : p.getVert 4 ∈ s := by
      apply h.symm.mem_of_mem_adj h3
      simpa using p.adj_getVert_succ (i := 3) (by omega)
    have h02 : p.getVert 0 ≠ p.getVert 2 := by
      intro heq
      have hi := hp.getVert_injOn' (by simp : 0 ∈ {i | i ≤ p.length - 1})
        (by simp only [Set.mem_ofPred_eq]; omega : 2 ∈ {i | i ≤ p.length - 1}) heq
      omega
    have h04 : p.getVert 0 ≠ p.getVert 4 := by
      intro heq
      have hi := hp.getVert_injOn' (by simp : 0 ∈ {i | i ≤ p.length - 1})
        (by simp only [Set.mem_ofPred_eq]; omega : 4 ∈ {i | i ≤ p.length - 1}) heq
      omega
    have h24 : p.getVert 2 ≠ p.getVert 4 := by
      intro heq
      have hi := hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega : 2 ∈ {i | i ≤ p.length - 1})
        (by simp only [Set.mem_ofPred_eq]; omega : 4 ∈ {i | i ≤ p.length - 1}) heq
      omega
    have hcard : 2 < s.ncard := (Set.two_lt_ncard_iff (Set.toFinite s)).mpr
      ⟨p.getVert 0, p.getVert 2, p.getVert 4, h0, h2, h4, h02, h04, h24⟩
    omega
  have hne3 : p.length ≠ 3 := by
    intro hl
    have hadj : G.Adj (p.getVert 2) u := by
      have hp23 := p.adj_getVert_succ (i := 2) (by omega)
      simpa [← hl] using hp23
    have hut : u ∈ t := h.mem_of_mem_adj h2 hadj
    exact Set.disjoint_left.mp h.disjoint hu hut
  omega

/-- Every simple cycle in a graph with a bipartition side of at most two
vertices is a four-cycle, irrespective of which side its starting vertex is on. -/
theorem cycle_length_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : Set V} (h : G.IsBipartiteWith s t) (hs : s.ncard ≤ 2)
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) : p.length = 4 := by
  classical
  have hadj : G.Adj u p.snd := p.adj_snd hp.not_nil
  rcases h.mem_of_adj hadj with ⟨hu, _⟩ | ⟨_, hsnd⟩
  · exact cycle_length_four_of_start h hs hp hu
  · have hmem : p.snd ∈ p.support := p.getVert_mem_support 1
    have hp' : (p.rotate p.snd hmem).IsCycle := hp.rotate hmem
    have hlen := cycle_length_four_of_start h hs hp' hsnd
    simpa using hlen

/-- The graph is a forest or it contains a non-induced copy of the four-cycle. -/
theorem acyclic_or_contains_C4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : Set V} (h : G.IsBipartiteWith s t) (hs : s.ncard ≤ 2) :
    G.IsAcyclic ∨ cycleGraph 4 ⊑ G := by
  classical
  by_cases hacyc : G.IsAcyclic
  · exact Or.inl hacyc
  · have hcyc : ∃ (u : V) (p : G.Walk u u), p.IsCycle := by
      by_contra hn
      apply hacyc
      intro u p hp
      exact hn ⟨u, p, hp⟩
    obtain ⟨u, p, hp⟩ := hcyc
    exact Or.inr ((cycleGraph_isContained_iff (by norm_num : 2 < 4)).mpr
      ⟨u, p, hp, cycle_length_four h hs hp⟩)

/-- Equivalently, for these graphs, excluding `C₄` is precisely acyclicity. -/
theorem acyclic_iff_C4_free {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : Set V} (h : G.IsBipartiteWith s t) (hs : s.ncard ≤ 2) :
    G.IsAcyclic ↔ (cycleGraph 4).Free G := by
  constructor
  · intro hacyc hcopy
    obtain ⟨u, p, hp, _⟩ := (cycleGraph_isContained_iff (by norm_num : 2 < 4)).mp hcopy
    exact hacyc p hp
  · intro hfree
    rcases acyclic_or_contains_C4 h hs with hacyc | hcopy
    · exact hacyc
    · exact (hfree hcopy).elim

/-- A graph with a small bipartition side embeds in a complete bipartite graph.
The other side has exactly as many vertices as the complement of the small
side, so isolated vertices are included in the embedding. -/
theorem contained_K2_compl_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : Set V} (h : G.IsBipartiteWith s t) (hs : s.ncard ≤ 2) :
    G ⊑ completeBipartiteGraph (Fin 2) (Fin sᶜ.ncard) := by
  classical
  have hcard : Fintype.card s ≤ Fintype.card (Fin 2) := by
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using hs
  let eL : s ↪ Fin 2 := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let eR : (sᶜ : Set V) ↪ Fin sᶜ.ncard :=
    (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard sᶜ : Fintype.card (sᶜ : Set V) = sᶜ.ncard)).toEmbedding
  let e : V ↪ Fin 2 ⊕ Fin sᶜ.ncard :=
    (Equiv.Set.sumCompl s).symm.toEmbedding |>.trans (eL.sumMap eR)
  let hom : G →g completeBipartiteGraph (Fin 2) (Fin sᶜ.ncard) := {
    toFun := e
    map_rel' := by
      intro x y hxy
      rcases h.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hyn : y ∉ s := Set.disjoint_right.mp h.disjoint hy
        simp [e, Equiv.Set.sumCompl_symm_apply_of_mem hx,
          Equiv.Set.sumCompl_symm_apply_of_notMem hyn]
      · have hxn : x ∉ s := Set.disjoint_right.mp h.disjoint hx
        simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem hxn,
          Equiv.Set.sumCompl_symm_apply_of_mem hy]
  }
  exact ⟨⟨hom, e.injective⟩⟩

/-- The embedding parameter can always be chosen at most the order of the
original graph, even if the original bipartition did not cover all vertices. -/
theorem contained_some_K2t {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : Set V} (h : G.IsBipartiteWith s t) (hs : s.ncard ≤ 2) :
    ∃ k ≤ Fintype.card V, G ⊑ completeBipartiteGraph (Fin 2) (Fin k) := by
  classical
  refine ⟨sᶜ.ncard, ?_, contained_K2_compl_card h hs⟩
  simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card sᶜ

/-- Complete structural classification, allowing either named side to be small. -/
theorem classify_small_side {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : Set V} (h : G.IsBipartiteWith s t) (hsmall : s.ncard ≤ 2 ∨ t.ncard ≤ 2) :
    (G.IsAcyclic ∨ cycleGraph 4 ⊑ G) ∧
      ∃ k ≤ Fintype.card V, G ⊑ completeBipartiteGraph (Fin 2) (Fin k) := by
  rcases hsmall with hs | ht
  · exact ⟨acyclic_or_contains_C4 h hs, contained_some_K2t h hs⟩
  · exact ⟨acyclic_or_contains_C4 h.symm ht, contained_some_K2t h.symm ht⟩

/-- Every bipartite graph on at most five vertices has a covering bipartition
with a side of cardinality at most two. -/
theorem exists_small_side_of_card_le_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 5) :
    ∃ s : Set V, G.IsBipartiteWith s sᶜ ∧ s.ncard ≤ 2 := by
  classical
  obtain ⟨s, t, h⟩ := hbip.exists_isBipartiteWith
  have hcomp := bipartiteWith_compl h
  have hsum : s.ncard + sᶜ.ncard = Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl s
  by_cases hs : s.ncard ≤ 2
  · exact ⟨s, hcomp, hs⟩
  · refine ⟨sᶜ, ?_, by omega⟩
    simpa only [compl_compl] using hcomp.symm

/-- Consequently, every bipartite graph with at most five vertices either is a
forest or contains `C₄`, and embeds into some `K₂,ₖ` with `k ≤ |V|`. -/
theorem classify_bipartite_card_le_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 5) :
    (G.IsAcyclic ∨ cycleGraph 4 ⊑ G) ∧
      ∃ k ≤ Fintype.card V, G ⊑ completeBipartiteGraph (Fin 2) (Fin k) := by
  obtain ⟨s, hs, hsmall⟩ := exists_small_side_of_card_le_five hbip hV
  exact classify_small_side hs (Or.inl hsmall)

/-- The preceding result in the `Fin q` form used by the Erdős 713 specification. -/
theorem classify_bipartite_fin_le_five (q : ℕ) (G : SimpleGraph (Fin q))
    (hbip : G.IsBipartite) (hq : q ≤ 5) :
    (G.IsAcyclic ∨ cycleGraph 4 ⊑ G) ∧
      ∃ k ≤ q, G ⊑ completeBipartiteGraph (Fin 2) (Fin k) := by
  simpa only [Fintype.card_fin] using classify_bipartite_card_le_five hbip
    (by simpa only [Fintype.card_fin] using hq)

/-! ## Consequences for positive-coefficient power asymptotics

For the cyclic case, an unbounded sequence of `C₄`-free incidence graphs is
already enough: it rules out little-o of `n^(3/2)`.  Thus the following
conclusions do not assume or assert that an asymptotic constant exists.
-/

open scoped Classical in
/-- Any upper power bound for a graph containing `C₄` must have exponent at
least `3/2`, using the prime-field lower bound along an unbounded subsequence. -/
theorem exponent_ge_three_halves_of_contains_C4 {W : Type*} (H : SimpleGraph W)
    (hc4 : cycleGraph 4 ⊑ H) (a : ℝ)
    (hbig : Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a)) : (3 / 2 : ℝ) ≤ a := by
  have hmono : Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
    apply Asymptotics.isBigO_of_le atTop
    intro n
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (hc4.extremalNumber_le (n := n))
  exact Erdos713.C4Lower.exponent_ge_three_halves_of_isBigO a (hmono.trans hbig)

open scoped Classical in
/-- A positive-coefficient equivalent power for a graph sandwiched between
`C₄` and `K₂,ₜ` has exponent exactly `3/2`. -/
theorem cyclic_power_exponent_eq_three_halves {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hsub : H ⊑ completeBipartiteGraph (Fin 2) (Fin t))
    (hc4 : cycleGraph 4 ⊑ H) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 3 / 2 := by
  apply le_antisymm (Erdos713C4Upper.exponent_le_three_halves H t hsub hc heq)
  apply exponent_ge_three_halves_of_contains_C4 H hc4 a
  exact heq.isBigO.trans (Asymptotics.isBigO_const_mul_self c (fun n : ℕ => (n : ℝ) ^ a) atTop)

open scoped Classical in
/-- Transport the finite-forest exponent theorem across a vertex relabeling. -/
theorem forest_power_exponent_eq_one_fintype {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hforest : G.IsAcyclic) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 1 := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let F : SimpleGraph (Fin (Fintype.card V)) := G.map e
  have hIso : G ≃g F := SimpleGraph.Iso.map e G
  have hF : F.IsAcyclic := hIso.isAcyclic_iff.mp hforest
  have heqF : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) := by
    simpa only [← SimpleGraph.extremalNumber_congr_right hIso] using heq
  exact Erdos713Forest.forest_power_exponent_eq_one (Fintype.card V) F hF hc heqF

open scoped Classical in
/-- Combining the forest bound, the `C₄` lower bound, and the `K₂,ₜ` upper
bound yields the exact exponent, conditional only on the stated equivalence. -/
theorem power_exponent_of_classification {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcycle : G.IsAcyclic ∨ cycleGraph 4 ⊑ G)
    (hsub : ∃ t, G ⊑ completeBipartiteGraph (Fin 2) (Fin t))
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    (G.IsAcyclic ∧ a = 1) ∨ (cycleGraph 4 ⊑ G ∧ a = 3 / 2) := by
  rcases hcycle with hforest | hc4
  · exact Or.inl ⟨hforest, forest_power_exponent_eq_one_fintype G hforest hc heq⟩
  · obtain ⟨t, ht⟩ := hsub
    exact Or.inr ⟨hc4, cyclic_power_exponent_eq_three_halves G t ht hc4 hc heq⟩

open scoped Classical in
/-- Small-side forbidden graphs admit no other positive-coefficient power exponent. -/
theorem small_side_power_exponent {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 2 ∨ t.ncard ≤ 2) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    (G.IsAcyclic ∧ a = 1) ∨ (cycleGraph 4 ⊑ G ∧ a = 3 / 2) := by
  obtain ⟨hcycle, k, _, hsub⟩ := classify_small_side h hsmall
  exact power_exponent_of_classification G hcycle ⟨k, hsub⟩ hc heq

open scoped Classical in
/-- The rationality conclusion holds for every finite forbidden graph with a
bipartition side of size at most two. -/
theorem small_side_rationality {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 2 ∨ t.ncard ≤ 2) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases small_side_power_exponent G h hsmall hc heq with ⟨_, ha⟩ | ⟨_, ha⟩
  · exact ⟨1, by simp [ha]⟩
  · exact ⟨3 / 2, by norm_num [ha]⟩

open scoped Classical in
/-- Any irrational-exponent witness has at least three vertices on each side of
*every* bipartition, including bipartitions that leave isolated vertices unassigned. -/
theorem irrational_witness_bipartition_sides_large {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    3 ≤ s.ncard ∧ 3 ≤ t.ncard := by
  have hleft : ¬ s.ncard ≤ 2 := by
    intro hs
    exact hirr (small_side_rationality G h (Or.inl hs) hc heq)
  have hright : ¬ t.ncard ≤ 2 := by
    intro ht
    exact hirr (small_side_rationality G h (Or.inr ht) hc heq)
  omega

open scoped Classical in
/-- In the range `q ≤ 5`, any exponent in the specification is either `1`
(the forest case) or `3/2` (the `C₄` case). -/
theorem small_graph_power_exponent (q : ℕ) (G : SimpleGraph (Fin q))
    (hbip : G.IsBipartite) (hq : q ≤ 5) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    (G.IsAcyclic ∧ a = 1) ∨ (cycleGraph 4 ⊑ G ∧ a = 3 / 2) := by
  obtain ⟨s, hs, hsmall⟩ := exists_small_side_of_card_le_five hbip
    (by simpa only [Fintype.card_fin] using hq)
  exact small_side_power_exponent G hs (Or.inl hsmall) hc heq

open scoped Classical in
/-- Erdős 713's rationality conclusion for every bipartite graph on at most
five vertices.  The edge-count and exponent-interval assumptions are not needed. -/
theorem small_graph_rationality (q : ℕ) (G : SimpleGraph (Fin q))
    (hbip : G.IsBipartite) (hq : q ≤ 5) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases small_graph_power_exponent q G hbip hq hc heq with ⟨_, ha⟩ | ⟨_, ha⟩
  · exact ⟨1, by simp [ha]⟩
  · exact ⟨3 / 2, by norm_num [ha]⟩

open scoped Classical in
/-- Any irrational-exponent witness to the Erdős 713 specification must use
at least six vertices.  No separate edge-count or exponent-range hypotheses
are necessary. -/
theorem irrational_witness_needs_six_vertices (q : ℕ) (G : SimpleGraph (Fin q))
    (hbip : G.IsBipartite) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) : 6 ≤ q := by
  by_contra hq
  exact hirr (small_graph_rationality q G hbip (by omega) hc heq)

end Erdos713SmallSide
