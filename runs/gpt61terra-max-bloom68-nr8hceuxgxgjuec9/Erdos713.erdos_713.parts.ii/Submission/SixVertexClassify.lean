import Submission.SixVertexK33Minus

/-!
# Six-vertex bipartite structural reduction

A covering bipartition of a bipartite graph on at most six vertices either has
one side of size at most two, or both sides have size three.  A graph with
3 + 3 vertices is either complete bipartite or embeds in the graph obtained
from `K₃,₃` by deleting one edge.  All containments are non-induced.
-/

open SimpleGraph Filter Asymptotics
open scoped BigOperators

namespace Erdos713SixVertex

/-- A small finite set can be injected into `Fin 3` while sending any given
member to 2.  The swap is essential for aligning a missing edge. -/
theorem exists_embedding_fin3_send_two {V : Type*} [Fintype V] (s : Set V)
    (hs : s.ncard ≤ 3) (x : s) : ∃ e : s ↪ Fin 3, e x = 2 := by
  classical
  have hcard : Fintype.card s ≤ Fintype.card (Fin 3) := by
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using hs
  let e₀ : s ↪ Fin 3 := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let e : s ↪ Fin 3 := e₀.trans (Equiv.swap (e₀ x) 2).toEmbedding
  refine ⟨e, ?_⟩
  simp [e]

open scoped Classical in
/-- A bipartite graph with both sides of size at most three and a missing cross
edge is a (not necessarily induced) subgraph of `K₃,₃ − e`. -/
theorem contained_K33Minus_of_missing_cross {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s : Set V} (h : G.IsBipartiteWith s sᶜ)
    (hs : s.ncard ≤ 3) (ht : sᶜ.ncard ≤ 3)
    {x y : V} (hx : x ∈ s) (hy : y ∈ sᶜ) (hxy : ¬ G.Adj x y) :
    G ⊑ K33Minus := by
  classical
  obtain ⟨eL, hL⟩ := exists_embedding_fin3_send_two s hs ⟨x, hx⟩
  obtain ⟨eR, hR⟩ := exists_embedding_fin3_send_two sᶜ ht ⟨y, hy⟩
  have havoids (i : s) (j : (sᶜ : Set V)) (hij : G.Adj i j) : eL i ≠ 2 ∨ eR j ≠ 2 := by
    by_contra hn
    push Not at hn
    have hi : i = ⟨x, hx⟩ := eL.injective (hn.1.trans hL.symm)
    have hj : j = ⟨y, hy⟩ := eR.injective (hn.2.trans hR.symm)
    exact hxy (by simpa only [hi, hj] using hij)
  let e : V ↪ Fin 3 ⊕ Fin 3 :=
    (Equiv.Set.sumCompl s).symm.toEmbedding |>.trans (eL.sumMap eR)
  let hom : G →g K33Minus := {
    toFun := e
    map_rel' := by
      intro a b hab
      rcases h.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simpa [e, K33Minus, Equiv.Set.sumCompl_symm_apply_of_mem ha,
          Equiv.Set.sumCompl_symm_apply_of_notMem hb] using
          havoids ⟨a, ha⟩ ⟨b, hb⟩ hab
      · simpa [e, K33Minus, Equiv.Set.sumCompl_symm_apply_of_notMem ha,
          Equiv.Set.sumCompl_symm_apply_of_mem hb] using
          havoids ⟨b, hb⟩ ⟨a, ha⟩ hab.symm
  }
  exact ⟨⟨hom, e.injective⟩⟩

/-- A `3+3` covering bipartition is either the complete graph or misses an
edge and therefore embeds in `K₃,₃ − e`. -/
theorem balanced_three_cases {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s : Set V} (h : G.IsBipartiteWith s sᶜ)
    (hs : s.ncard = 3) (ht : sᶜ.ncard = 3) :
    G ⊑ K33Minus ∨ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G := by
  classical
  by_cases hm : ∃ x ∈ s, ∃ y ∈ sᶜ, ¬ G.Adj x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hm
    exact Or.inl (contained_K33Minus_of_missing_cross G h hs.le ht.le hx hy hxy)
  · push Not at hm
    apply Or.inr
    apply completeBipartiteGraph_isContained_iff.mpr
    refine ⟨s.toFinset, sᶜ.toFinset, ?_, ?_, ?_⟩
    · simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_fin] using hs
    · simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_fin] using ht
    · intro x hx y hy
      exact hm x (by simpa using hx) y (by simpa using hy)

/-- The only obstruction to an existing small-side theorem is a `3+3`
bipartition; in that case the graph is below `K₃,₃ − e` or contains `K₃,₃`. -/
theorem bipartite_order_six_structure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6) :
    (∃ s : Set V, G.IsBipartiteWith s sᶜ ∧ s.ncard ≤ 2) ∨
      G ⊑ K33Minus ∨ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G := by
  classical
  obtain ⟨s, t, h⟩ := hbip.exists_isBipartiteWith
  have hcomp := Erdos713SmallSide.bipartiteWith_compl h
  have hsum : s.ncard + sᶜ.ncard = Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl s
  by_cases hs : s.ncard ≤ 2
  · exact Or.inl ⟨s, hcomp, hs⟩
  · by_cases ht : sᶜ.ncard ≤ 2
    · apply Or.inl
      refine ⟨sᶜ, ?_, ht⟩
      simpa only [compl_compl] using hcomp.symm
    · have hs3 : s.ncard = 3 := by omega
      have ht3 : sᶜ.ncard = 3 := by omega
      exact Or.inr (balanced_three_cases G hcomp hs3 ht3)

/-- A simple cycle uses no vertex twice before its final return. -/
theorem cycle_length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) : p.length ≤ Fintype.card V := by
  classical
  let e : Fin p.length ↪ V := ⟨fun i => p.getVert i.val, by
    intro i j hij
    apply Fin.ext
    apply hp.getVert_injOn'
    · simp only [Set.mem_ofPred_eq]
      have hi := i.isLt
      omega
    · simp only [Set.mem_ofPred_eq]
      have hj := j.isLt
      omega
    · exact hij⟩
  have hcard := Fintype.card_le_of_injective e e.injective
  simpa only [Fintype.card_fin] using hcard

/-- Every non-forest bipartite graph on at most six vertices contains `C₄` or
`C₆`.  Cycles are even, and their lengths are bounded by the number of vertices. -/
theorem acyclic_or_contains_C4_or_C6 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6) :
    G.IsAcyclic ∨ cycleGraph 4 ⊑ G ∨ cycleGraph 6 ⊑ G := by
  classical
  by_cases hacyc : G.IsAcyclic
  · exact Or.inl hacyc
  · have hcyc : ∃ (u : V) (p : G.Walk u u), p.IsCycle := by
      by_contra hn
      apply hacyc
      intro u p hp
      exact hn ⟨u, p, hp⟩
    obtain ⟨u, p, hp⟩ := hcyc
    have hthree : 3 ≤ p.length := hp.three_le_length
    have hcard := cycle_length_le_card hp
    have heven : Even p.length := (SimpleGraph.two_colorable_iff_forall_loop_even.mp hbip) u p
    obtain ⟨k, hk⟩ := heven
    have hl : p.length = 4 ∨ p.length = 6 := by omega
    rcases hl with hl | hl
    · exact Or.inr (Or.inl ((cycleGraph_isContained_iff (by norm_num : 2 < 4)).mpr
        ⟨u, p, hp, hl⟩))
    · exact Or.inr (Or.inr ((cycleGraph_isContained_iff (by norm_num : 2 < 6)).mpr
        ⟨u, p, hp, hl⟩))

/-- The `C₄`-free non-forest case is necessarily a six-cycle case. -/
theorem contains_C6_of_C4_free_nonforest {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6)
    (hfree : (cycleGraph 4).Free G) (hforest : ¬ G.IsAcyclic) :
    cycleGraph 6 ⊑ G := by
  rcases acyclic_or_contains_C4_or_C6 G hbip hV with h | h | h
  · exact (hforest h).elim
  · exact (hfree h).elim
  · exact h

open scoped Classical in
/-- Four distinct vertices joined cyclically give a non-induced four-cycle. -/
theorem cycle4_contained_of_quad {V : Type*} (G : SimpleGraph V) {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    cycleGraph 4 ⊑ G := by
  classical
  let f : Fin 4 → V := ![a, b, c, d]
  have hab' := hab.ne
  have hbc' := hbc.ne
  have hcd' := hcd.ne
  have hda' := hda.ne
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let hom : cycleGraph 4 →g G := {
    toFun := f
    map_rel' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact False.elim ((by decide : ¬ (cycleGraph 4).Adj _ _) hij)
        | simpa [f] using hab
        | simpa [f] using hbc
        | simpa [f] using hcd
        | simpa [f] using hda
        | simpa [f] using hab.symm
        | simpa [f] using hbc.symm
        | simpa [f] using hcd.symm
        | simpa [f] using hda.symm
  }
  exact ⟨⟨hom, hinj⟩⟩

/-- Two vertices with a common neighbour in a bipartite graph are nonadjacent. -/
theorem bipartite_not_adj_of_common_neighbor {V : Type*} (G : SimpleGraph V)
    (hbip : G.IsBipartite) {u v w : V} (huw : G.Adj u w) (hvw : G.Adj v w) :
    ¬ G.Adj u v := by
  obtain ⟨s, t, h⟩ := hbip.exists_isBipartiteWith
  intro huv
  rcases h.mem_of_adj huw with ⟨hus, hwt⟩ | ⟨hut, hws⟩
  · have hvs : v ∈ s := h.symm.mem_of_mem_adj hwt hvw.symm
    have hvt : v ∈ t := h.mem_of_mem_adj hus huv
    exact Set.disjoint_left.mp h.disjoint hvs hvt
  · have hvt : v ∈ t := h.mem_of_mem_adj hws hvw.symm
    have hvs : v ∈ s := h.symm.mem_of_mem_adj hut huv
    exact Set.disjoint_left.mp h.disjoint hvs hvt

/-- On exactly six labeled vertices, no bipartite `C₄`-free proper extension
of the six-cycle exists. -/
theorem eq_cycle6_of_le_bipartite_C4_free (X : SimpleGraph (Fin 6))
    (hcycle : cycleGraph 6 ≤ X) (hbip : X.IsBipartite)
    (hfree : (cycleGraph 4).Free X) : X = cycleGraph 6 := by
  have e01 : X.Adj 0 1 := hcycle (by decide)
  have e12 : X.Adj 1 2 := hcycle (by decide)
  have e23 : X.Adj 2 3 := hcycle (by decide)
  have e34 : X.Adj 3 4 := hcycle (by decide)
  have e45 : X.Adj 4 5 := hcycle (by decide)
  have e50 : X.Adj 5 0 := hcycle (by decide)
  have n02 : ¬ X.Adj 0 2 := bipartite_not_adj_of_common_neighbor X hbip e01 e12.symm
  have n04 : ¬ X.Adj 0 4 := bipartite_not_adj_of_common_neighbor X hbip e50.symm e45
  have n24 : ¬ X.Adj 2 4 := bipartite_not_adj_of_common_neighbor X hbip e23 e34.symm
  have n13 : ¬ X.Adj 1 3 := bipartite_not_adj_of_common_neighbor X hbip e12 e23.symm
  have n15 : ¬ X.Adj 1 5 := bipartite_not_adj_of_common_neighbor X hbip e01.symm e50
  have n35 : ¬ X.Adj 3 5 := bipartite_not_adj_of_common_neighbor X hbip e34 e45.symm
  have n03 : ¬ X.Adj 0 3 := by
    intro h
    exact hfree (cycle4_contained_of_quad X (by decide) (by decide) e01 e12 e23 h.symm)
  have n14 : ¬ X.Adj 1 4 := by
    intro h
    exact hfree (cycle4_contained_of_quad X (by decide) (by decide) e12 e23 e34 h.symm)
  have n25 : ¬ X.Adj 2 5 := by
    intro h
    exact hfree (cycle4_contained_of_quad X (by decide) (by decide) e23 e34 e45 h.symm)
  apply SimpleGraph.ext
  funext i j
  apply propext
  constructor
  · intro hij
    fin_cases i <;> fin_cases j <;>
      first
      | decide
      | exact False.elim (hij.ne rfl)
      | exact False.elim (n02 hij)
      | exact False.elim (n02 hij.symm)
      | exact False.elim (n04 hij)
      | exact False.elim (n04 hij.symm)
      | exact False.elim (n24 hij)
      | exact False.elim (n24 hij.symm)
      | exact False.elim (n13 hij)
      | exact False.elim (n13 hij.symm)
      | exact False.elim (n15 hij)
      | exact False.elim (n15 hij.symm)
      | exact False.elim (n35 hij)
      | exact False.elim (n35 hij.symm)
      | exact False.elim (n03 hij)
      | exact False.elim (n03 hij.symm)
      | exact False.elim (n14 hij)
      | exact False.elim (n14 hij.symm)
      | exact False.elim (n25 hij)
      | exact False.elim (n25 hij.symm)
  · intro hij; exact hcycle hij

/-- The `C₄`-free cyclic exception in the six-vertex classification is exactly
`C₆`, up to graph isomorphism (isolated vertices cannot be present). -/
theorem cycle6_iso_of_C4_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6)
    (hfree : (cycleGraph 4).Free G) (hcycle : cycleGraph 6 ⊑ G) :
    Nonempty (cycleGraph 6 ≃g G) := by
  classical
  obtain ⟨f⟩ := hcycle
  have hcard : Fintype.card V = 6 := by
    have hfcard := Fintype.card_le_of_injective f.toEmbedding f.toEmbedding.injective
    simp only [Fintype.card_fin] at hfcard
    omega
  have hbij : Function.Bijective f.toEmbedding :=
    (Fintype.bijective_iff_injective_and_card f.toEmbedding).mpr
      ⟨f.toEmbedding.injective, by simpa using hcard.symm⟩
  let e : Fin 6 ≃ V := Equiv.ofBijective f.toEmbedding hbij
  let X : SimpleGraph (Fin 6) := G.comap e
  have he : X ≃g G := SimpleGraph.Iso.comap e G
  have hXbip : X.IsBipartite := SimpleGraph.Colorable.of_hom he.toHom hbip
  have hXfree : (cycleGraph 4).Free X := (SimpleGraph.free_congr_right he).mpr hfree
  have hXcycle : cycleGraph 6 ≤ X := by
    intro i j hij
    change G.Adj (f.toEmbedding i) (f.toEmbedding j)
    exact f.toHom.map_adj hij
  have hXeq : X = cycleGraph 6 := eq_cycle6_of_le_bipartite_C4_free X hXcycle hXbip hXfree
  rw [hXeq] at he
  exact ⟨he⟩

/-- A bipartite supergraph of `K₃,₃` on those same six vertices adds no edges. -/
theorem eq_K33_of_le_bipartite (X : SimpleGraph (Fin 3 ⊕ Fin 3))
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ≤ X) (hbip : X.IsBipartite) :
    X = completeBipartiteGraph (Fin 3) (Fin 3) := by
  apply le_antisymm ?_ hK
  intro x y hxy
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have hi : X.Adj (Sum.inl i) (Sum.inr (0 : Fin 3)) := hK (by simp)
      have hj : X.Adj (Sum.inl j) (Sum.inr (0 : Fin 3)) := hK (by simp)
      exact (bipartite_not_adj_of_common_neighbor X hbip hi hj hxy).elim
    | inr j => simp
  | inr i =>
    cases y with
    | inl j => simp
    | inr j =>
      have hi : X.Adj (Sum.inr i) (Sum.inl (0 : Fin 3)) := hK (by simp)
      have hj : X.Adj (Sum.inr j) (Sum.inl (0 : Fin 3)) := hK (by simp)
      exact (bipartite_not_adj_of_common_neighbor X hbip hi hj hxy).elim

/-- The `K₃,₃` exception is exactly `K₃,₃` up to isomorphism. -/
theorem K33_iso_of_contained {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6)
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G) :
    Nonempty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g G) := by
  classical
  obtain ⟨f⟩ := hK
  have hcard : Fintype.card V = 6 := by
    have hfcard := Fintype.card_le_of_injective f.toEmbedding f.toEmbedding.injective
    simp only [Fintype.card_sum, Fintype.card_fin] at hfcard
    omega
  have hbij : Function.Bijective f.toEmbedding :=
    (Fintype.bijective_iff_injective_and_card f.toEmbedding).mpr
      ⟨f.toEmbedding.injective, by simp [hcard]⟩
  let e : Fin 3 ⊕ Fin 3 ≃ V := Equiv.ofBijective f.toEmbedding hbij
  let X : SimpleGraph (Fin 3 ⊕ Fin 3) := G.comap e
  have he : X ≃g G := SimpleGraph.Iso.comap e G
  have hXbip : X.IsBipartite := SimpleGraph.Colorable.of_hom he.toHom hbip
  have hXK : completeBipartiteGraph (Fin 3) (Fin 3) ≤ X := by
    intro i j hij
    change G.Adj (f.toEmbedding i) (f.toEmbedding j)
    exact f.toHom.map_adj hij
  have hXeq : X = completeBipartiteGraph (Fin 3) (Fin 3) :=
    eq_K33_of_le_bipartite X hXK hXbip
  rw [hXeq] at he
  exact ⟨he⟩

/-- Exact structural classification for a `3+3` bipartition: forest,
`C₄`-containing proper subgraph of `K₃,₃`, a six-cycle, or `K₃,₃`. -/
theorem balanced_three_exact_classification {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s : Set V} (hsplit : G.IsBipartiteWith s sᶜ)
    (hs : s.ncard = 3) (ht : sᶜ.ncard = 3) :
    G.IsAcyclic ∨
      (cycleGraph 4 ⊑ G ∧ G ⊑ K33Minus) ∨
      Nonempty (cycleGraph 6 ≃g G) ∨
      Nonempty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g G) := by
  classical
  have hbip : G.IsBipartite := isBipartite_iff_exists_isBipartiteWith.mpr ⟨s, sᶜ, hsplit⟩
  have hV : Fintype.card V ≤ 6 := by
    have hsum := Set.ncard_add_ncard_compl s
    simp only [Nat.card_eq_fintype_card] at hsum
    omega
  by_cases hforest : G.IsAcyclic
  · exact Or.inl hforest
  · by_cases h4 : cycleGraph 4 ⊑ G
    · rcases balanced_three_cases G hsplit hs ht with hsub | hK
      · exact Or.inr (Or.inl ⟨h4, hsub⟩)
      · exact Or.inr (Or.inr (Or.inr (K33_iso_of_contained G hbip hV hK)))
    · have h6 := contains_C6_of_C4_free_nonforest G hbip hV h4 hforest
      exact Or.inr (Or.inr (Or.inl (cycle6_iso_of_C4_free G hbip hV h4 h6)))

/-- A six-vertex bipartite forbidden graph is settled by the forest, small-side,
or `C₄`-to-`K₃,₃−e` argument, except possibly for a `C₄`-free six-cycle case
or the complete `K₃,₃` case. -/
theorem six_vertex_rationality_or_two_exceptions {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6)
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a ∈ Set.range ((↑) : ℚ → ℝ) ∨
      ((cycleGraph 4).Free G ∧ cycleGraph 6 ⊑ G) ∨
      completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G := by
  classical
  by_cases hforest : G.IsAcyclic
  · apply Or.inl
    have ha := Erdos713SmallSide.forest_power_exponent_eq_one_fintype G hforest hc heq
    exact ⟨1, by simp [ha]⟩
  by_cases hC4 : cycleGraph 4 ⊑ G
  · rcases bipartite_order_six_structure G hbip hV with ⟨s, hs, hsmall⟩ | hsub | hK
    · exact Or.inl (Erdos713SmallSide.small_side_rationality G hs (Or.inl hsmall) hc heq)
    · exact Or.inl (cyclic_subgraph_K33Minus_rationality G hC4 hsub hc heq)
    · exact Or.inr (Or.inr hK)
  · exact Or.inr (Or.inl ⟨hC4,
      contains_C6_of_C4_free_nonforest G hbip hV hC4 hforest⟩)

open scoped Classical in
/-- The two exceptions in the rationality reduction are the two explicit
graph-isomorphism classes, not merely graphs containing them. -/
theorem six_vertex_rationality_or_C6_or_K33 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6)
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a ∈ Set.range ((↑) : ℚ → ℝ) ∨
      Nonempty (cycleGraph 6 ≃g G) ∨
      Nonempty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g G) := by
  rcases six_vertex_rationality_or_two_exceptions G hbip hV hc heq with hr | ⟨hf, h6⟩ | hK
  · exact Or.inl hr
  · exact Or.inr (Or.inl (cycle6_iso_of_C4_free G hbip hV hf h6))
  · exact Or.inr (Or.inr (K33_iso_of_contained G hbip hV hK))

/-- Thus every prospective irrational exponent for a bipartite graph with at
most six vertices must come from `C₆` or `K₃,₃` (up to isomorphism). -/
theorem irrational_witness_order_six_is_C6_or_K33 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6)
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    Nonempty (cycleGraph 6 ≃g G) ∨
      Nonempty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g G) := by
  rcases six_vertex_rationality_or_C6_or_K33 G hbip hV hc heq with hr | h6 | hK
  · exact (hirr hr).elim
  · exact Or.inl h6
  · exact Or.inr hK

/-- Explicit form on the `Fin q` vertex type of the problem specification. -/
theorem six_fin_rationality_unless_C6_or_K33 (q : ℕ) (G : SimpleGraph (Fin q))
    (hbip : G.IsBipartite) (hq : q ≤ 6)
    (h6 : ¬ Nonempty (cycleGraph 6 ≃g G))
    (hK : ¬ Nonempty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g G))
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases six_vertex_rationality_or_C6_or_K33 G hbip (by simpa using hq) hc heq with hr | hc6 | hcK
  · exact hr
  · exact (h6 hc6).elim
  · exact (hK hcK).elim

end Erdos713SixVertex
