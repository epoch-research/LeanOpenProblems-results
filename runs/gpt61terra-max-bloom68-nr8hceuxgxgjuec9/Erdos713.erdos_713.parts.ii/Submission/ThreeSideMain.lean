import Submission.ThreeSideStructure
import Submission.ThreeSideUpper
import Submission.SixVertexMain
import Submission.LeafPeeling
import Submission.ExceptionalDegreeBound
import Submission.SevenVertexK3t

/-!
# Erdős 713 for a bipartition side of size at most three

The forbidden graph may have any finite number of vertices.  All graph copies
are ordinary, not necessarily induced, and `IsBipartiteWith` is allowed to
name a partial bipartition (unassigned vertices are necessarily isolated).
We prove the following conditional classification, without assuming that a
leading asymptotic constant exists:

* `K₃,₃` contained: the exponent is `5/3`;
* `K₃,₃`-free but `C₄` contained: the exponent is `3/2`;
* `C₄`-free: the unique 2-core has at most six vertices, and the exponent
  is either `1` or `4/3`; in the latter case the core is isomorphic to `C₆`.

Thus every positive sharp exponent lies in `{1, 4/3, 3/2, 5/3}`.  Peeling
also yields the stronger necessary condition that *every* bipartition of the
2-core of an irrational witness has both sides of size at least four.
No declaration from `Submission.Spec` is imported.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos713ThreeSideMain

/-- The structural and extremal-upper-bound files use independently defined
but definitionally identical envelopes. -/
theorem envelope_eq (t : ℕ) :
    Erdos713ThreeSideStructure.envelope t = Erdos713ThreeSide.envelope t := rfl

/-- A small named side, with its entire complement as the other side, gives a
non-induced embedding in `K₃,ₜ`.  Unassigned isolated vertices are retained. -/
theorem contained_K3_compl_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : Set V} (h : G.IsBipartiteWith s t) (hs : s.ncard ≤ 3) :
    G ⊑ completeBipartiteGraph (Fin 3) (Fin sᶜ.ncard) := by
  classical
  have hcard : Fintype.card s ≤ Fintype.card (Fin 3) := by
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using hs
  let eL : s ↪ Fin 3 := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let eR : (sᶜ : Set V) ↪ Fin sᶜ.ncard :=
    (Fintype.equivFinOfCardEq
      (Set.fintypeCard_eq_ncard sᶜ : Fintype.card (sᶜ : Set V) = sᶜ.ncard)).toEmbedding
  let e : V ↪ Fin 3 ⊕ Fin sᶜ.ncard :=
    (Equiv.Set.sumCompl s).symm.toEmbedding |>.trans (eL.sumMap eR)
  let hom : G →g completeBipartiteGraph (Fin 3) (Fin sᶜ.ncard) := {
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

/-- Either small side suffices, and the parameter is bounded by the order of
`G`.  In particular this is a `K₃,ₜ` bound for arbitrary `t`, not only `t ≤ 4`. -/
theorem contained_some_K3t {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) :
    ∃ k ≤ Fintype.card V, G ⊑ completeBipartiteGraph (Fin 3) (Fin k) := by
  classical
  rcases hsmall with hs | ht
  · refine ⟨sᶜ.ncard, ?_, contained_K3_compl_card h hs⟩
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card sᶜ
  · refine ⟨tᶜ.ncard, ?_, contained_K3_compl_card h.symm ht⟩
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card tᶜ

/-- The general `K₃,ₜ` upper bound applies to every three-side graph. -/
theorem three_side_isBigO_five_thirds {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  obtain ⟨k, _, hsub⟩ := contained_some_K3t h hsmall
  exact Erdos713SevenVertexK3t.extremal_subgraph_K3t_isBigO G k hsub

/-- The structural envelope and its extremal upper bound combine in the
`K₃,₃`-free case, uniformly for each fixed forbidden graph. -/
theorem three_side_K33_free_isBigO_three_halves {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hsub : G ⊑ Erdos713ThreeSide.envelope (Fintype.card V) := by
    rw [← envelope_eq]
    exact Erdos713ThreeSideStructure.contained_envelope_of_small_side G h hsmall hfree
  exact Erdos713ThreeSide.extremal_subgraph_isBigO G (Fintype.card V) hsub

/-- Matching upper and lower bounds give `Θ(n^(5/3))` whenever the small-side
forbidden graph contains `K₃,₃`.  This does not assume a sharp constant. -/
theorem three_side_contains_K33_isTheta {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) :=
  Erdos713Exceptional.contains_K33_isTheta_of_upper G hK
    (three_side_isBigO_five_thirds G h hsmall)

/-- The `K₃,₃`-free, `C₄`-containing case has `Θ(n^(3/2))` growth, again
without a sharp-constant hypothesis. -/
theorem three_side_K33_free_contains_C4_isTheta {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G)
    (h4 : cycleGraph 4 ⊑ G) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  Erdos713Exceptional.contains_C4_isTheta_of_upper G h4
    (three_side_K33_free_isBigO_three_halves G h hsmall hfree)

/-- The general `K₃,ₜ` upper bound and the norm-graph `K₃,₃` lower bound
force the exponent `5/3`. -/
theorem three_side_contains_K33_exponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 5 / 3 := by
  have hupper : a ≤ (5 / 3 : ℝ) :=
    Erdos713Exceptional.equivalent_exponent_le_of_isBigO G hc heq
      (three_side_isBigO_five_thirds G h hsmall)
  have hmono : IsBigO atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => (extremalNumber n G : ℝ)) := by
    apply isBigO_of_le atTop
    intro n
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (hK.extremalNumber_le (n := n))
  have hbig : IsBigO atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a) :=
    (hmono.trans heq.isBigO).trans (isBigO_const_mul_self c (fun n : ℕ => (n : ℝ) ^ a) atTop)
  exact le_antisymm hupper (Erdos713SixVertexK33Lower.exponent_ge_five_thirds_of_isBigO a hbig)

/-- With no `K₃,₃`, the envelope upper bound and the `C₄` lower bound force
exponent `3/2`. -/
theorem three_side_K33_free_contains_C4_exponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G)
    (h4 : cycleGraph 4 ⊑ G) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 3 / 2 := by
  have hupper : a ≤ (3 / 2 : ℝ) :=
    Erdos713Exceptional.equivalent_exponent_le_of_isBigO G hc heq
      (three_side_K33_free_isBigO_three_halves G h hsmall hfree)
  exact le_antisymm hupper
    (Erdos713TropicalSpecialCases.exponent_ge_three_halves_of_contains_cycle4 G h4 heq)

/-- In the `C₄`-free case the actual 2-core has at most six vertices.  Above
exponent one, peeling transfers the *same* equivalent power and coefficient
to that core; the six-vertex classification then leaves only `C₆`. -/
theorem three_side_C4_free_core_exponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3)
    (hfree : (cycleGraph 4).Free G) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    S.ncard ≤ 6 ∧ (a = 1 ∨ (Nonempty (cycleGraph 6 ≃g G.induce S) ∧ a = 4 / 3)) := by
  classical
  have hsize : S.ncard ≤ 6 :=
    Erdos713ThreeSideStructure.two_core_order_le_six G S hS h hsmall hfree
  refine ⟨hsize, ?_⟩
  by_cases h1 : a = 1
  · exact Or.inl h1
  · have ha : 1 < a := lt_of_le_of_ne
      (Erdos713Exceptional.positive_power_exponent_at_least_one G hc heq) (Ne.symm h1)
    have hcore : IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n (G.induce S) : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a) :=
      (LeafPeeling.two_core_power_iff G S hS ha (ne_of_gt hc)).mp heq
    have hbip : (G.induce S).IsBipartite :=
      SimpleGraph.Colorable.of_hom (SimpleGraph.Embedding.induce (G := G) S).toHom h.isBipartite
    have hsize' : Fintype.card S ≤ 6 := by
      simpa only [Set.fintypeCard_eq_ncard] using hsize
    have hfreeCore : (cycleGraph 4).Free (G.induce S) := by
      intro hc4
      exact hfree (hc4.trans (SimpleGraph.Embedding.induce (G := G) S).isContained)
    rcases Erdos713SixVertex.order_six_power_exponent_classification
        (G.induce S) hbip hsize' hc hcore with
      ⟨_, hf⟩ | ⟨h4, _⟩ | ⟨h6, h43⟩ | ⟨hK, _⟩
    · exact (h1 hf).elim
    · exact (hfreeCore h4).elim
    · exact Or.inr ⟨h6, h43⟩
    · obtain ⟨e⟩ := hK
      exact (hfreeCore (Erdos713SixVertexK33.cycle4_contained_K33.trans e.isContained)).elim

/-- Structural case split for an arbitrary finite forbidden graph with a
three-vertex bipartition side.  The `C₄`-free branch explicitly describes its
unique 2-core (the statement holds for any core `S`). -/
theorem three_side_power_exponent_cases {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    (completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G ∧ a = 5 / 3) ∨
      ((completeBipartiteGraph (Fin 3) (Fin 3)).Free G ∧ cycleGraph 4 ⊑ G ∧ a = 3 / 2) ∨
      ((cycleGraph 4).Free G ∧ S.ncard ≤ 6 ∧
        (a = 1 ∨ (Nonempty (cycleGraph 6 ≃g G.induce S) ∧ a = 4 / 3))) := by
  classical
  by_cases hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G
  · exact Or.inl ⟨hK, three_side_contains_K33_exponent G h hsmall hK hc heq⟩
  by_cases h4 : cycleGraph 4 ⊑ G
  · exact Or.inr (Or.inl ⟨hK, h4,
      three_side_K33_free_contains_C4_exponent G h hsmall hK h4 hc heq⟩)
  · obtain ⟨hsize, ha⟩ := three_side_C4_free_core_exponent G S hS h hsmall h4 hc heq
    exact Or.inr (Or.inr ⟨h4, hsize, ha⟩)

/-- The numerical four-exponent classification, with no restriction on the
order of the forbidden graph and no assumed exponent interval. -/
theorem three_side_power_exponent_classification {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a = 1 ∨ a = 4 / 3 ∨ a = 3 / 2 ∨ a = 5 / 3 := by
  obtain ⟨S, hS, _⟩ := LeafPeeling.exists_unique_two_core G
  rcases three_side_power_exponent_cases G S hS h hsmall hc heq with hK | h4 | hfree
  · exact Or.inr (Or.inr (Or.inr hK.2))
  · exact Or.inr (Or.inr (Or.inl h4.2.2))
  · rcases hfree.2.2 with ha | ⟨_, ha⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)

/-- Set-membership version of the explicit numerical classification. -/
theorem three_side_power_exponent_mem {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a ∈ ({1, 4 / 3, 3 / 2, 5 / 3} : Set ℝ) := by
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    three_side_power_exponent_classification G h hsmall hc heq

/-- Each of the four possible exponents is rational. -/
theorem rational_of_four_exponents {a : ℝ}
    (ha : a = 1 ∨ a = 4 / 3 ∨ a = 3 / 2 ∨ a = 5 / 3) :
    a ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases ha with ha | ha | ha | ha
  · exact ⟨1, by norm_num [ha]⟩
  · exact ⟨4 / 3, by norm_num [ha]⟩
  · exact ⟨3 / 2, by norm_num [ha]⟩
  · exact ⟨5 / 3, by norm_num [ha]⟩

/-- Conditional Erdős 713 rationality for arbitrary finite three-side graphs. -/
theorem three_side_rationality {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : Set V} (h : G.IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) :=
  rational_of_four_exponents (three_side_power_exponent_classification G h hsmall hc heq)

open scoped Classical in
/-- The `Fin q` implication matching the original rationality question, with
an additional three-side hypothesis.  The original edge and exponent-range
hypotheses are retained, though the stronger theorem above does not need them. -/
theorem erdos_713_parts_ii_three_side (q : ℕ) (G : SimpleGraph (Fin q))
    (_hbip : G.IsBipartite) (_hedges : 2 ≤ G.edgeFinset.card)
    (hsmall : ∃ s t : Set (Fin q), G.IsBipartiteWith s t ∧
      (s.ncard ≤ 3 ∨ t.ncard ≤ 3))
    (a c : ℝ) (_ha : a ∈ Set.Ico 1 2) (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨s, t, h, hs⟩ := hsmall
  exact three_side_rationality G h hs hc heq

/-- The three-side assumption can be imposed only on the 2-core.  In fact,
no bipartiteness hypothesis on the original graph is needed: when `a > 1`,
peeling transports the same power law to its bipartite core. -/
theorem small_side_core_power_exponent_classification {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    {s t : Set S} (h : (G.induce S).IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a = 1 ∨ a = 4 / 3 ∨ a = 3 / 2 ∨ a = 5 / 3 := by
  classical
  by_cases h1 : a = 1
  · exact Or.inl h1
  · have ha : 1 < a := lt_of_le_of_ne
      (Erdos713Exceptional.positive_power_exponent_at_least_one G hc heq) (Ne.symm h1)
    have hcore : IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n (G.induce S) : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a) :=
      (LeafPeeling.two_core_power_iff G S hS ha (ne_of_gt hc)).mp heq
    exact three_side_power_exponent_classification (G.induce S) h hsmall hc hcore

/-- Rationality under the weaker small-2-core-side hypothesis. -/
theorem small_side_core_rationality {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    {s t : Set S} (h : (G.induce S).IsBipartiteWith s t)
    (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) :=
  rational_of_four_exponents
    (small_side_core_power_exponent_classification G S hS h hsmall hc heq)

/-- Every named side of every bipartition of the 2-core of an irrational
positive-power witness has at least four vertices.  No a priori cardinality
bound is imposed on either the core or the original graph. -/
theorem irrational_power_core_bipartition_sides_large {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore G S)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    ∀ s t : Set S, (G.induce S).IsBipartiteWith s t →
      4 ≤ s.ncard ∧ 4 ≤ t.ncard := by
  intro s t h
  constructor
  · by_contra hn
    have hs : s.ncard ≤ 3 := by omega
    exact hirr (small_side_core_rationality G S hS h (Or.inl hs) hc heq)
  · by_contra hn
    have ht : t.ncard ≤ 3 := by omega
    exact hirr (small_side_core_rationality G S hS h (Or.inr ht) hc heq)

/-- In particular, a bipartite irrational witness has at least eight vertices
in its 2-core. -/
theorem irrational_power_needs_eight_core_vertices {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) : 8 ≤ S.ncard := by
  classical
  have hbipCore : (G.induce S).IsBipartite :=
    SimpleGraph.Colorable.of_hom (SimpleGraph.Embedding.induce (G := G) S).toHom hbip
  obtain ⟨s, t, h⟩ := hbipCore.exists_isBipartiteWith
  have hcomp := Erdos713SmallSide.bipartiteWith_compl h
  have hlarge := irrational_power_core_bipartition_sides_large G S hS hc heq hirr s sᶜ hcomp
  have hsum : s.ncard + sᶜ.ncard = Fintype.card S := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl s
  have hcard : Fintype.card S = S.ncard := Set.fintypeCard_eq_ncard S
  omega

/-- The large 2-core exists uniquely; every one of its bipartitions has both
sides of cardinality at least four. -/
theorem irrational_power_has_unique_core {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    ∃! S : Set V, LeafPeeling.IsTwoCore G S ∧ (G.induce S).IsBipartite ∧
      8 ≤ S.ncard ∧ ∀ s t : Set S, (G.induce S).IsBipartiteWith s t →
        4 ≤ s.ncard ∧ 4 ≤ t.ncard := by
  obtain ⟨S, hS, hunique⟩ := LeafPeeling.exists_unique_two_core G
  refine ⟨S, ⟨hS, ?_, irrational_power_needs_eight_core_vertices G hbip S hS hc heq hirr,
    irrational_power_core_bipartition_sides_large G S hS hc heq hirr⟩, ?_⟩
  · exact SimpleGraph.Colorable.of_hom (SimpleGraph.Embedding.induce (G := G) S).toHom hbip
  · intro T hT
    exact hunique T hT.1

/-- Consequently an irrational witness itself has at least eight vertices. -/
theorem irrational_power_needs_eight_vertices {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    8 ≤ Fintype.card V := by
  obtain ⟨S, hS, _⟩ := LeafPeeling.exists_unique_two_core G
  have hsize := irrational_power_needs_eight_core_vertices G hbip S hS hc heq hirr
  have hSle : S.ncard ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card S
  exact hsize.trans hSle

/-- Every bipartite graph of order at most seven has a covering bipartition
with a side of cardinality at most three. -/
theorem exists_small_side_of_order_le_seven {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 7) :
    ∃ s : Set V, G.IsBipartiteWith s sᶜ ∧ s.ncard ≤ 3 := by
  classical
  obtain ⟨s, t, h⟩ := hbip.exists_isBipartiteWith
  have hcomp := Erdos713SmallSide.bipartiteWith_compl h
  have hsum : s.ncard + sᶜ.ncard = Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl s
  by_cases hs : s.ncard ≤ 3
  · exact ⟨s, hcomp, hs⟩
  · refine ⟨sᶜ, ?_, by omega⟩
    simpa only [compl_compl] using hcomp.symm

/-- The four-exponent classification holds in particular for every bipartite
graph of order at most seven. -/
theorem order_le_seven_power_exponent_classification {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 7)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a = 1 ∨ a = 4 / 3 ∨ a = 3 / 2 ∨ a = 5 / 3 := by
  obtain ⟨s, h, hs⟩ := exists_small_side_of_order_le_seven G hbip hV
  exact three_side_power_exponent_classification G h (Or.inl hs) hc heq

/-- Order at most seven is an immediate rationality corollary. -/
theorem order_le_seven_rationality {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 7)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) :=
  rational_of_four_exponents (order_le_seven_power_exponent_classification G hbip hV hc heq)

open scoped Classical in
/-- The precise `Fin q` Erdős 713 implication restricted to `q ≤ 7`. -/
theorem erdos_713_parts_ii_of_order_le_seven (q : ℕ) (hq : q ≤ 7)
    (G : SimpleGraph (Fin q)) (hbip : G.IsBipartite) (_hedges : 2 ≤ G.edgeFinset.card)
    (a c : ℝ) (_ha : a ∈ Set.Ico 1 2) (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  apply order_le_seven_rationality G hbip _ hc heq
  simpa only [Fintype.card_fin] using hq

open scoped Classical in
/-- If the independent restatement of the full rationality assertion fails,
there is a genuine irrational witness whose unique 2-core has at least eight
vertices and whose every bipartition has sides of size at least four. -/
theorem not_rationalityStatement_implies_large_sides_witness
    (h : ¬ Erdos713Research.RationalityStatement) :
    ∃ (q : ℕ) (G : SimpleGraph (Fin q)) (a c : ℝ),
      8 ≤ q ∧ G.IsBipartite ∧ 2 ≤ G.edgeFinset.card ∧
      a ∈ Set.Ico 1 2 ∧ 0 < c ∧
      IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a) ∧ Irrational a ∧
      ∃! S : Set (Fin q), LeafPeeling.IsTwoCore G S ∧ (G.induce S).IsBipartite ∧
        8 ≤ S.ncard ∧ ∀ s t : Set S, (G.induce S).IsBipartiteWith s t →
          4 ≤ s.ncard ∧ 4 ≤ t.ncard := by
  obtain ⟨q, G, hbip, hedges, a, c, ha, hc, heq, hirr⟩ :=
    Erdos713Research.disproof_iff_irrational_witness.mp h
  have hq : 8 ≤ q := by
    simpa only [Fintype.card_fin] using irrational_power_needs_eight_vertices G hbip hc heq hirr
  exact ⟨q, G, a, c, hq, hbip, hedges, ha, hc, heq, hirr,
    irrational_power_has_unique_core G hbip hc heq hirr⟩

end Erdos713ThreeSideMain

/-! Axiom audit: the following should use only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`, never `sorryAx`. -/
#print axioms Erdos713ThreeSideMain.envelope_eq
#print axioms Erdos713ThreeSideMain.contained_K3_compl_card
#print axioms Erdos713ThreeSideMain.contained_some_K3t
#print axioms Erdos713ThreeSideMain.three_side_isBigO_five_thirds
#print axioms Erdos713ThreeSideMain.three_side_K33_free_isBigO_three_halves
#print axioms Erdos713ThreeSideMain.three_side_contains_K33_isTheta
#print axioms Erdos713ThreeSideMain.three_side_K33_free_contains_C4_isTheta
#print axioms Erdos713ThreeSideMain.three_side_contains_K33_exponent
#print axioms Erdos713ThreeSideMain.three_side_K33_free_contains_C4_exponent
#print axioms Erdos713ThreeSideMain.three_side_C4_free_core_exponent
#print axioms Erdos713ThreeSideMain.three_side_power_exponent_cases
#print axioms Erdos713ThreeSideMain.three_side_power_exponent_classification
#print axioms Erdos713ThreeSideMain.three_side_power_exponent_mem
#print axioms Erdos713ThreeSideMain.three_side_rationality
#print axioms Erdos713ThreeSideMain.erdos_713_parts_ii_three_side
#print axioms Erdos713ThreeSideMain.small_side_core_power_exponent_classification
#print axioms Erdos713ThreeSideMain.small_side_core_rationality
#print axioms Erdos713ThreeSideMain.irrational_power_core_bipartition_sides_large
#print axioms Erdos713ThreeSideMain.irrational_power_needs_eight_core_vertices
#print axioms Erdos713ThreeSideMain.irrational_power_has_unique_core
#print axioms Erdos713ThreeSideMain.irrational_power_needs_eight_vertices
#print axioms Erdos713ThreeSideMain.exists_small_side_of_order_le_seven
#print axioms Erdos713ThreeSideMain.order_le_seven_power_exponent_classification
#print axioms Erdos713ThreeSideMain.order_le_seven_rationality
#print axioms Erdos713ThreeSideMain.erdos_713_parts_ii_of_order_le_seven
#print axioms Erdos713ThreeSideMain.not_rationalityStatement_implies_large_sides_witness
