import FormalConjecturesUtil

/-!
# Forest parity correction

Every finite simple graph has an acyclic edge subgraph whose removal leaves
all degrees even. The correction uses at most `|V| - 1` edges (with truncated
natural subtraction, so the assertion also includes the empty graph).

The proof minimizes the size of a parity correction. Deleting a cycle from
such a correction preserves parity, so a minimum correction is a forest.
This is only an auxiliary graph-theoretic reduction, not the Erdős184 conjecture.
-/

open SimpleGraph

namespace ParityForest

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true


variable {V : Type*} [Fintype V]

noncomputable local instance (priority := 10000) (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

open scoped Classical in
/-- Degrees split additively across an edge subgraph and its complement. -/
lemma degree_sdiff_add_degree {G H : SimpleGraph V} (h : H ≤ G) (v : V) :
    (G \ H).degree v + H.degree v = G.degree v := by
  simp only [SimpleGraph.degree, neighborFinset_sdiff]
  apply Finset.card_sdiff_add_card_eq_card
  intro w hw
  exact (G.mem_neighborFinset v w).mpr (h ((H.mem_neighborFinset v w).mp hw))

open scoped Classical in
/-- The spanning graph of a cycle has even degree, including at vertices
outside the cycle (which have degree zero). -/
lemma even_degree_cycle {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (hp : p.IsCycle) (v : V) : Even (p.toSubgraph.spanningCoe.degree v) := by
  rw [Subgraph.degree_spanningCoe]
  by_cases hv : v ∈ p.support
  · have hc := hp.ncard_neighborSet_toSubgraph_eq_two hv
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hc
    change Even (Fintype.card (p.toSubgraph.neighborSet v))
    rw [hc]
    decide
  · rw [Subgraph.degree_of_notMem_verts (by
      simpa only [Walk.mem_verts_toSubgraph] using hv)]
    exact Even.zero

open scoped Classical in
/-- Deleting an even-degree graph from a correction preserves the evenness
of its complement in the original graph. -/
lemma even_complement_sdiff {G F C : SimpleGraph V} (hFG : F ≤ G) (hCF : C ≤ F)
    (hF : ∀ v, Even ((G \ F).degree v)) (hC : ∀ v, Even (C.degree v)) :
    ∀ v, Even ((G \ (F \ C)).degree v) := by
  intro v
  have h₁ := degree_sdiff_add_degree hFG v
  have h₂ := degree_sdiff_add_degree hCF v
  have h₃ := degree_sdiff_add_degree (show F \ C ≤ G from sdiff_le.trans hFG) v
  have heq : (G \ (F \ C)).degree v = (G \ F).degree v + C.degree v := by omega
  rw [heq]
  exact (hF v).add (hC v)

open scoped Classical in
/-- A finite forest has at most `|V| - 1` edges. For a nonempty vertex type,
this follows by extending the forest to a tree in the complete graph. -/
lemma card_edges_le_sub_one_of_isAcyclic {F : SimpleGraph V} (hF : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · let := hV
    have hbot : F = ⊥ := by
      ext u v
      exact isEmptyElim u
    simp [hbot]
  · let := hV
    obtain ⟨T, hFT, _, hT⟩ :=
      (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
        (show F ≤ ⊤ from le_top) hF
    have hcard := hT.card_edgeFinset
    have hle := Finset.card_le_card (edgeFinset_mono hFT)
    omega

open scoped Classical in
/-- Every finite simple graph admits a forest parity correction with at most
`|V| - 1` edges. The bound uses natural subtraction, and includes `V = ∅`. -/
theorem exists_forest_parity_correction (G : SimpleGraph V) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧
      F.edgeFinset.card ≤ Fintype.card V - 1 ∧
      ∀ v, Even ((G \ F).degree v) := by
  let P : SimpleGraph V → Prop := fun F => F ≤ G ∧ ∀ v, Even ((G \ F).degree v)
  have hP : ∃ F, P F := ⟨G, le_rfl, by simp⟩
  obtain ⟨F, hF⟩ := exists_minimalFor_of_wellFoundedLT P
    (fun F : SimpleGraph V => F.edgeFinset.card) hP
  have hFG : F ≤ G := hF.prop.1
  have hEven : ∀ v, Even ((G \ F).degree v) := hF.prop.2
  have hAcyclic : F.IsAcyclic := by
    intro u p hp
    let C : SimpleGraph V := p.toSubgraph.spanningCoe
    have hCF : C ≤ F := p.toSubgraph.spanningCoe_le
    have hC : ∀ v, Even (C.degree v) := even_degree_cycle p hp
    have hP' : P (F \ C) :=
      ⟨sdiff_le.trans hFG, even_complement_sdiff hFG hCF hEven hC⟩
    have hlt : F \ C < F := by
      refine lt_of_le_of_ne sdiff_le ?_
      intro heq
      have hc : C.Adj u p.snd := p.toSubgraph_adj_snd hp.not_nil
      have hf : (F \ C).Adj u p.snd := heq.symm ▸ hCF hc
      exact hf.2 hc
    have hcardlt : (F \ C).edgeFinset.card < F.edgeFinset.card :=
      Finset.card_lt_card (edgeFinset_strict_mono hlt)
    apply hF.not_lt hP'
    convert! hcardlt
  exact ⟨F, hFG, hAcyclic, card_edges_le_sub_one_of_isAcyclic hAcyclic, hEven⟩

open scoped Classical in
/-- The requested linear bound: deleting at most `|V|` edges makes every
degree even. The deleted edges can in fact be chosen to form a forest. -/
theorem exists_parity_correction (G : SimpleGraph V) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.edgeFinset.card ≤ Fintype.card V ∧
      ∀ v, Even ((G \ F).degree v) := by
  obtain ⟨F, hFG, _, hcard, hEven⟩ := exists_forest_parity_correction G
  exact ⟨F, hFG, hcard.trans (Nat.sub_le _ _), hEven⟩

open scoped Classical in
/-- Equivalently, an even-degree spanning subgraph can be obtained by losing
at most `|V| - 1` edges, and the lost edges form a forest. -/
theorem exists_even_subgraph (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, Even (H.degree v)) ∧
      (G \ H).IsAcyclic ∧ (G \ H).edgeFinset.card ≤ Fintype.card V - 1 := by
  obtain ⟨F, hFG, hForest, hcard, hEven⟩ := exists_forest_parity_correction G
  refine ⟨G \ F, sdiff_le, hEven, ?_, ?_⟩
  · simpa only [sdiff_sdiff_eq_self hFG] using hForest
  · simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card,
      sdiff_sdiff_eq_self hFG] using hcard

open scoped Classical in
lemma even_degree_sdiff {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hHG : H ≤ G) (hG : ∀ v, Even (G.degree v))
    (hH : ∀ v, Even (H.degree v)) :
    ∀ v, Even ((G \ H).degree v) := by
  classical
  intro v
  have hsum := degree_sdiff_add_degree hHG v
  have hsum' : (G \ H).degree v + H.degree v = G.degree v := by convert! hsum
  have heG := hG v
  have heH := hH v
  rw [← hsum'] at heG
  exact (Nat.even_add.mp heG).mpr heH

open scoped Classical in
/-- A prescribed subgraph of an even graph can be extended to an even
subgraph by adding a forest with at most `|V|-1` edges. -/
theorem exists_even_extension {V : Type*} [Fintype V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hG : ∀ v, Even (G.degree v)) :
    ∃ R : SimpleGraph V, T ≤ R ∧ R ≤ G ∧ (∀ v, Even (R.degree v)) ∧
      (R \ T).IsAcyclic ∧
      R.edgeFinset.card ≤ T.edgeFinset.card + (Fintype.card V - 1) := by
  classical
  obtain ⟨F, hF, hforest, hcard, heven⟩ := exists_forest_parity_correction (G \ T)
  have hFG : F ≤ G := hF.trans sdiff_le
  have hle : (G \ T) \ F ≤ G := sdiff_le.trans sdiff_le
  have heq : G \ ((G \ T) \ F) = T ⊔ F := by
    ext u v
    simp only [sdiff_adj, sup_adj]
    have h₁ : T.Adj u v → G.Adj u v := fun h => hTG h
    have h₂ : F.Adj u v → G.Adj u v := fun h => hFG h
    tauto
  refine ⟨T ⊔ F, le_sup_left, sup_le hTG hFG, ?_, ?_, ?_⟩
  · have hr : ∀ v, Even ((G \ ((G \ T) \ F)).degree v) := by
      apply even_degree_sdiff hle
      · convert! hG
      · convert! heven
    simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
      ← Nat.card_eq_fintype_card, heq] using hr
  · have hFT : (T ⊔ F) \ T = F := by
      ext u v
      simp only [sdiff_adj, sup_adj]
      have hn : F.Adj u v → ¬ T.Adj u v := fun h => (hF h).2
      tauto
    simpa only [hFT] using hforest
  · have hc : (T ⊔ F).edgeFinset.card ≤ T.edgeFinset.card + F.edgeFinset.card := by
      convert! Finset.card_union_le T.edgeFinset F.edgeFinset using 1
      simp only [edgeFinset_sup]
    convert! hc.trans (Nat.add_le_add_left hcard _)


open scoped Classical in
/-- A connected even graph contains a connected even spanning edge subgraph
with at most twice the tree edge bound. -/
theorem exists_sparse_connected_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : ∀ v, Even (G.degree v)) :
    ∃ R : SimpleGraph V, R ≤ G ∧ R.Connected ∧ (∀ v, Even (R.degree v)) ∧
      R.edgeFinset.card ≤ 2 * (Fintype.card V - 1) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  obtain ⟨R, hTR, hRG, hR, _, hcard⟩ := exists_even_extension hTG hG
  refine ⟨R, hRG, hT.connected.mono hTR, hR, ?_⟩
  have hcardT := hT.card_edgeFinset
  omega

end ParityForest
