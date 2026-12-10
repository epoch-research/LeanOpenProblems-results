import Submission.PhysicalDecomposition

/-!
# An exact parity subforest

Every finite simple graph has an acyclic spanning subgraph with the same degree
parities.  Minimize the number of edges among the parity representatives; any
cyclic walk gives a nonempty even-degree subgraph that can be deleted, a
contradiction.  A forest has at most `n - 1` edges, by extending it to a tree in
the complete graph (with the empty vertex type handled separately).

Both the forest and its complement retain the original vertex type, including
all isolated vertices.  No Eulerian-circuit existence assumption is needed.
-/

open SimpleGraph

namespace PhysicalGraph


variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

open scoped Classical in
/-- Equality of the actual degree parities at every original vertex. -/
def SameParity (G H : SimpleGraph V) : Prop :=
  ∀ v, Even (G.degree v) ↔ Even (H.degree v)

open scoped Classical in
lemma sameParity_iff_mod_two (G H : SimpleGraph V) :
    SameParity G H ↔ ∀ v, G.degree v % 2 = H.degree v % 2 := by
  simp only [SameParity, Nat.even_iff]
  constructor
  · intro h v
    have hg := Nat.mod_two_eq_zero_or_one (G.degree v)
    have hh := Nat.mod_two_eq_zero_or_one (H.degree v)
    have := h v
    omega
  · intro h v
    rw [h v]

open scoped Classical in
/-- Exact subtraction of degrees for a spanning subgraph. -/
lemma degree_sdiff_of_le (h : H ≤ G) (v : V) :
    (G \ H).degree v = G.degree v - H.degree v := by
  unfold SimpleGraph.degree
  rw [neighborFinset_sdiff, Finset.card_sdiff_of_subset]
  intro w hw
  exact (mem_neighborFinset _ _ _).mpr (h ((mem_neighborFinset _ _ _).mp hw))

open scoped Classical in
lemma degree_sdiff_add (h : H ≤ G) (v : V) :
    (G \ H).degree v + H.degree v = G.degree v := by
  rw [degree_sdiff_of_le h, Nat.sub_add_cancel (degree_le_of_le h)]

open scoped Classical in
lemma even_sdiff_degree_iff (h : H ≤ G) (v : V) :
    Even ((G \ H).degree v) ↔ (Even (G.degree v) ↔ Even (H.degree v)) := by
  rw [degree_sdiff_of_le h, Nat.even_sub (degree_le_of_le h)]

open scoped Classical in
lemma sameParity_sdiff_of_even (h : H ≤ G) (he : EvenGraph H) :
    SameParity (G \ H) G := by
  intro v
  have hh := even_sdiff_degree_iff h v
  rw [iff_true_intro (he v), iff_true] at hh
  convert hh using 1
  congr!

open scoped Classical in
lemma evenGraph_sdiff_iff (h : H ≤ G) : EvenGraph (G \ H) ↔ SameParity G H := by
  unfold EvenGraph SameParity
  apply forall_congr'
  intro v
  convert even_sdiff_degree_iff h v using 1
  congr!

open scoped Classical in
/-- A finite forest has at most `n - 1` edges, also for `n = 0`. -/
lemma card_edges_le_of_isAcyclic (h : G.IsAcyclic) :
    G.edgeFinset.card ≤ Fintype.card V - 1 := by
  cases isEmpty_or_nonempty V with
  | inl hv =>
    let := hv
    have hg : G = ⊥ := by
      ext v w
      exact isEmptyElim v
    simp [hg]
  | inr hv =>
    let := hv
    obtain ⟨T, hGT, _, ht⟩ :=
      (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top h
    have hcard := Finset.card_le_card (edgeFinset_mono hGT)
    have htree := ht.card_edgeFinset
    omega

open scoped Classical in
/-- An actual parity representative inside `G`, with no cycles. -/
theorem exists_acyclic_sameParity (G : SimpleGraph V) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧ SameParity F G := by
  let S : Set (SimpleGraph V) := {F | F ≤ G ∧ SameParity F G}
  have hne : S.Nonempty := ⟨G, le_rfl, fun _ => Iff.rfl⟩
  obtain ⟨F, hF, hmin⟩ :=
    Set.exists_min_image S (fun F => F.edgeFinset.card) (Set.toFinite S) hne
  have hacyc : F.IsAcyclic := by
    intro v p hp
    let C := p.toSubgraph.spanningCoe
    have hCF : C ≤ F := p.toSubgraph.spanningCoe_le
    have hCE : EvenGraph C := evenGraph_cycle_spanningCoe hp
    have hpar : SameParity (F \ C) G :=
      fun w => (sameParity_sdiff_of_even hCF hCE w).trans (hF.2 w)
    have hsmall := hmin (F \ C) ⟨sdiff_le.trans hF.1, hpar⟩
    have hcpos : 0 < C.edgeFinset.card := by
      apply Finset.card_pos.mpr
      refine ⟨s(v, p.snd), ?_⟩
      exact mem_edgeFinset.mpr (p.toSubgraph_adj_snd hp.not_nil)
    have hcle := Finset.card_le_card (edgeFinset_mono hCF)
    have hcard : (F \ C).edgeFinset.card = F.edgeFinset.card - C.edgeFinset.card := by
      rw [edgeFinset_sdiff, Finset.card_sdiff_of_subset (edgeFinset_mono hCF)]
    have hsmall' : F.edgeFinset.card ≤ (F \ C).edgeFinset.card := by
      convert hsmall using 1 <;> congr!
    rw [hcard] at hsmall'
    omega
  exact ⟨F, hF.1, hacyc, hF.2⟩

open scoped Classical in
/-- The exact parity forest: at most `n - 1` deleted edges, equal degree parities
at every vertex, and an even remainder on the unchanged vertex type. -/
theorem exists_parityForest (G : SimpleGraph V) :
    ∃ F : SimpleGraph V,
      F ≤ G ∧ F.IsAcyclic ∧ F.edgeFinset.card ≤ Fintype.card V - 1 ∧
      SameParity F G ∧ EvenGraph (G \ F) := by
  obtain ⟨F, hFG, hf, hp⟩ := exists_acyclic_sameParity G
  exact ⟨F, hFG, hf, card_edges_le_of_isAcyclic hf, hp,
    (evenGraph_sdiff_iff hFG).mpr (fun v => (hp v).symm)⟩

open scoped Classical in
/-- Modulo-two version of `exists_parityForest`, retaining all isolates. -/
theorem exists_parityForest_mod_two (G : SimpleGraph V) :
    ∃ F : SimpleGraph V,
      F ≤ G ∧ F.IsAcyclic ∧ F.edgeFinset.card ≤ Fintype.card V - 1 ∧
      (∀ v, F.degree v % 2 = G.degree v % 2) ∧ EvenGraph (G \ F) := by
  obtain ⟨F, hFG, hf, hc, hp, he⟩ := exists_parityForest G
  exact ⟨F, hFG, hf, hc, (sameParity_iff_mod_two F G).mp hp, he⟩

end PhysicalGraph
