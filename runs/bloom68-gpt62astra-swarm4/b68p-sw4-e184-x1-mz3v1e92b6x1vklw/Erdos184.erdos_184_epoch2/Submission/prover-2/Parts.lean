import Submission.Preparation

/-!
# The minimum size of a cycle-or-edge decomposition

`P` counts parts, not vertices: isolated vertices need not appear in a decomposition.
Suprema, differences and `star` keep the ambient vertex type. When a smaller vertex count
is needed in a bound, `induce` changes the type. No linear bound is assumed for `P`.
-/

open SimpleGraph Erdos184Preparation
open scoped Classical

namespace Erdos184.Packing

variable {V : Type*} [Fintype V]

private def Achievable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ Q ∈ D, IsCycleOrEdge Q.coe) ∧ IsDecomposition G D ∧ D.card = k

private theorem achievable_nonempty (G : SimpleGraph V) : ∃ k, Achievable G k := by
  obtain ⟨D, hedges, hD, _⟩ := singleton_decomposition G
  exact ⟨D.card, D, fun Q hQ ↦ Or.inr (hedges Q hQ), hD, rfl⟩

/-- Minimum number of parts in an edge decomposition into cycles and single edges. Requiring
only the proposition `Finite` makes this number independent of the choice of enumeration,
including different decidability instances on vertex subtypes. -/
noncomputable def P {U : Type*} [Finite U] (G : SimpleGraph U) : ℕ :=
  letI := Fintype.ofFinite U
  Nat.find (achievable_nonempty G)

private theorem P_eq_find (G : SimpleGraph V) : P G = Nat.find (achievable_nonempty G) := by
  let m (i : Fintype V) := Nat.find (@achievable_nonempty V i G)
  exact congrArg m (Subsingleton.elim (Fintype.ofFinite V) ‹Fintype V›)

/-- The minimum is attained, even for a graph with no edges. -/
theorem exists_decomposition_card_eq_P (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ Q ∈ D, IsCycleOrEdge Q.coe) ∧ IsDecomposition G D ∧
      D.card = P G := (P_eq_find G).symm ▸ Nat.find_spec (achievable_nonempty G)

theorem P_le_of_decomposition {G : SimpleGraph V} {D : Finset G.Subgraph}
    (hparts : ∀ Q ∈ D, IsCycleOrEdge Q.coe) (hD : IsDecomposition G D) : P G ≤ D.card :=
  (P_eq_find G).symm ▸ Nat.find_min' (achievable_nonempty G) ⟨D, hparts, hD, rfl⟩

theorem P_le_edgeFinset_card (G : SimpleGraph V) [Fintype G.edgeSet] : P G ≤ G.edgeFinset.card := by
  obtain ⟨D, hedges, hD, hcard⟩ := singleton_decomposition G
  exact (P_le_of_decomposition (fun Q hQ ↦ Or.inr (hedges Q hQ)) hD).trans hcard

@[simp] theorem P_bot : P (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using P_le_edgeFinset_card (⊥ : SimpleGraph V))

/-- Change the ambient graph of a part without changing its vertex set or adjacency. -/
private def retarget {G H : SimpleGraph V} (Q : H.Subgraph) (h : Q.spanningCoe ≤ G) : G.Subgraph where
  verts := Q.verts
  Adj := Q.Adj
  adj_sub a := h a
  edge_vert := Q.edge_vert
  symm := Q.symm

private def liftPiece {G H : SimpleGraph V} (hle : H ≤ G) (Q : H.Subgraph) : G.Subgraph :=
  retarget Q (Q.spanningCoe_le.trans hle)

omit [Fintype V] in
private theorem disjoint_liftPieces {G H : SimpleGraph V} (hle : H ≤ G) {D : Finset H.Subgraph}
    (hD : IsDecomposition H D) :
    Set.PairwiseDisjoint (D.image (liftPiece hle) : Set G.Subgraph) Subgraph.edgeSet := by
  intro S hS T hT hne
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hT
  exact hD.1 ha hb (ne_of_apply_ne _ hne)

/-- Glue optimal decompositions of edge-disjoint graphs on the same vertex type. The
vertex sets of the two graphs' pieces need not be disjoint. -/
theorem P_sup_le {H K : SimpleGraph V} (hd : Disjoint H K) : P (H ⊔ K) ≤ P H + P K := by
  obtain ⟨D, hpartsD, hD, hcD⟩ := exists_decomposition_card_eq_P H
  obtain ⟨E, hpartsE, hE, hcE⟩ := exists_decomposition_card_eq_P K
  let l := liftPiece (le_sup_left : H ≤ H ⊔ K)
  let r := liftPiece (le_sup_right : K ≤ H ⊔ K)
  refine (P_le_of_decomposition (D := D.image l ∪ E.image r) ?_ ⟨?_, ?_⟩).trans ?_
  · intro Q hQ
    rcases Finset.mem_union.mp hQ with h | h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact hpartsD q hq
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact hpartsE q hq
  · rw [Finset.coe_union]
    apply (disjoint_liftPieces le_sup_left hD).union (disjoint_liftPieces le_sup_right hE)
    intro S hS T hT _
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hT
    exact (disjoint_edgeSet.mpr hd).mono a.edgeSet_subset b.edgeSet_subset
  · simp only [Finset.set_biUnion_union, Finset.set_biUnion_finset_image]
    change (⋃ a ∈ D, a.edgeSet) ∪ (⋃ b ∈ E, b.edgeSet) = (H ⊔ K).edgeSet
    rw [hD.2, hE.2, edgeSet_sup]
  · rw [← hcD, ← hcE]
    exact (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)

/-- Remove any spanning subgraph, at the cost of its own decomposition. -/
theorem P_le_add_sdiff {G H : SimpleGraph V} (hle : H ≤ G) : P G ≤ P H + P (G \ H) := by
  simpa only [sup_sdiff_cancel_right hle] using (P_sup_le (disjoint_sdiff_self_right : Disjoint H (G \ H)))

/-- A piece on its own vertices still costs at most one part after adding isolated vertices. -/
theorem P_spanningCoe_le_one {G : SimpleGraph V} (Q : G.Subgraph) (hQ : IsCycleOrEdge Q.coe) :
    P Q.spanningCoe ≤ 1 := by
  let T : Q.spanningCoe.Subgraph := retarget Q le_rfl
  suffices h : P Q.spanningCoe ≤ ({T} : Finset Q.spanningCoe.Subgraph).card by simpa using h
  apply P_le_of_decomposition
  · intro Q' hmem
    obtain rfl := Finset.mem_singleton.mp hmem
    exact hQ
  · constructor
    · simp
    · rw [Finset.set_biUnion_singleton]
      rfl

/-- A closed simple cycle yields a single legal piece (on the walk's vertex set). -/
theorem isCycleOrEdge_toSubgraph {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    IsCycleOrEdge p.toSubgraph.coe := by
  refine Or.inl ⟨p.toSubgraph_connected.coe, fun w ↦ ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.property)

/-- Remove exactly the edges of one cycle; all other edges and ambient vertices are retained. -/
theorem P_le_cycle_add_sdiff {G : SimpleGraph V} {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    P G ≤ 1 + P (G \ p.toSubgraph.spanningCoe) :=
  (P_le_add_sdiff p.toSubgraph.spanningCoe_le).trans
    (Nat.add_le_add_right (P_spanningCoe_le_one p.toSubgraph (isCycleOrEdge_toSubgraph hp)) _)

section Transport

variable {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

private theorem isCycleOrEdge_of_iso (e : G ≃g H) (h : IsCycleOrEdge G) : IsCycleOrEdge H := by
  rcases h with ⟨hc, hd⟩ | h1
  · refine Or.inl ⟨e.connected_iff.mp hc, fun w ↦ ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    exact (e.degree_eq v).trans (hd v)
  · exact Or.inr (e.card_edgeFinset_eq.symm.trans h1)

/-- Push a minimizing decomposition through an injective graph homomorphism. It suffices
that every target *edge* is hit: vertices outside the image can be isolated. -/
theorem P_le_of_copy (f : Copy G H) (hcover : H.edgeSet ⊆ Sym2.map f '' G.edgeSet) : P H ≤ P G := by
  obtain ⟨D, hparts, hD, hcard⟩ := exists_decomposition_card_eq_P G
  let F := Subgraph.map f.toHom
  refine (P_le_of_decomposition (D := D.image F) ?_ ⟨?_, ?_⟩).trans (Finset.card_image_le.trans hcard.le)
  · intro Q hQ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hQ
    exact isCycleOrEdge_of_iso (f.isoSubgraphMap q) (hparts q hq)
  · intro Q hQ R hR hne
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hR
    change Disjoint (q.map f.toHom).edgeSet (r.map f.toHom).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective f.injective) (hD.1 hq hr (ne_of_apply_ne F hne))
  · apply Set.Subset.antisymm (Set.iUnion₂_subset fun Q _ ↦ Q.edgeSet_subset)
    intro e he
    obtain ⟨e', he', rfl⟩ := hcover he
    rw [← hD.2] at he'
    obtain ⟨q, hq, heq⟩ := Set.mem_iUnion₂.mp he'
    refine Set.mem_iUnion₂.mpr ⟨F q, Finset.mem_image_of_mem _ hq, ?_⟩
    exact (Subgraph.edgeSet_map f.toHom q).symm ▸ Set.mem_image_of_mem _ heq

omit [Fintype V] [Fintype W] in
private theorem iso_covers_edges (e : G ≃g H) : H.edgeSet ⊆ Sym2.map e.toCopy '' G.edgeSet := by
  intro x hx
  obtain ⟨y, hy⟩ := e.mapEdgeSet.surjective ⟨x, hx⟩
  exact ⟨y.val, y.property, congrArg Subtype.val hy⟩

/-- Graph isomorphisms, including between different universes, preserve the optimum. -/
theorem P_congr (e : G ≃g H) : P G = P H :=
  le_antisymm (P_le_of_copy e.symm.toCopy (iso_covers_edges e.symm)) (P_le_of_copy e.toCopy (iso_covers_edges e))

@[simp] theorem P_map_equiv (e : V ≃ W) (G : SimpleGraph V) : P (G.map e) = P G :=
  (P_congr (Iso.map e G)).symm

/-- Padding a graph with isolated vertices does not require extra parts. -/
theorem P_map_le (e : V ↪ W) (G : SimpleGraph V) : P (G.map e) ≤ P G :=
  P_le_of_copy (Embedding.map e G).toCopy (G.edgeSet_map e).le

end Transport

theorem P_spanningCoe_le {S : Set V} (H : SimpleGraph S) : P H.spanningCoe ≤ P H :=
  P_map_le (Function.Embedding.subtype _) H

/-- A bound on the induced vertex type applies to the original graph if `S` contains all
nonisolated vertices. There is no monotonicity claim for an arbitrary induced subgraph. -/
theorem P_le_induce_of_support_subset (G : SimpleGraph V) (S : Set V) (h : G.support ⊆ S) :
    P G ≤ P (G.induce S) :=
  calc P G = P (G.induce S).spanningCoe := congrArg P ((G.spanningCoe_induce_eq_self S).mpr h).symm
       _ ≤ P (G.induce S) := P_spanningCoe_le _

/-- The same-ambient graph of edges with at least one endpoint in `S`. -/
def star (G : SimpleGraph V) (S : Set V) : SimpleGraph V := G \ (G.induce (Sᶜ)).spanningCoe

omit [Fintype V] in
theorem spanningCoe_induce_adj {G : SimpleGraph V} {S : Set V} {u v : V} :
    (G.induce S).spanningCoe.Adj u v ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  constructor
  · intro h
    exact ⟨G.spanningCoe_induce_le S h, Subgraph.mem_of_adj_spanningCoe _ h,
      Subgraph.mem_of_adj_spanningCoe _ h.symm⟩
  · rintro ⟨h, hu, hv⟩
    exact ⟨h.ne, ⟨u, hu⟩, ⟨v, hv⟩, h, rfl, rfl⟩

omit [Fintype V] in
@[simp] theorem star_adj {G : SimpleGraph V} {S : Set V} {u v : V} :
    (star G S).Adj u v ↔ G.Adj u v ∧ (u ∈ S ∨ v ∈ S) := by
  simp only [star, sdiff_adj, spanningCoe_induce_adj, Set.mem_compl_iff]
  tauto

omit [Fintype V] in
theorem star_disjoint_rest (G : SimpleGraph V) (S : Set V) :
    Disjoint (star G S) (G.induce (Sᶜ)).spanningCoe := disjoint_sdiff_self_right.symm

omit [Fintype V] in
theorem star_sup_rest (G : SimpleGraph V) (S : Set V) :
    star G S ⊔ (G.induce (Sᶜ)).spanningCoe = G := by
  rw [sup_comm, star, sup_sdiff_cancel_right (G.spanningCoe_induce_le _)]

omit [Fintype V] in
theorem support_star_subset {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hn : ∀ ⦃u v⦄, u ∈ S → G.Adj u v → v ∈ T) : (star G S).support ⊆ T := by
  intro u ⟨v, huv⟩
  obtain ⟨h, hu | hv⟩ := star_adj.mp huv
  · exact hST hu
  · exact hn hv h.symm

/-- Split off every edge incident to `S` and recurse on the actual vertex type `Sᶜ`. -/
theorem P_le_star_add_induce_compl (G : SimpleGraph V) (S : Set V) :
    P G ≤ P (star G S) + P (G.induce (Sᶜ)) := calc
  _ = P (star G S ⊔ (G.induce (Sᶜ)).spanningCoe) := congrArg P (star_sup_rest G S).symm
  _ ≤ P (star G S) + P (G.induce (Sᶜ)).spanningCoe := P_sup_le (star_disjoint_rest G S)
  _ ≤ _ := Nat.add_le_add_left (P_spanningCoe_le (G.induce (Sᶜ))) _

/-- If a local region contains the star's support, both terms can be charged on their
actual induced vertex types. Region `T` may overlap the vertices in `Sᶜ`. -/
theorem P_le_star_induce_add_induce_compl (G : SimpleGraph V) (S T : Set V)
    (h : (star G S).support ⊆ T) : P G ≤ P ((star G S).induce T) + P (G.induce (Sᶜ)) :=
  (P_le_star_add_induce_compl G S).trans (Nat.add_le_add_right (P_le_induce_of_support_subset _ _ h) _)

omit [Fintype V] in
/-- Removing even more than the star (e.g. cycles that used some extra edges) also leaves
only edges supported on `Sᶜ`. -/
theorem support_sdiff_subset_compl_of_star_le {G H : SimpleGraph V} {S : Set V} (hs : star G S ≤ H) :
    (G \ H).support ⊆ Sᶜ := by
  intro u ⟨v, h⟩ hu
  exact h.2 (hs (star_adj.mpr ⟨h.1, Or.inl hu⟩))

theorem P_le_add_induce_sdiff {G H : SimpleGraph V} (S : Set V) (hle : H ≤ G) (hs : star G S ≤ H) :
    P G ≤ P H + P ((G \ H).induce (Sᶜ)) :=
  (P_le_add_sdiff hle).trans (Nat.add_le_add_left
    (P_le_induce_of_support_subset _ _ (support_sdiff_subset_compl_of_star_le hs)) _)

/-- The star itself splits into internal edges and a bipartite cut. -/
theorem P_star_le_induce_add_between (G : SimpleGraph V) (S : Set V) :
    P (star G S) ≤ P (G.induce S) + P (G.between S (Sᶜ)) := by
  have hle : (G.induce S).spanningCoe ≤ star G S := by
    intro u v h
    obtain ⟨hG, hu, _⟩ := spanningCoe_induce_adj.mp h
    exact star_adj.mpr ⟨hG, Or.inl hu⟩
  have hrest : star G S \ (G.induce S).spanningCoe = G.between S (Sᶜ) := by
    ext u v
    simp only [sdiff_adj, star_adj, spanningCoe_induce_adj, between_adj, Set.mem_compl_iff]
    tauto
  have h := P_le_add_sdiff hle
  rw [hrest] at h
  exact h.trans (Nat.add_le_add_right (P_spanningCoe_le (G.induce S)) _)

omit [Fintype V] in
theorem star_singleton_edgeFinset (G : SimpleGraph V) (v : V) [Fintype (star G {v}).edgeSet]
    [DecidableEq V] [Fintype (G.neighborSet v)] : (star G {v}).edgeFinset = G.incidenceFinset v := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [mem_edgeFinset, mem_edgeSet, star_adj, Set.mem_singleton_iff, mem_incidenceFinset,
      mk'_mem_incidenceSet_iff]
    tauto

/-- Pay for the incident edges individually when retiring one low-degree vertex. -/
theorem P_le_degree_add_induce_compl (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    P G ≤ G.degree v + P (G.induce ({v}ᶜ : Set V)) := by
  have h := P_le_edgeFinset_card (star G {v})
  rw [star_singleton_edgeFinset, card_incidenceFinset_eq_degree] at h
  exact (P_le_star_add_induce_compl G {v}).trans (Nat.add_le_add_right h _)

/-- Switch between the optimum and an actual decomposition satisfying a real budget. -/
theorem P_cast_le_iff (G : SimpleGraph V) (b : ℝ) : (P G : ℝ) ≤ b ↔
    ∃ D : Finset G.Subgraph, (∀ Q ∈ D, IsCycleOrEdge Q.coe) ∧ IsDecomposition G D ∧ (D.card : ℝ) ≤ b := by
  constructor
  · intro h
    obtain ⟨D, hparts, hD, heq⟩ := exists_decomposition_card_eq_P G
    exact ⟨D, hparts, hD, by rwa [heq]⟩
  · rintro ⟨D, hparts, hD, h⟩
    exact (Nat.cast_le.mpr (P_le_of_decomposition hparts hD)).trans h

theorem P_le_card_choose_two (G : SimpleGraph V) : P G ≤ (Fintype.card V).choose 2 :=
  (P_le_edgeFinset_card G).trans card_edgeFinset_le_card_choose_two

universe u

/-- Uniform linear bound, in numerical form. -/
def LinearPBound (C : ℝ) : Prop :=
  ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U), (P G : ℝ) ≤ C * Fintype.card U

/-- The analogous input bound restricted to bipartite graphs. -/
def BipartitePBound (C : ℝ) : Prop :=
  ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U), G.IsBipartite →
    (P G : ℝ) ≤ C * Fintype.card U

/-- It suffices to prove a uniform bound on the standard finite vertex types `Fin n`. -/
theorem linearPBound_of_fin {C : ℝ}
    (h : ∀ n (G : SimpleGraph (Fin n)), (P G : ℝ) ≤ C * n) : LinearPBound.{u} C := by
  intro U _ _ G
  simpa only [P_map_equiv] using h (Fintype.card U) (G.map (Fintype.equivFin U))

theorem bipartitePBound_of_decompositions {C : ℝ}
    (h : ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U), G.IsBipartite →
      ∃ D : Finset G.Subgraph, (∀ Q ∈ D, IsCycleOrEdge Q.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * Fintype.card U) : BipartitePBound.{u} C :=
  fun G hG ↦ (P_cast_le_iff G _).mpr (h G hG)

/-- Variant for an input theorem that returns a natural-number cardinality bound. -/
theorem bipartitePBound_of_decompositions_nat {B : ℕ}
    (h : ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U), G.IsBipartite →
      ∃ D : Finset G.Subgraph, (∀ Q ∈ D, IsCycleOrEdge Q.coe) ∧ IsDecomposition G D ∧
        D.card ≤ B * Fintype.card U) : BipartitePBound.{u} B := by
  intro U _ _ G hG
  obtain ⟨D, hparts, hD, hc⟩ := h G hG
  exact_mod_cast (P_le_of_decomposition hparts hD).trans hc

/-- A bipartite estimate only needs to charge a set containing the nonisolated vertices. -/
theorem P_bipartite_le_of_support_subset {C : ℝ} (hC : BipartitePBound.{u} C)
    {U : Type u} [Fintype U] (G : SimpleGraph U) (hG : G.IsBipartite) (S : Set U) (hs : G.support ⊆ S) :
    (P G : ℝ) ≤ C * Fintype.card S :=
  (Nat.cast_le.mpr (P_le_induce_of_support_subset G S hs)).trans
    (hC (G.induce S) (Colorable.of_hom (Embedding.induce S).toHom hG))

/-- This is the decomposition statement from the problem, up to definitional equality of
its cycle-or-edge predicate. No conjecture or disproof from `Submission.Spec` is imported. -/
abbrev AsymptoticDecompositionBound : Prop :=
  ∃ f : ℕ → ℝ, (f =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U),
      ∃ D : Finset G.Subgraph, (∀ Q ∈ D, IsCycleOrEdge Q.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card U)

/-- Turn a uniform numerical estimate into the target theorem by taking `f n = C*n`. -/
theorem asymptotic_bound_of_linearP (h : ∃ C : ℝ, LinearPBound.{u} C) : AsymptoticDecompositionBound.{u} := by
  obtain ⟨C, hC⟩ := h
  exact ⟨fun n ↦ C * n, Asymptotics.isBigO_const_mul_self _ _ _, fun G ↦ (P_cast_le_iff G _).mp (hC G)⟩

/-- The converse is also valid: finitely many sizes below the Big-O threshold can be
absorbed into one linear constant using the elementary edge bound. Includes `card U = 0`. -/
theorem exists_linearP_of_asymptotic_bound (h : AsymptoticDecompositionBound.{u}) :
    ∃ C : ℝ, LinearPBound.{u} C := by
  obtain ⟨f, hf, hD⟩ := h
  obtain ⟨B, hB⟩ := hf.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hB
  refine ⟨max B (N : ℝ), ?_⟩
  intro U _ _ G
  by_cases hlarge : N ≤ Fintype.card U
  · calc (P G : ℝ) ≤ f (Fintype.card U) := (P_cast_le_iff G _).mpr (hD G)
         _ ≤ ‖f (Fintype.card U)‖ := Real.le_norm_self _
         _ ≤ B * Fintype.card U := by simpa only [Real.norm_natCast] using hN _ hlarge
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  · have hn : P G ≤ N * Fintype.card U := calc
      _ ≤ (Fintype.card U).choose 2 := P_le_card_choose_two G
      _ ≤ (Fintype.card U) ^ 2 := Nat.choose_le_pow _ _
      _ = Fintype.card U * Fintype.card U := pow_two _
      _ ≤ _ := Nat.mul_le_mul_right _ (le_of_not_ge hlarge)
    calc (P G : ℝ) ≤ (N : ℝ) * Fintype.card U := by exact_mod_cast hn
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

theorem asymptotic_bound_iff_exists_linearP :
    AsymptoticDecompositionBound.{u} ↔ ∃ C : ℝ, LinearPBound.{u} C :=
  ⟨exists_linearP_of_asymptotic_bound, asymptotic_bound_of_linearP⟩

end Erdos184.Packing
