import Submission.Template
import Submission.CostBasic

/-! # Realizing an aliased template

Substitute the routed core visits into each quotient ring. Its connectors are precisely the
original wires, so the resulting pieces and the singletons indexed by `T.F` partition the
complement of the residual core graph. No positive-length assumption is made on the routes.
-/

namespace EG184.Template

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {P : SimpleGraph V} {K : Finset V} {q : ℕ} {col : V → Fin q} (T : Template P K col)
variable (p : ∀ i : T.Visit, (P.induce (K : Set V)).Walk (T.start i) (T.stop i))

private abbrev incl (K : Finset V) : ↥K ↪ V := Function.Embedding.subtype (· ∈ K)

/-- The block at an outside position stays a singleton. At a core position use all vertices
of the routed visit, including both terminals (only once for a nil walk). -/
private def block (c : Fin T.n) (i : Fin (T.ring c).n) : List V :=
  if h : T.src c i ∈ K then (p ⟨⟨c, i⟩, h⟩).support.map (incl K) else [T.src c i]

private theorem block_ne_nil (c i) : T.block p c i ≠ [] := by
  by_cases h : T.src c i ∈ K
  · rw [block, dif_pos h, ne_eq, List.map_eq_nil_iff]
    exact (p _).support_ne_nil
  · simp [block, h]

private theorem block_ends (c i) :
    (T.block p c i).head (T.block_ne_nil p c i) = T.src c i ∧
      (T.block p c i).getLast (T.block_ne_nil p c i) = T.dst c i := by
  by_cases h : T.src c i ∈ K
  · simp only [block, dif_pos h, List.head_map, List.getLast_map, Walk.head_support, Walk.getLast_support]
    exact ⟨rfl, rfl⟩
  · simp [block, h, T.dst_eq_src_of_out h]

private theorem block_nodup (hp : ∀ i, (p i).IsPath) (c i) : (T.block p c i).Nodup := by
  by_cases h : T.src c i ∈ K
  · rw [block, dif_pos h]
    exact (hp _).support_nodup.map (incl K).injective
  · simp [block, h]

private theorem block_disjoint
    (hs : ∀ i j, T.group i = T.group j → i ≠ j → (p i).support.Disjoint (p j).support) (c) :
    Pairwise fun i j => (T.block p c i).Disjoint (T.block p c j) := by
  have outside (x : V) (hx : x ∉ K) (l : List ↥K) : x ∉ l.map (incl K) := by
    rintro h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    exact hx a.property
  intro i j hij
  by_cases hi : T.src c i ∈ K <;> by_cases hj : T.src c j ∈ K
  · rw [block, dif_pos hi, block, dif_pos hj]
    apply List.disjoint_map (incl K).injective
    apply hs ⟨⟨c, i⟩, hi⟩ ⟨⟨c, j⟩, hj⟩ rfl
    intro h
    exact hij (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)
  · simpa only [block, dif_pos hi, dif_neg hj, List.disjoint_singleton] using outside _ hj _
  · simpa only [block, dif_neg hi, dif_pos hj, List.singleton_disjoint] using outside _ hi _
  · have hsrc : T.src c i ≠ T.src c j := fun h => hij <| (T.ring c).v.injective <|
      (T.hs c i).symm.trans ((congrArg (tag K col) h).trans (T.hs c j))
    simp [block, hi, hj, hsrc.symm]

/-- The edge set of one expanded ring. The first term contains only edges inside the core;
the second contains exactly one original outer wire per position. -/
private noncomputable def routedEdges (c : Fin T.n) : Finset (Sym2 V) :=
  Finset.univ.biUnion (fun i => Ring.pathEdges (T.block p c i)) ∪
    Finset.univ.image (fun i => T.wire ⟨c, i⟩)

private theorem piece_routedEdges (hp : ∀ i, (p i).IsPath)
    (hs : ∀ i j, T.group i = T.group j → i ≠ j → (p i).support.Disjoint (p j).support) (c) :
    Piece (T.routedEdges p c) := by
  have hw : (T.ring c).connector (T.block p c) (T.block_ne_nil p c) = fun i => T.wire ⟨c, i⟩ := by
    funext i
    rw [Ring.connector, (T.block_ends p c i).2, (T.block_ends p c ((T.ring c).next i)).1]
    rfl
  simpa only [hw, routedEdges] using (T.ring c).piece_expand (T.block p c) (T.block_ne_nil p c)
    (T.block_nodup p hp c) (T.block_disjoint p hs c)

private theorem mem_block_edges (c i) (e : Sym2 V) :
    e ∈ Ring.pathEdges (T.block p c i) ↔ ∃ h : T.src c i ∈ K,
      e ∈ (incl K).sym2Map '' (p ⟨⟨c, i⟩, h⟩).edgeSet := by
  by_cases h : T.src c i ∈ K
  · rw [block, dif_pos h, Ring.pathEdges_map, Ring.pathEdges_support]
    simp [Finset.mem_map, Set.mem_image, h]
  · simp [block, h]

private theorem mem_routedEdges (c) (e : Sym2 V) :
    e ∈ T.routedEdges p c ↔ (∃ i : T.Visit, T.group i = c ∧ e ∈ (incl K).sym2Map '' (p i).edgeSet) ∨
      ∃ i, T.wire ⟨c, i⟩ = e := by
  simp only [routedEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and, T.mem_block_edges p]
  apply or_congr_left
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨⟨⟨c, i⟩, hi⟩, rfl, he⟩
  · rintro ⟨⟨⟨d, i⟩, hi⟩, rfl, he⟩
    exact ⟨i, hi, he⟩

private theorem wire_outer (z : T.Pos) : T.wire z ∈ (Outer P K).edgeSet := T.adj _ _

private theorem classify_outer (e : Sym2 V) :
    e ∈ (Outer P K).edgeSet ↔ e ∈ T.F ∨ ∃ z, T.wire z = e := by
  rw [← mem_edgeFinset, ← T.cover]
  simp [wire]

omit [Fintype V] [DecidableEq V] in
private theorem notMem_outer_of_lift {s : Set (Sym2 ↥K)} {e : Sym2 V}
    (he : e ∈ (incl K).sym2Map '' s) : e ∉ (Outer P K).edgeSet := by
  obtain ⟨a, _, rfl⟩ := he
  induction a using Sym2.inductionOn with
  | _ u v => exact fun h => h.2.elim (· u.property) (· v.property)

private theorem routedEdges_pairwise
    (hd : (Set.univ : Set T.Visit).PairwiseDisjoint fun i => (p i).edgeSet) :
    Pairwise fun c d => Disjoint (T.routedEdges p c) (T.routedEdges p d) := by
  intro c d hcd
  apply Finset.disjoint_left.mpr
  intro e hc hd'
  rcases (T.mem_routedEdges p c e).mp hc with ⟨i, hi, he⟩ | ⟨a, rfl⟩
  · rcases (T.mem_routedEdges p d e).mp hd' with ⟨j, hj, hf⟩ | ⟨b, hb⟩
    · have hij : i ≠ j := fun h => hcd (hi.symm.trans ((congrArg T.group h).trans hj))
      exact Set.disjoint_left.mp (Set.disjoint_image_of_injective (incl K).sym2Map.injective
        (hd (Set.mem_univ i) (Set.mem_univ j) hij)) he hf
    · exact notMem_outer_of_lift he (hb ▸ T.wire_outer ⟨d, b⟩)
  · rcases (T.mem_routedEdges p d _).mp hd' with ⟨_, _, he⟩ | ⟨b, hb⟩
    · exact notMem_outer_of_lift he (T.wire_outer ⟨c, a⟩)
    · exact hcd (congrArg Sigma.fst (T.inj hb)).symm

private theorem notMem_routedEdges_of_mem_F {e : Sym2 V} (he : e ∈ T.F) (c) :
    e ∉ T.routedEdges p c := by
  intro h
  rcases (T.mem_routedEdges p c e).mp h with ⟨_, _, hf⟩ | ⟨a, rfl⟩
  · exact notMem_outer_of_lift hf ((T.classify_outer e).mpr (Or.inl he))
  · exact Finset.disjoint_left.mp T.disj he
      (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨c, a⟩ : T.Pos)))

private theorem cover_routedEdges (e : Sym2 V) :
    e ∈ (Outer P K).edgeSet ∪ (incl K).sym2Map '' (⋃ i, (p i).edgeSet) ↔
      (∃ c, e ∈ T.routedEdges p c) ∨ e ∈ T.F := by
  simp only [Set.mem_union, T.classify_outer, Set.image_iUnion, Set.mem_iUnion, T.mem_routedEdges p]
  constructor
  · rintro ((h | ⟨⟨c, a⟩, h⟩) | ⟨i, h⟩)
    · exact Or.inr h
    · exact Or.inl ⟨c, Or.inr ⟨a, h⟩⟩
    · exact Or.inl ⟨T.group i, Or.inl ⟨i, rfl, h⟩⟩
  · rintro (⟨c, ⟨i, _, h⟩ | ⟨a, h⟩⟩ | h)
    · exact Or.inr ⟨i, h⟩
    · exact Or.inl (Or.inr ⟨⟨c, a⟩, h⟩)
    · exact Or.inl (Or.inl h)

omit [Fintype V] [DecidableEq V] in
/-- Removing the embedded residual leaves the outer graph and precisely the embedded used
edges, not all the edges between visited vertices. -/
private theorem edgeSet_sdiff_residual (s : Set (Sym2 ↥K)) (hs : s ⊆ (P.induce (K : Set V)).edgeSet) :
    (P \ ((P.induce (K : Set V)).deleteEdges s).map (incl K)).edgeSet =
      (Outer P K).edgeSet ∪ (incl K).sym2Map '' s := by
  have hsplit : P.edgeSet = (Outer P K).edgeSet ∪ (incl K).sym2Map '' (P.induce (K : Set V)).edgeSet := by
    rw [← edgeSet_map, ← edgeSet_sup, edgeSet_inj]
    ext u v
    change P.Adj u v ↔ (Outer P K).Adj u v ∨ (P.induce (K : Set V)).spanningCoe.Adj u v
    rw [spanningCoe_induce_adj]
    change P.Adj u v ↔ (P.Adj u v ∧ (u ∉ K ∨ v ∉ K)) ∨ P.Adj u v ∧ u ∈ K ∧ v ∈ K
    tauto
  rw [edgeSet_sdiff, edgeSet_map, edgeSet_deleteEdges, Set.image_sdiff (incl K).sym2Map.injective,
    hsplit, Set.union_sdiff_distrib]
  congr 1
  · exact Disjoint.sdiff_eq_left (Set.disjoint_left.mpr fun _ he h => notMem_outer_of_lift h.1 he)
  · exact Set.sdiff_sdiff_cancel_left (Set.image_mono hs)

/-- A finite indexed partition bounds the optimum without choosing an enumeration of its
image (and without any nonemptiness assumption on the index type). -/
private theorem cost_le_indexed {I : Type*} [Fintype I] (G : SimpleGraph V) (C : I → Finset (Sym2 V))
    (hp : ∀ i, Piece (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (hu : ∀ e, e ∈ G.edgeSet ↔ ∃ i, e ∈ C i) : cost G ≤ Fintype.card I := by
  have hD : Parts G (Finset.univ.image C) := by
    apply Parts.of_biUnion
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact hp i
    · intro s hs t ht hst
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      exact hd (ne_of_apply_ne C hst)
    · ext e
      simp [Finset.image_biUnion, hu]
  exact (cost_le hD).trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- The routed template spends at most one piece per ring and one per edge in `T.F`. The
only graph still to be partitioned lives on `K` itself. -/
theorem cost_le_count_add_residual (hp : ∀ i, (p i).IsPath)
    (hd : (Set.univ : Set T.Visit).PairwiseDisjoint fun i => (p i).edgeSet)
    (hs : ∀ i j, T.group i = T.group j → i ≠ j → (p i).support.Disjoint (p j).support) :
    cost P ≤ T.n + T.F.card + cost ((P.induce (K : Set V)).deleteEdges (⋃ i, (p i).edgeSet)) := by
  let U := ⋃ i, (p i).edgeSet
  let J := (P.induce (K : Set V)).deleteEdges U
  have hle : J.map (incl K) ≤ P := (map_monotone _ (deleteEdges_le U)).trans (P.spanningCoe_induce_le _)
  have hU : U ⊆ (P.induce (K : Set V)).edgeSet := Set.iUnion_subset fun i _ h => (p i).edges_subset_edgeSet h
  let C : Fin T.n ⊕ ↥T.F → Finset (Sym2 V) := Sum.elim (T.routedEdges p) (fun a => {a.val})
  have hparts : cost (P \ J.map (incl K)) ≤ Fintype.card (Fin T.n ⊕ ↥T.F) := by
    apply cost_le_indexed _ C
    · rintro (c | a)
      · exact T.piece_routedEdges p hp hs c
      · exact Piece.singleton a.val
    · rintro (c | a) (d | b) hne
      · exact T.routedEdges_pairwise p hd (ne_of_apply_ne Sum.inl hne)
      · exact Finset.disjoint_singleton_right.mpr (T.notMem_routedEdges_of_mem_F p b.property c)
      · exact Finset.disjoint_singleton_left.mpr (T.notMem_routedEdges_of_mem_F p a.property d)
      · exact Finset.disjoint_singleton.mpr fun h => hne (congrArg Sum.inr (Subtype.ext h))
    · intro e
      rw [edgeSet_sdiff_residual U hU]
      simpa [C, U] using T.cover_routedEdges p e
  have hcount : cost (P \ J.map (incl K)) ≤ T.n + T.F.card := by simpa using hparts
  calc
    cost P ≤ cost (J.map (incl K)) + cost (P \ J.map (incl K)) := cost_le_add_cost_sdiff hle
    _ = cost (P \ J.map (incl K)) + cost J := by rw [cost_map, Nat.add_comm]
    _ ≤ _ := Nat.add_le_add_right hcount _

/-- **Realization bound.** Replacing all named visits by the specified paths costs no more
than the aliased optimum plus the optimum on the unused core edges. -/
theorem cost_le_aliased_add_residual (hp : ∀ i, (p i).IsPath)
    (hd : (Set.univ : Set T.Visit).PairwiseDisjoint fun i => (p i).edgeSet)
    (hs : ∀ i j, T.group i = T.group j → i ≠ j → (p i).support.Disjoint (p j).support) :
    cost P ≤ cost (Aliased P K col) + cost ((P.induce (K : Set V)).deleteEdges (⋃ i, (p i).edgeSet)) :=
  (T.cost_le_count_add_residual p hp hd hs).trans (Nat.add_le_add_right T.bound _)

end EG184.Template
