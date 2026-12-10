import Submission.EGInterfaces

/-!
# Cost and parity reduction

Exact decompositions add as multisets. To reduce to the even-degree case,
choose a smallest set of edges whose deletion leaves an even graph. It is a
forest, so the deleted edges can be paid for individually at linear cost.
-/

namespace EG

namespace Cost

theorem zero : Cost 0 0 := ⟨0, by simp, by simp, by simp⟩

theorem mono {E : Multiset Edge} {k l : ℕ} (h : Cost E k) (hkl : k ≤ l) : Cost E l := by
  obtain ⟨ps, hp, hs, hc⟩ := h
  exact ⟨ps, hp, hs, hc.trans hkl⟩

theorem add {E E' : Multiset Edge} {k l : ℕ} (h : Cost E k) (h' : Cost E' l) :
    Cost (E + E') (k + l) := by
  obtain ⟨ps, hp, hs, hc⟩ := h
  obtain ⟨qs, hq, ht, hd⟩ := h'
  refine ⟨ps + qs, ?_, by simp [hs, ht], ?_⟩
  · intro p hm
    exact (Multiset.mem_add.mp hm).elim (hp p) (hq p)
  · simpa only [Multiset.card_add] using Nat.add_le_add hc hd

/-- Combine exact decompositions of disjoint edge finsets. -/
theorem union_of_disjoint {E F : Edges} {k l : ℕ} (h : Cost E.val k) (h' : Cost F.val l)
    (hd : Disjoint E F) : Cost (E ∪ F).val (k + l) := by
  rw [← Finset.disjUnion_eq_union E F hd]
  exact h.add h'

end Cost

theorem cost_singletons (E : Multiset Edge) : Cost E E.card := by
  refine ⟨E.map (fun e => {e}), ?_, Multiset.sum_map_singleton E, by simp⟩
  intro p hp
  obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp hp
  exact Or.inl ⟨e, rfl⟩

theorem Valid.mono_edges {V : Finset ℕ} {E F : Edges} (h : Valid V E) (hF : F ⊆ E) :
    Valid V F := fun x y hxy => h x y (hF hxy)

theorem Across.mono_edges {A : Set ℕ} {E F : Edges} (h : Across A E) (hF : F ⊆ E) :
    Across A F := fun x y hxy => h x y (hF hxy)

@[simp] theorem mem_restrict {E : Edges} {S : Finset ℕ} {e : Edge} :
    e ∈ restrict E S ↔ e ∈ E ∧ ∀ x ∈ e, x ∈ S := by
  classical
  exact Finset.mem_filter

@[simp] theorem mk_mem_restrict {E : Edges} {S : Finset ℕ} {x y : ℕ} :
    s(x, y) ∈ restrict E S ↔ s(x, y) ∈ E ∧ x ∈ S ∧ y ∈ S := by
  rw [mem_restrict, Sym2.ball]

theorem restrict_subset (E : Edges) (S : Finset ℕ) : restrict E S ⊆ E :=
  fun _ he => (mem_restrict.mp he).1

theorem Valid.restrict {V : Finset ℕ} {E : Edges} (h : Valid V E) (S : Finset ℕ) :
    Valid S (restrict E S) := by
  intro x y hxy
  obtain ⟨he, hx, hy⟩ := mk_mem_restrict.mp hxy
  exact ⟨hx, hy, (h x y he).2.2⟩

@[simp] theorem restrict_eq_self {V : Finset ℕ} {E : Edges} (h : Valid V E) :
    restrict E V = E := by
  apply Finset.Subset.antisymm (restrict_subset E V)
  intro e he
  induction e using Sym2.ind with
  | h x y => exact mk_mem_restrict.mpr ⟨he, (h x y he).1, (h x y he).2.1⟩

section Parity

open SimpleGraph

private def GraphEven {W : Type*} (G : SimpleGraph W) : Prop :=
  ∀ v, Even (G.neighborSet v).ncard

private theorem graphEven_cycle {W : Type*} {G : SimpleGraph W} {v : W} {p : G.Walk v v}
    (hp : p.IsCycle) : GraphEven p.toSubgraph.spanningCoe := by
  intro w
  by_cases h : (p.toSubgraph.spanningCoe.neighborSet w).Nonempty
  · rw [hp.isCycles_spanningCoe_toSubgraph h]; decide
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

/-- A smallest set of edges whose deletion leaves even degrees has no cycle:
putting a cycle back preserves parity and strictly shrinks the deletion set. -/
private theorem forest_error {W : Type*} [Fintype W] (G : SimpleGraph W) :
    ∃ F ≤ G, F.IsAcyclic ∧ GraphEven (G \ F) := by
  classical
  let P (k : ℕ) := ∃ F : SimpleGraph W, F ≤ G ∧ GraphEven (G \ F) ∧ F.edgeSet.ncard = k
  have ex : ∃ k, P k := ⟨_, G, le_rfl, by simp [GraphEven], rfl⟩
  obtain ⟨F, hFG, hEven, hsize⟩ := Nat.find_spec ex
  refine ⟨F, hFG, ?_, hEven⟩
  intro v p hp
  let K := p.toSubgraph.spanningCoe
  have hK : K ≤ F := p.toSubgraph.spanningCoe_le
  have hne : K ≠ ⊥ := by
    intro h
    have hz : (K.neighborSet v).ncard = 2 := hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support
    simp [h] at hz
  have hlt : F \ K < F := sdiff_lt_left.mpr fun hd => hne (disjoint_self.mp (hd.mono_right hK))
  have hnext : GraphEven (G \ (F \ K)) := by
    rw [sdiff_sdiff_eq_sdiff_sup (hK.trans hFG)]
    intro w
    have hd : Disjoint (G \ F) K := disjoint_sdiff_self_left.mono_right hK
    rw [neighborSet_sup, Set.ncard_union_eq (disjoint_neighborSet.mpr hd w)]
    exact (hEven w).add (graphEven_cycle hp w)
  have hP : P (F \ K).edgeSet.ncard := ⟨_, sdiff_le.trans hFG, hnext, rfl⟩
  have hmin := Nat.find_min' ex hP
  have hless := Set.ncard_lt_ncard (edgeSet_strict_mono hlt)
  omega

open scoped Classical in
private theorem forest_card_le {W : Type*} [Fintype W] {G : SimpleGraph W} (h : G.IsAcyclic) :
    G.edgeFinset.card ≤ Fintype.card W - 1 := by
  classical
  cases isEmpty_or_nonempty W with
  | inl he => simpa using G.card_edgeFinset_le_card_choose_two
  | inr hv =>
    obtain ⟨T, hGT, _, ht⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic (le_top (a := G)) h
    have hle := Finset.card_le_card (edgeFinset_mono hGT)
    have hcard := ht.card_edgeFinset
    omega

/-- Transfer evenness on the vertex subtype to the filtered `neigh` finset. -/
private theorem evenDegrees_of_adj {V : Finset ℕ} {E : Edges} (G : SimpleGraph V)
    (adj : ∀ x y : V, G.Adj x y ↔ s(x.val, y.val) ∈ E) (he : GraphEven G) :
    EvenDegrees V E := by
  classical
  intro x hx
  let v : V := ⟨x, hx⟩
  have hmap : (G.neighborFinset v).map (Function.Embedding.subtype _) = neigh E x V := by
    ext y
    constructor
    · intro hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_filter.mpr ⟨w.property, (adj v w).mp ((G.mem_neighborFinset v w).mp hw)⟩
    · intro hy
      obtain ⟨hyV, hxy⟩ := Finset.mem_filter.mp hy
      let w : V := ⟨y, hyV⟩
      exact Finset.mem_map.mpr ⟨w, (G.mem_neighborFinset v w).mpr ((adj v w).mpr hxy), rfl⟩
  rw [← hmap, Finset.card_map, neighborFinset_def, ← Set.ncard_eq_toFinset_card']
  exact he v

/-- Delete at most `|V| - 1` edges to obtain an even-degree spanning subgraph. -/
theorem parity_reduce_pred (V : Finset ℕ) (E : Edges) (h : Valid V E) :
    ∃ R : Edges, R ⊆ E ∧ EvenDegrees V R ∧ (E \ R).card ≤ V.card - 1 := by
  classical
  let G : SimpleGraph V := {
    Adj := fun x y => s(x.val, y.val) ∈ E
    symm := ⟨fun _ _ hxy => Sym2.eq_swap ▸ hxy⟩
    loopless := ⟨fun x hxx => (h x x hxx).2.2 rfl⟩ }
  obtain ⟨F, _, hF, he⟩ := forest_error G
  let f : Sym2 V ↪ Edge := (Function.Embedding.subtype (· ∈ V)).sym2Map
  let D := F.edgeFinset.map f
  have hD (x y : V) : s(x.val, y.val) ∈ D ↔ F.Adj x y := by
    change f s(x, y) ∈ F.edgeFinset.map f ↔ _
    rw [Finset.mem_map', mem_edgeFinset, mem_edgeSet]
  refine ⟨E \ D, Finset.sdiff_subset, evenDegrees_of_adj (G \ F) ?_ he, ?_⟩
  · intro x y
    rw [Finset.mem_sdiff, hD, sdiff_adj]
  · calc
      (E \ (E \ D)).card ≤ D.card := by
        rw [sdiff_sdiff_right_self]
        exact Finset.card_le_card Finset.inter_subset_right
      _ = F.edgeFinset.card := F.edgeFinset.card_map f
      _ ≤ V.card - 1 := by simpa using forest_card_le hF

end Parity

theorem parity_reduce (V : Finset ℕ) (E : Edges) (h : Valid V E) :
    ∃ R : Edges, R ⊆ E ∧ EvenDegrees V R ∧ (E \ R).card ≤ V.card := by
  obtain ⟨R, hR, he, hc⟩ := parity_reduce_pred V E h
  exact ⟨R, hR, he, hc.trans (Nat.sub_le _ _)⟩

/-- Pay for the even subgraph with the hypothesis and for the omitted forest
with singleton pieces; both budgets are at most the number of vertices. -/
theorem bipartite_of_even (H : ∀ V E, Valid V E → EvenDegrees V E →
    ∀ A, Across A E → Cost E.val V.card) : BipartiteBound := by
  rintro V E hv ⟨A, hA⟩
  change Across A E at hA
  obtain ⟨R, hR, he, hc⟩ := parity_reduce V E hv
  have core := H V R (hv.mono_edges hR) he A (hA.mono_edges hR)
  have rest : Cost (E \ R).val V.card := (cost_singletons _).mono hc
  simpa only [Finset.union_sdiff_of_subset hR, two_mul] using
    core.union_of_disjoint rest disjoint_sdiff_self_right

end EG
