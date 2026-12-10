import Submission.Cost

/-! # From partitions of labelled edges to decompositions of simple graphs

An embedding into `ℕ` labels the vertices of an arbitrary finite graph. We lift the
ordered vertices of each cycle piece back to a walk, retaining its exact edge set.
Consequently a partition in the labelled graph gives a subgraph decomposition of no
greater cardinality, without requiring the vertex type to be nonempty.
-/

open Filter SimpleGraph

namespace EG

/-- A connected 2-regular graph or a graph with a single edge. -/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

namespace Bridge

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (lab : V ↪ ℕ)

open scoped Classical in
/-- The ambient edge set, with vertices relabelled by the embedding `lab`. -/
noncomputable def labelledEdges : Edges := G.edgeFinset.image (Sym2.map lab)

theorem on_labelledEdges : On (Finset.univ.map lab) (labelledEdges G lab) := by
  classical
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  refine ⟨fun h => not_isDiag_of_mem_edgeFinset hd ((Sym2.isDiag_map lab.injective).mp h), ?_⟩
  intro x hx
  obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hx
  exact Finset.mem_map_of_mem lab (Finset.mem_univ a)

private theorem lift_adj {x y : ℕ} (h : s(x,y) ∈ labelledEdges G lab) :
    ∃ a b : V, lab a = x ∧ lab b = y ∧ G.Adj a b := by
  classical
  obtain ⟨e, he, hm⟩ := Finset.mem_image.mp h
  induction e using Sym2.ind with
  | h a b =>
    have hab : G.Adj a b := mem_edgeFinset.mp he
    rcases Sym2.eq_iff.mp hm with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨a, b, hx, hy, hab⟩
    · exact ⟨b, a, hx, hy, hab.symm⟩

/-- Lift all successive labelled edges, with prescribed preimages of the two ends.
Both the support and the edge list are retained, including their order. -/
private theorem walk_of_steps (a b : V) (xs : List ℕ)
    (h : ∀ e ∈ steps (lab a) (xs ++ [lab b]), e ∈ labelledEdges G lab) :
    ∃ p : G.Walk a b, p.support.map lab = lab a :: (xs ++ [lab b]) ∧
      p.edges.map (Sym2.map lab) = steps (lab a) (xs ++ [lab b]) := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨v, w, hv, hw, hvw⟩ := lift_adj G lab (x := lab a) (y := lab b) (h _ (by simp [steps]))
    have hab : G.Adj a b := by simpa [lab.injective hv, lab.injective hw] using hvw
    exact ⟨hab.toWalk, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨v, w, hv, hw, hvw⟩ := lift_adj G lab (x := lab a) (y := x) (h _ (by simp [steps]))
    have hav : v = a := lab.injective hv
    subst v
    subst x
    obtain ⟨p, hs, he⟩ := ih w (fun e hmem => h e (List.mem_cons_of_mem _ hmem))
    exact ⟨p.cons hvw, by simp [hs], by simp [Walk.edges_cons, he, steps]⟩

/-- A cyclically ordered nodup list with at least three vertices lifts to a genuine
simple closed walk. Its labelled edges are exactly `cycE l`. -/
theorem exists_cycle_of_cycE {l : List ℕ} (hn : l.Nodup) (hlen : 3 ≤ l.length)
    (hsub : cycE l ⊆ labelledEdges G lab) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ (p.edges.map (Sym2.map lab)).toFinset = cycE l := by
  cases l with
  | nil => simp at hlen
  | cons x xs =>
    have hx : ∃ v, lab v = x := by
      cases xs with
      | nil => simp at hlen
      | cons y ys =>
        obtain ⟨v, _, hv, _, _⟩ := lift_adj G lab (x := x) (y := y) (hsub (by simp [cycE, steps]))
        exact ⟨v, hv⟩
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨p, hs, he⟩ := walk_of_steps G lab v v xs (fun _ hm => hsub (List.mem_toFinset.mpr hm))
    have hlen' : 3 ≤ p.length := by
      have h := congrArg List.length hs
      simp only [List.length_map, Walk.length_support, List.length_cons, List.length_append,
        List.length_nil] at h hlen
      omega
    have hp : ¬p.Nil := fun h => (by omega : p.length ≠ 0) (Walk.length_eq_zero_iff.mpr h)
    have ht : p.tail.IsPath := by
      apply Walk.IsPath.mk'
      rw [p.support_tail_of_not_nil hp, ← List.nodup_map_iff lab.injective, List.map_tail, hs]
      exact List.nodup_append_comm.mpr hn
    exact ⟨v, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨ht, hlen'⟩,
      congrArg List.toFinset he⟩

open scoped Classical in
/-- The subgraph of a lifted cycle is connected and 2-regular on its own vertex set,
not a spanning subgraph with extra isolated vertices. -/
theorem realize_cycE {l : List ℕ} (hn : l.Nodup) (hlen : 3 ≤ l.length)
    (hsub : cycE l ⊆ labelledEdges G lab) :
    ∃ H : G.Subgraph, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2 ∧
      ∀ e : Sym2 V, e ∈ H.edgeSet ↔ Sym2.map lab e ∈ cycE l := by
  obtain ⟨_, p, hp, he⟩ := exists_cycle_of_cycE G lab hn hlen hsub
  refine ⟨p.toSubgraph, p.toSubgraph_connected.coe, ?_, ?_⟩
  · intro w
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
    exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.prop)
  · intro e
    rw [p.mem_edges_toSubgraph, ← he, List.mem_toFinset,
      List.mem_map_of_injective (Sym2.map.injective lab.injective)]

open scoped Classical in
private theorem isCycleOrEdge_of_singleton {H : G.Subgraph} {e : Sym2 V}
    (hs : H.edgeSet = {e}) : IsCycleOrEdge H.coe := by
  right
  have hc : H.edgeSet.ncard = H.coe.edgeSet.ncard := by
    rw [← H.image_coe_edgeSet_coe]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← hc, hs, Set.ncard_singleton]

open scoped Classical in
theorem realize_piece {P : Edges} (hP : Piece P) (hsub : P ⊆ labelledEdges G lab) :
    ∃ H : G.Subgraph, IsCycleOrEdge H.coe ∧
      ∀ e : Sym2 V, e ∈ H.edgeSet ↔ Sym2.map lab e ∈ P := by
  rcases hP with ⟨e, rfl⟩ | ⟨l, hn, hlen, rfl⟩
  · induction e using Sym2.ind with
    | h x y =>
      obtain ⟨a, b, rfl, rfl, hab⟩ := lift_adj G lab (hsub (Finset.mem_singleton_self _))
      have hs := edgeSet_subgraphOfAdj hab
      refine ⟨G.subgraphOfAdj hab, isCycleOrEdge_of_singleton G hs, fun e => ?_⟩
      rw [hs, Set.mem_singleton_iff, Finset.mem_singleton]
      exact (Sym2.map.injective lab.injective).eq_iff.symm
  · obtain ⟨H, hc, hr, he⟩ := realize_cycE G lab hn hlen hsub
    refine ⟨H, Or.inl ⟨hc, fun v => ?_⟩, he⟩
    have hv := hr v
    rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at hv ⊢
    exact hv

open scoped Classical in
/-- Realize each labelled piece, preserving its edges and not increasing the number
of parts. Edge-disjointness and coverage are pulled back along `Sym2.map lab`. -/
theorem realize_part {D : Finset Edges} (h : Part (labelledEdges G lab) D) :
    ∃ T : Finset G.Subgraph, (∀ H ∈ T, IsCycleOrEdge H.coe) ∧
      IsDecomposition G T ∧ T.card ≤ D.card := by
  have hpart (P : D) := realize_piece G lab (h.1 P P.prop) (h.subset_of_mem P.prop)
  choose H hH hedges using hpart
  let T := D.attach.image H
  have hmem (P : D) : H P ∈ T := Finset.mem_image_of_mem _ (D.mem_attach _)
  refine ⟨T, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans_eq Finset.card_attach⟩
  · intro U hU
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hU
    exact hH P
  · intro U hU W hW hne
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp (show U ∈ T from hU)
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp (show W ∈ T from hW)
    have d : Disjoint P.val Q.val := h.2.1 P.prop Q.prop
      (fun he => hne (congrArg H (Subtype.ext he)))
    exact Set.disjoint_left.mpr fun e he hf =>
      Finset.disjoint_left.mp d ((hedges P e).mp he) ((hedges Q e).mp hf)
  · refine Set.Subset.antisymm (Set.iUnion_subset fun U => Set.iUnion_subset fun _ =>
      U.edgeSet_subset) ?_
    intro e he
    have hm : Sym2.map lab e ∈ labelledEdges G lab :=
      Finset.mem_image_of_mem _ (mem_edgeFinset.mpr he)
    rw [← h.2.2] at hm
    obtain ⟨P, hP, heP⟩ := Finset.mem_biUnion.mp hm
    let i : D := ⟨P, hP⟩
    exact Set.mem_iUnion.mpr ⟨H i, Set.mem_iUnion.mpr ⟨hmem i, (hedges i e).mpr heP⟩⟩

end Bridge

open scoped Classical in
/-- A uniform linear bound for the labelled cost implies the Erdős–Gallai statement. -/
theorem erdos_184_of_cost (C : ℝ)
    (h : ∀ (S : Vert) (E : Edges), On S E → (cost E : ℝ) ≤ C * S.card) :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  refine ⟨fun n => C * (n : ℝ), Asymptotics.isBigO_const_mul_self C _ _, ?_⟩
  intro V _ _ G
  let lab : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  obtain ⟨D, hD, cD⟩ := exists_part_cost (Bridge.labelledEdges G lab)
  obtain ⟨T, hpieces, hT, cT⟩ := Bridge.realize_part G lab hD
  refine ⟨T, hpieces, hT, ?_⟩
  calc
    (T.card : ℝ) ≤ (cost (Bridge.labelledEdges G lab) : ℝ) := by exact_mod_cast cT.trans_eq cD
    _ ≤ C * (Fintype.card V : ℝ) := by simpa using h _ _ (Bridge.on_labelledEdges G lab)

open scoped Classical in
/-- Variant where the input estimate, including the constant, is entirely in `ℕ`. -/
theorem erdos_184_of_nat_cost (C : ℕ)
    (h : ∀ (S : Vert) (E : Edges), On S E → cost E ≤ C * S.card) :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  apply erdos_184_of_cost (C : ℝ)
  intro S E hSE
  exact_mod_cast h S E hSE

end EG
