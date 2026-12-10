import Submission.Core
import FormalConjecturesUtil

/-!
# From integral partition budgets to graph decompositions

Label the vertices of a finite graph by distinct natural numbers. A closed word in
those labels lifts to a cycle walk in the original graph, and disjoint unions in a
`Budget` lift to edge-disjoint unions of families of subgraphs.
-/

namespace EG184

open SimpleGraph Filter

/-- The piece predicate, stated on a graph so it also applies to the coercion of a subgraph. -/
abbrev CycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (label : V ↪ ℕ)

/-- Encode both endpoints of every edge, without choosing an orientation. -/
noncomputable def encodedEdges : Edges :=
  open scoped Classical in G.edgeFinset.map label.sym2Map

private theorem liftAdj {a b : ℕ} (he : s(a, b) ∈ encodedEdges G label) :
    ∃ x y : V, label x = a ∧ label y = b ∧ G.Adj x y := by
  classical
  obtain ⟨x, y, hxy, h⟩ := Sym2.exists.mp (Finset.mem_map.mp he)
  have hadj : G.Adj x y := mem_edgeFinset.mp hxy
  rcases Sym2.rel_iff.mp (Sym2.exact h) with h | h
  · exact ⟨x, y, h.1, h.2, hadj⟩
  · exact ⟨y, x, h.2, h.1, hadj.symm⟩

private theorem encoded_supported : Supported (Finset.univ.map label) (encodedEdges G label) := by
  intro e he a ha
  obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨v, _, rfl⟩ := Sym2.mem_map.mp ha
  exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩

private theorem encoded_loopless : Loopless (encodedEdges G label) := by
  intro a ha
  obtain ⟨x, y, hx, hy, hxy⟩ := liftAdj G label ha
  exact hxy.ne (label.injective (hx.trans hy.symm))

private theorem edgeSet_cons_cons (a b : ℕ) (t : Word) :
    edgeSet (a :: b :: t) = insert s(a, b) (edgeSet (b :: t)) := by
  change (s(a, b) :: wordEdges (b :: t)).toFinset = _
  rw [List.toFinset_cons]

/-- Lift a word with prescribed endpoints. The inclusion of its edges supplies each
successive adjacency; injectivity makes the lifts agree at their common endpoint. -/
private theorem liftWalk (u v : V) (t : Word)
    (hs : edgeSet ((label u :: t) ++ [label v]) ⊆ encodedEdges G label) :
    ∃ p : G.Walk u v, p.support.map label = (label u :: t) ++ [label v] := by
  classical
  induction t generalizing u with
  | nil =>
    have he : label.sym2Map s(u, v) ∈ encodedEdges G label :=
      hs (by change s(label u, label v) ∈ edgeSet [label u, label v]; simp [edgeSet_cons_cons])
    have huv : G.Adj u v := mem_edgeFinset.mp ((Finset.mem_map' label.sym2Map).mp he)
    exact ⟨huv.toWalk, rfl⟩
  | cons b t ih =>
    change edgeSet (label u :: b :: (t ++ [label v])) ⊆ _ at hs
    rw [edgeSet_cons_cons, Finset.insert_subset_iff] at hs
    obtain ⟨x, y, hx, rfl, hxy⟩ := liftAdj G label hs.1
    obtain rfl : x = u := label.injective hx
    obtain ⟨p, hp⟩ := ih y hs.2
    exact ⟨.cons hxy p, by simp only [Walk.support_cons, List.map_cons, hp, List.cons_append]⟩

private theorem liftCycle {w : Word} (hw : Closed w) (hs : edgeSet w ⊆ encodedEdges G label) :
    ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.support.map label = w := by
  obtain ⟨a, t, rfl, hlen, hnd⟩ := hw
  have ha : ∃ u, label u = a := by
    cases t with
    | nil => simp at hlen
    | cons b t =>
      change edgeSet (a :: b :: (t ++ [a])) ⊆ _ at hs
      rw [edgeSet_cons_cons, Finset.insert_subset_iff] at hs
      obtain ⟨u, _, hu, _, _⟩ := liftAdj G label hs.1
      exact ⟨u, hu⟩
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨p, hp⟩ := liftWalk G label u u t hs
  have hl : 3 ≤ p.length := by
    have h := congrArg List.length hp
    simp only [List.length_map, Walk.length_support, List.length_append,
      List.length_singleton] at h
    omega
  refine ⟨u, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hl⟩, hp⟩
  apply List.Nodup.of_map label
  rw [p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)), List.map_tail, hp]
  change (t ++ [label u]).Nodup
  exact List.nodup_append_comm.mpr hnd

omit [Fintype V] in
private theorem mem_walk_edges {u v : V} (p : G.Walk u v) (e : Sym2 V) :
    e ∈ p.toSubgraph.edgeSet ↔ label.sym2Map e ∈ edgeSet (p.support.map label) := by
  have he : p.edges.map label.sym2Map = wordEdges (p.support.map label) := by
    simp only [Walk.edges_eq_zipWith_support, List.map_zipWith, Lovasz.edges, ← List.map_tail,
      List.zipWith_map, Function.Embedding.sym2Map_apply, Sym2.map_mk]
  rw [p.mem_edges_toSubgraph, List.mem_toFinset, ← he,
    List.mem_map_of_injective label.sym2Map.injective]

omit [Fintype V] in
private theorem card_coe_edges (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card', ← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

open scoped Classical in
private theorem liftAtom {P : Edges} (hP : Atom P) (hs : P ⊆ encodedEdges G label) :
    ∃ H : G.Subgraph, CycleOrEdge H.coe ∧ ∀ e : Sym2 V, e ∈ H.edgeSet ↔ label.sym2Map e ∈ P := by
  rcases hP with hsingle | ⟨w, hw, rfl⟩
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hsingle
    obtain ⟨x, y, hxy, rfl⟩ :=
      Sym2.exists.mp (Finset.mem_map.mp (Finset.singleton_subset_iff.mp hs))
    have hadj : G.Adj x y := mem_edgeFinset.mp hxy
    refine ⟨G.subgraphOfAdj hadj, Or.inr ?_, fun d ↦ ?_⟩
    · rw [card_coe_edges, edgeSet_subgraphOfAdj, Set.ncard_singleton]
    · rw [edgeSet_subgraphOfAdj, Set.mem_singleton_iff, Finset.mem_singleton,
        label.sym2Map.injective.eq_iff]
  · obtain ⟨x, p, hpc, hp⟩ := liftCycle G label hw hs
    refine ⟨p.toSubgraph, Or.inl ⟨p.toSubgraph_connected.coe, ?_⟩, fun e ↦ ?_⟩
    · intro u
      rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
      exact hpc.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp u.2)
    · rw [← hp]
      exact mem_walk_edges G label p e

open scoped Classical in
/-- For a partial budget, coverage is measured against the preimage of its encoded
edge set. This lets disjointness pass to the two lifted families in the union case. -/
private theorem liftBudget {P : Edges} {k : ℕ} (hb : Budget P k) (hs : P ⊆ encodedEdges G label) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, CycleOrEdge H.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (·.edgeSet) ∧
      (∀ e : Sym2 V, (∃ H ∈ D, e ∈ H.edgeSet) ↔ label.sym2Map e ∈ P) ∧ D.card ≤ k := by
  induction hb with
  | empty => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | atom hP =>
    obtain ⟨H, hH, he⟩ := liftAtom G label hP hs
    exact ⟨{H}, by simpa using hH, by simp, by simpa using he, by simp⟩
  | @union P Q k l hd _ _ ihP ihQ =>
    obtain ⟨D₁, h₁, pd₁, cov₁, n₁⟩ := ihP (Finset.Subset.trans Finset.subset_union_left hs)
    obtain ⟨D₂, h₂, pd₂, cov₂, n₂⟩ := ihQ (Finset.Subset.trans Finset.subset_union_right hs)
    refine ⟨D₁ ∪ D₂, ?_, ?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add n₁ n₂)⟩
    · intro H hH
      exact (Finset.mem_union.mp hH).elim (h₁ H) (h₂ H)
    · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
      refine ⟨pd₁, pd₂, ?_⟩
      intro H hH K hK _
      apply Set.disjoint_left.mpr
      intro e heH heK
      exact Finset.disjoint_left.mp hd ((cov₁ e).mp ⟨H, hH, heH⟩) ((cov₂ e).mp ⟨K, hK, heK⟩)
    · intro e
      simp only [Finset.mem_union, ← cov₁, ← cov₂, or_and_right, exists_or]

open scoped Classical in
/-- A minimum budget of the encoded graph bounds the size of an actual graph decomposition. -/
theorem decomposition_le_cost :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, CycleOrEdge H.coe) ∧
      IsDecomposition G D ∧ D.card ≤ cost (encodedEdges G label) := by
  obtain ⟨D, hD, hdisj, hcover, hcard⟩ :=
    liftBudget G label (budget_cost (encodedEdges G label)) (Finset.Subset.refl _)
  refine ⟨D, hD, ⟨hdisj, ?_⟩, hcard⟩
  ext e
  simp only [Set.mem_iUnion, exists_prop, hcover, encodedEdges, Finset.mem_map', mem_edgeFinset]

open scoped Classical in
/-- An absolute linear bound for integral budgets implies the positive asymptotic
cycle-and-edge decomposition statement for finite simple graphs. -/
theorem erdos_184_of_cost_bound
    (bound : ∃ C : ℕ, ∀ (A : Finset ℕ) (E : Edges),
      Supported A E → Loopless E → cost E ≤ C * A.card) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph, (∀ H ∈ D, CycleOrEdge H.coe) ∧
          IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, hC⟩ := bound
  refine ⟨fun n ↦ (C : ℝ) * n, Asymptotics.isBigO_const_mul_self _ _ _, ?_⟩
  intro V _ _ G
  let label : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  obtain ⟨D, hD, hdecomp, hcard⟩ := decomposition_le_cost G label
  refine ⟨D, hD, hdecomp, ?_⟩
  have hb := hC _ _ (encoded_supported G label) (encoded_loopless G label)
  have hle : D.card ≤ C * Fintype.card V := by simpa using hcard.trans hb
  change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hle

end EG184
