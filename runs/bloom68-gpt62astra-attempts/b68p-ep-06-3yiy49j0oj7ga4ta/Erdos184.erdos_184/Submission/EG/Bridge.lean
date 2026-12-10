import Submission.EG.Contracts
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition

/-!
# From labeled edge partitions to graph decompositions

Embed the vertex type into the natural numbers. In the mapped graph, a list-cycle
is a closed walk whose tail is a path. Lift the walk back along the embedding and
use its subgraph, so that a cycle piece has no extra isolated vertices.
-/

namespace EG

open Filter SimpleGraph

/-- The graph predicate used by the conjecture. -/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

universe u

open scoped Classical in
/-- The target proposition, polymorphic in the universe of vertices. -/
def Target : Prop :=
  ∃ f : ℕ → ℝ,
    (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ (D : Finset G.Subgraph),
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V)

namespace Bridge

variable {V W : Type*}

/-- Containing all the consecutive unordered pairs suffices for a walk. -/
private lemma chain_of_pathEdges [DecidableEq W] {J : SimpleGraph W} {l : List W}
    (h : (pathEdges l : Set (Sym2 W)) ⊆ J.edgeSet) : l.IsChain J.Adj := by
  induction l using List.twoStepInduction with
  | nil => exact .nil
  | singleton a => exact .singleton _
  | cons_cons a b t _ ih =>
    have hs : pathEdges (a :: b :: t) = insert s(a, b) (pathEdges (b :: t)) := by
      simp [pathEdges]
    rw [hs] at h
    exact .cons_cons (J.mem_edgeSet.mp (h (Finset.mem_insert_self ..)))
      (ih b fun _ he ↦ h (Finset.mem_insert_of_mem he))

/-- The walk obtained by closing the list uses exactly `cycEdges l`. -/
private lemma cycle_walk [DecidableEq W] {J : SimpleGraph W} {l : List W}
    (hn : l.Nodup) (hl : 3 ≤ l.length) (h : (cycEdges l : Set (Sym2 W)) ⊆ J.edgeSet) :
    ∃ a, ∃ p : J.Walk a a, p.IsCycle ∧ p.edgeSet = (cycEdges l : Set (Sym2 W)) := by
  obtain _ | ⟨a, t⟩ := l
  · simp at hl
  let c := (a :: t) ++ [a]
  have hc : c.IsChain J.Adj := chain_of_pathEdges h
  have hne : c ≠ [] := by simp [c]
  let p : J.Walk a a := (Walk.ofSupport c hne hc).copy rfl (by simp [c])
  have hs : p.support = c := calc
    p.support = (Walk.ofSupport c hne hc).support := Walk.support_copy _ _ _
    _ = c := Walk.support_ofSupport hne hc
  have hlen : p.length = (a :: t).length := by
    have he := p.length_support
    rw [hs, List.length_append, List.length_singleton] at he
    omega
  refine ⟨a, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen ▸ hl⟩, ?_⟩
  · have hp : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    rw [Walk.isPath_def, p.support_tail_of_not_nil hp, hs]
    exact List.nodup_append_comm.mpr (show ([a] ++ t).Nodup from hn)
  · rw [← p.coe_edges_toFinset, Walk.edges_eq_zipWith_support, hs]
    rfl

/-- Every step of a walk starting in the image of `f` lifts. No inverse of `f`
outside its image (and in particular no inhabitant of `V`) is needed. -/
private lemma lift_walk (f : V ↪ W) {G : SimpleGraph V} {x y : W} (p : (G.map f).Walk x y) :
    ∀ a : V, f a = x → ∃ b, ∃ q : G.Walk a b, f b = y ∧ q.support.map f = p.support := by
  induction p with
  | nil =>
    intro a ha
    exact ⟨a, .nil, ha, by simp [ha]⟩
  | cons h p ih =>
    intro a ha
    obtain ⟨a', b, hab, ha', hb⟩ := (map_adj f G _ _).mp h
    obtain rfl := f.injective (ha'.trans ha.symm)
    obtain ⟨c, q, hc, hq⟩ := ih b hb
    exact ⟨c, q.cons hab, hc, by simp [hq, ha]⟩

variable {G : SimpleGraph V}

private lemma card_piece (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective), Set.ncard_eq_toFinset_card']
  rfl

variable [Fintype V]

open scoped Classical in
private lemma walk_cycle_piece {a : V} {p : G.Walk a a} (hp : p.IsCycle) :
    IsCycleOrEdge p.toSubgraph.coe := by
  refine Or.inl ⟨p.toSubgraph_connected.coe, fun x ↦ ?_⟩
  rw [Subgraph.coe_degree]
  change Fintype.card (p.toSubgraph.neighborSet x.val) = 2
  simpa [Set.ncard, Nat.card_eq_fintype_card] using hp.ncard_neighborSet_toSubgraph_eq_two
    (p.mem_verts_toSubgraph.mp x.property)

open scoped Classical in
/-- Realize a labeled piece and record its full edge set in the label type. -/
private lemma realize [DecidableEq W] (f : V ↪ W) {P : Edges W} (hP : Piece P)
    (h : (P : Set (Sym2 W)) ⊆ (G.map f).edgeSet) :
    ∃ H : G.Subgraph, IsCycleOrEdge H.coe ∧ f.sym2Map '' H.edgeSet = (P : Set (Sym2 W)) := by
  rcases hP with ⟨x, y, _, rfl⟩ | ⟨l, hn, hl, rfl⟩
  · have hxy := (G.map f).mem_edgeSet.mp (h (Finset.mem_singleton_self s(x, y)))
    obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj f G _ _).mp hxy
    refine ⟨G.subgraphOfAdj hab, Or.inr ?_, ?_⟩
    · rw [card_piece, edgeSet_subgraphOfAdj, Set.ncard_singleton]
    · simp
  · obtain ⟨x, p, hp, he⟩ := cycle_walk hn hl h
    obtain ⟨a, _, _, rfl, _⟩ := (map_adj f G _ _).mp (Walk.adj_snd hp.not_nil)
    obtain ⟨b, q, hb, hq⟩ := lift_walk f p a rfl
    obtain rfl := f.injective hb
    let φ := (SimpleGraph.Embedding.map f G).toHom
    have hm : q.map φ = p := Walk.ext_support ((Walk.support_map φ q).trans hq)
    have hqcyc : (q.map φ).IsCycle := hm ▸ hp
    refine ⟨q.toSubgraph, walk_cycle_piece hqcyc.of_map, ?_⟩
    rw [Walk.edgeSet_toSubgraph]
    change Sym2.map φ '' q.edgeSet = _
    exact (Walk.edgeSet_map φ q).symm.trans ((congrArg Walk.edgeSet hm).trans he)

open scoped Classical in
private lemma labeled_edges (f : V ↪ W) :
    (G.edgeFinset.map f.sym2Map : Set (Sym2 W)) = (G.map f).edgeSet := by
  rw [Finset.coe_map, coe_edgeFinset, edgeSet_map]

open scoped Classical in
private lemma labeled_on (f : V ↪ W) : On (G.edgeFinset.map f.sym2Map) (Finset.univ.map f) := by
  intro x y he
  have he' : s(x, y) ∈ (G.map f).edgeSet := labeled_edges f ▸ he
  obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj f G _ _).mp ((G.map f).mem_edgeSet.mp he')
  exact ⟨Finset.mem_map_of_mem f (Finset.mem_univ _), Finset.mem_map_of_mem f (Finset.mem_univ _),
    f.injective.ne hab.ne⟩

open scoped Classical in
/-- Realization respects disjointness and covers all original edges, with no
increase in the number of pieces. -/
private lemma decomp_graph [DecidableEq W] (f : V ↪ W) {k : ℕ}
    (hd : Decomp (G.edgeFinset.map f.sym2Map) k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨D, hgood, hdis, hunion, hcard⟩ := hd
  have hreal (P : D) : ∃ H : G.Subgraph, IsCycleOrEdge H.coe ∧
      f.sym2Map '' H.edgeSet = (P.val : Set (Sym2 W)) := by
    apply realize f (hgood _ P.prop)
    rw [← labeled_edges, ← hunion]
    exact Finset.subset_biUnion_of_mem id P.prop
  choose H good edges using hreal
  have hmem (P : D) (e : Sym2 V) : e ∈ (H P).edgeSet ↔ f.sym2Map e ∈ P.val := by
    change _ ↔ f.sym2Map e ∈ (P.val : Set (Sym2 W))
    rw [← edges, f.sym2Map.injective.mem_set_image]
  refine ⟨Finset.univ.image H, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans ?_⟩
  · intro S hS
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hS
    exact good P
  · apply Set.pairwiseDisjoint_iff.mpr
    intro S hS T hT ⟨e, he, he'⟩
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hT
    apply congrArg H (Subtype.ext ?_)
    exact Finset.pairwiseDisjoint_iff.mp hdis P.prop Q.prop
      ⟨f.sym2Map e, Finset.mem_inter.mpr ⟨(hmem P e).mp he, (hmem Q e).mp he'⟩⟩
  · ext e
    constructor
    · intro he
      obtain ⟨S, _, he⟩ := Set.mem_iUnion₂.mp he
      exact S.edgeSet_subset he
    · intro he
      have hlabel : f.sym2Map e ∈ D.biUnion id := by
        rw [hunion]
        exact Finset.mem_map_of_mem _ (mem_edgeFinset.mpr he)
      obtain ⟨P, hP, heP⟩ := Finset.mem_biUnion.mp hlabel
      let Q : D := ⟨P, hP⟩
      exact Set.mem_iUnion₂.mpr ⟨H Q, Finset.mem_image_of_mem _ (Finset.mem_univ Q),
        (hmem Q e).mpr heP⟩
  · simpa using hcard

end Bridge

open scoped Classical in
/-- A uniform linear price for partitions on natural labels gives the exact
asymptotic bound on subgraph decompositions, in any vertex universe. -/
theorem target_of_complete (h : CompleteBound) : Target.{u} := by
  obtain ⟨C, hC⟩ := h
  refine ⟨fun n ↦ C * (n : ℝ), Asymptotics.isBigO_const_mul_self C _ _, ?_⟩
  intro V _ _ G
  let f : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  obtain ⟨k, hk, hcost⟩ := hC _ _ (Bridge.labeled_on (G := G) f)
  obtain ⟨D, good, dec, count⟩ := Bridge.decomp_graph (G := G) f hk
  refine ⟨D, good, dec, (Nat.cast_le.mpr count).trans ?_⟩
  simpa only [Finset.card_map, Finset.card_univ] using hcost

end EG
