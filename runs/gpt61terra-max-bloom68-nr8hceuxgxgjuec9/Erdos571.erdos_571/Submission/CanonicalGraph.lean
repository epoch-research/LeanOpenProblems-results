import Submission.Greedy
import Submission.CanonicalArithmetic

/-!
# A path with individually labelled rooted leaves

The core is `Fin a`.  Its last vertex has a special rooted leaf, and each
`j : Fin k` is a further rooted leaf attached at the chosen core vertex `p j`.
The individual edge labels are made into unordered edges of a simple graph;
we prove that no two labels describe the same edge.
-/

open Finset
open scoped Classical

namespace E571CanonicalGraph

abbrev Root (k : ℕ) := Fin k ⊕ Unit
abbrev Vertex (a k : ℕ) := Fin a ⊕ Root k
abbrev EdgeLabel (a k : ℕ) := Fin a ⊕ Fin k

/-- For every core vertex except the last, this is the edge to the next core
vertex.  For the last, it is its edge to the special rooted leaf. -/
noncomputable def baseEdge {a k : ℕ} (i : Fin a) : Sym2 (Vertex a k) :=
  if h : i.val + 1 < a then
    s(Sum.inl i, Sum.inl (⟨i.val + 1, h⟩ : Fin a))
  else
    s(Sum.inl i, Sum.inr (Sum.inr ()))

/-- Extra rooted leaf `j` has its own distinct vertex and edge. -/
noncomputable def leafEdge {a k : ℕ} (p : Fin k → Fin a) (j : Fin k) : Sym2 (Vertex a k) :=
  s(Sum.inl (p j), Sum.inr (Sum.inl j))

noncomputable def edgeOf {a k : ℕ} (p : Fin k → Fin a) : EdgeLabel a k → Sym2 (Vertex a k)
  | .inl i => baseEdge i
  | .inr j => leafEdge p j

/-- The unordered edge set is exactly the range of the explicit edge labels. -/
noncomputable def graph {a k : ℕ} (p : Fin k → Fin a) : SimpleGraph (Vertex a k) :=
  SimpleGraph.fromEdgeSet (Set.range (edgeOf p))

lemma baseEdge_injective {a k : ℕ} : Function.Injective (baseEdge (a := a) (k := k)) := by
  intro i j hij
  unfold baseEdge at hij
  split_ifs at hij with hi hj
  · have h : (i = j ∧ (⟨i.val + 1, hi⟩ : Fin a) = ⟨j.val + 1, hj⟩) ∨
        (i = ⟨j.val + 1, hj⟩ ∧ (⟨i.val + 1, hi⟩ : Fin a) = j) := by
      simpa only [Sym2.eq_iff, Sum.inl.injEq] using hij
    rcases h with h | h
    · exact h.1
    · have h₁ := congrArg Fin.val h.1
      have h₂ := congrArg Fin.val h.2
      change i.val = j.val + 1 at h₁
      change i.val + 1 = j.val at h₂
      omega
  · simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inl_ne_inr,
      and_false, false_and, or_self] at hij
  · simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr_ne_inl,
      and_false, or_self] at hij
  · simpa only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, and_self, and_true,
      Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, false_and, or_false] using hij

lemma leafEdge_injective {a k : ℕ} (p : Fin k → Fin a) : Function.Injective (leafEdge p) := by
  intro i j h
  have h' : p i = p j ∧ i = j := by
    simpa only [leafEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, false_and, or_false] using h
  exact h'.2

lemma baseEdge_ne_leafEdge {a k : ℕ} (p : Fin k → Fin a) (i : Fin a) (j : Fin k) :
    baseEdge i ≠ leafEdge p j := by
  intro h
  unfold baseEdge leafEdge at h
  split_ifs at h <;> simp at h

lemma edgeOf_injective {a k : ℕ} (p : Fin k → Fin a) : Function.Injective (edgeOf p) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (baseEdge_injective h)
    | inr j => exact False.elim (baseEdge_ne_leafEdge p i j h)
  | inr i =>
    cases y with
    | inl j => exact False.elim (baseEdge_ne_leafEdge p j i h.symm)
    | inr j => exact congrArg Sum.inr (leafEdge_injective p h)

lemma baseEdge_not_diag {a k : ℕ} (i : Fin a) :
    baseEdge (k := k) i ∉ Sym2.diagSet := by
  simp only [Sym2.diagSet, Set.mem_ofPred_eq]
  unfold baseEdge
  split_ifs with h
  · rw [Sym2.mk_isDiag_iff]
    simp only [Sum.inl.injEq]
    intro heq
    have hv := congrArg Fin.val heq
    simp only at hv
    omega
  · simp

lemma leafEdge_not_diag {a k : ℕ} (p : Fin k → Fin a) (j : Fin k) :
    leafEdge p j ∉ Sym2.diagSet := by
  simp [leafEdge, Sym2.diagSet]

lemma edgeOf_not_diag {a k : ℕ} (p : Fin k → Fin a) (e : EdgeLabel a k) :
    edgeOf p e ∉ Sym2.diagSet := by
  cases e with
  | inl i => exact baseEdge_not_diag i
  | inr j => exact leafEdge_not_diag p j

lemma edgeOf_mem {a k : ℕ} (p : Fin k → Fin a) (e : EdgeLabel a k) :
    edgeOf p e ∈ (graph p).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset, graph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨e, rfl⟩, edgeOf_not_diag p e⟩

lemma edgeFinset_eq {a k : ℕ} (p : Fin k → Fin a) :
    (graph p).edgeFinset = (univ : Finset (EdgeLabel a k)).image (edgeOf p) := by
  apply Finset.ext
  intro e
  rw [SimpleGraph.mem_edgeFinset]
  change e ∈ (SimpleGraph.fromEdgeSet (Set.range (edgeOf p))).edgeSet ↔ _
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Set.mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, rfl⟩, _⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, rfl⟩, edgeOf_not_diag p i⟩

/-- The path-with-leaves graph has exactly `a+k` edges. -/
theorem edge_count {a k : ℕ} (p : Fin k → Fin a) : (graph p).edgeFinset.card = a + k := by
  rw [edgeFinset_eq, Finset.card_image_of_injective _ (edgeOf_injective p)]
  simp [EdgeLabel, Fintype.card_sum]

/-- Actual nonroot and root sets, which partition the graph vertex type. -/
noncomputable def coreSet {a k : ℕ} (S : Finset (Fin a)) : Finset (Vertex a k) :=
  S.image Sum.inl

noncomputable def nonroots (a k : ℕ) : Finset (Vertex a k) := coreSet univ

noncomputable def roots (a k : ℕ) : Finset (Vertex a k) :=
  (univ : Finset (Root k)).image Sum.inr

lemma coreSet_card {a k : ℕ} (S : Finset (Fin a)) : (coreSet (k := k) S).card = S.card := by
  rw [coreSet, Finset.card_image_of_injective _ Sum.inl_injective]

@[simp] lemma nonroots_card (a k : ℕ) : (nonroots a k).card = a := by
  simp [nonroots, coreSet_card]

@[simp] lemma roots_card (a k : ℕ) : (roots a k).card = k + 1 := by
  simp [roots, Finset.card_image_of_injective _ Sum.inr_injective, Root, Fintype.card_sum]

@[simp] lemma vertex_count (a k : ℕ) : Fintype.card (Vertex a k) = a + k + 1 := by
  simp [Vertex, Root, Fintype.card_sum, Nat.add_assoc]

/-- The first endpoint of a base edge is always its labelled core vertex. -/
lemma core_mem_baseEdge {a k : ℕ} (i : Fin a) :
    (Sum.inl i : Vertex a k) ∈ baseEdge i := by
  unfold baseEdge
  split_ifs <;> simp

lemma adjacent_next {a k : ℕ} (p : Fin k → Fin a) (i : Fin a) (h : i.val + 1 < a) :
    (graph p).Adj (Sum.inl i) (Sum.inl (⟨i.val + 1, h⟩ : Fin a)) := by
  apply (graph p).mem_edgeSet.mp
  have he := SimpleGraph.mem_edgeFinset.mp (edgeOf_mem p (.inl i))
  simpa [edgeOf, baseEdge, h] using he

lemma adjacent_leaf {a k : ℕ} (p : Fin k → Fin a) (j : Fin k) :
    (graph p).Adj (Sum.inl (p j)) (Sum.inr (Sum.inl j)) := by
  apply (graph p).mem_edgeSet.mp
  simpa [edgeOf, leafEdge] using SimpleGraph.mem_edgeFinset.mp (edgeOf_mem p (.inr j))

/-- The last core vertex. -/
def last {a : ℕ} (ha : 0 < a) : Fin a := ⟨a-1, by omega⟩

lemma adjacent_last_root {a k : ℕ} (ha : 0 < a) (p : Fin k → Fin a) :
    (graph p).Adj (Sum.inl (last ha)) (Sum.inr (Sum.inr ())) := by
  apply (graph p).mem_edgeSet.mp
  have he := SimpleGraph.mem_edgeFinset.mp (edgeOf_mem p (.inl (last ha)))
  have hn : ¬ (last ha).val + 1 < a := by simp [last]; omega
  simpa [edgeOf, baseEdge, hn] using he

/-- Inclusion of the core path as a graph homomorphism. -/
noncomputable def coreHom {a k : ℕ} (p : Fin k → Fin a) :
    SimpleGraph.pathGraph a →g graph p where
  toFun := Sum.inl
  map_rel' := by
    intro i j hij
    rcases SimpleGraph.pathGraph_adj.mp hij with h | h
    · have hi : i.val + 1 < a := by rw [h]; exact j.isLt
      have he : (⟨i.val + 1, hi⟩ : Fin a) = j := Fin.ext h
      simpa [he] using adjacent_next p i hi
    · have hj : j.val + 1 < a := by rw [h]; exact i.isLt
      have he : (⟨j.val + 1, hj⟩ : Fin a) = i := Fin.ext h
      simpa [he] using (adjacent_next p j hj).symm

/-- The induced graph on core vertices is exactly the standard path graph. -/
theorem core_adj_iff {a k : ℕ} (p : Fin k → Fin a) (u v : Fin a) :
    (graph p).Adj (Sum.inl u) (Sum.inl v) ↔ (SimpleGraph.pathGraph a).Adj u v := by
  constructor
  · intro hadj
    change (SimpleGraph.fromEdgeSet (Set.range (edgeOf p))).Adj (Sum.inl u) (Sum.inl v) at hadj
    obtain ⟨⟨e, he⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hadj
    cases e with
    | inl i =>
      by_cases hi : i.val + 1 < a
      · have hh : (i = u ∧ (⟨i.val + 1, hi⟩ : Fin a) = v) ∨
            (i = v ∧ (⟨i.val + 1, hi⟩ : Fin a) = u) := by
          simpa [edgeOf, baseEdge, hi, Sym2.eq_iff] using he
        rw [SimpleGraph.pathGraph_adj]
        rcases hh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · left
          have h₁' := congrArg Fin.val h₁
          have h₂' := congrArg Fin.val h₂
          change i.val + 1 = v.val at h₂'
          omega
        · right
          have h₁' := congrArg Fin.val h₁
          have h₂' := congrArg Fin.val h₂
          change i.val + 1 = u.val at h₂'
          omega
      · simp [edgeOf, baseEdge, hi] at he
    | inr j => simp [edgeOf, leafEdge] at he
  · intro hadj
    exact (coreHom p).map_adj hadj

/-- The unique core neighbor of a root. -/
def rootParent {a k : ℕ} (ha : 0 < a) (p : Fin k → Fin a) : Root k → Fin a
  | .inl j => p j
  | .inr _ => last ha

def nearestCore {a k : ℕ} (ha : 0 < a) (p : Fin k → Fin a) : Vertex a k → Fin a
  | .inl i => i
  | .inr r => rootParent ha p r

lemma reachable_nearest {a k : ℕ} (ha : 0 < a) (p : Fin k → Fin a) (v : Vertex a k) :
    (graph p).Reachable v (Sum.inl (nearestCore ha p v)) := by
  cases v with
  | inl i => exact SimpleGraph.Reachable.rfl
  | inr r =>
    cases r with
    | inl j => exact (adjacent_leaf p j).symm.reachable
    | inr u =>
      cases u
      exact (adjacent_last_root ha p).symm.reachable

/-- The whole finite graph is connected: every leaf reaches the core, whose
induced path is connected. -/
theorem connected {a k : ℕ} (ha : 0 < a) (p : Fin k → Fin a) : (graph p).Connected := by
  refine ⟨?_⟩
  intro x y
  have hcore := (SimpleGraph.pathGraph_preconnected a) (nearestCore ha p x) (nearestCore ha p y)
  exact (reachable_nearest ha p x).trans
    ((hcore.map (coreHom p)).trans (reachable_nearest ha p y).symm)

/-- The explicit graph really is a tree, not merely an edge-count model. -/
theorem isTree {a k : ℕ} (ha : 0 < a) (p : Fin k → Fin a) : (graph p).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected ha p, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, edge_count p,
    Nat.card_eq_fintype_card, vertex_count]

/-- No graph edge joins two roots. -/
theorem roots_independent {a k : ℕ} (p : Fin k → Fin a) :
    (graph p).IsIndepSet (roots a k : Set (Vertex a k)) := by
  intro x hx y hy hxy hadj
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  change (SimpleGraph.fromEdgeSet (Set.range (edgeOf p))).Adj (Sum.inr r) (Sum.inr s) at hadj
  obtain ⟨⟨e, he⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hadj
  cases e with
  | inl i =>
    by_cases hi : i.val + 1 < a <;> simp [edgeOf, baseEdge, hi] at he
  | inr j => simp [edgeOf, leafEdge] at he

/-- Each root is adjacent to exactly the core vertex specified by the
construction, so all roots are genuinely leaves. -/
theorem root_adj_iff {a k : ℕ} (ha : 0 < a) (p : Fin k → Fin a)
    (r : Root k) (v : Vertex a k) :
    (graph p).Adj (Sum.inr r) v ↔ v = Sum.inl (rootParent ha p r) := by
  constructor
  · intro hadj
    change (SimpleGraph.fromEdgeSet (Set.range (edgeOf p))).Adj (Sum.inr r) v at hadj
    obtain ⟨⟨e, he⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hadj
    cases e with
    | inl i =>
      by_cases hi : i.val + 1 < a
      · simp [edgeOf, baseEdge, hi] at he
      · have hh : (Sum.inl i : Vertex a k) = v ∧ (Sum.inr () : Root k) = r := by
          simpa [edgeOf, baseEdge, hi, Sym2.eq_iff] using he
        have hlast : i = last ha := by
          apply Fin.ext
          simp only [last]
          have := i.isLt
          omega
        rw [← hh.1, ← hh.2, rootParent, hlast]
    | inr j =>
      have hh : (Sum.inl (p j) : Vertex a k) = v ∧ (Sum.inl j : Root k) = r := by
        simpa [edgeOf, leafEdge, Sym2.eq_iff] using he
      rw [← hh.1, ← hh.2, rootParent]
  · intro hv
    rw [hv]
    cases r with
    | inl j => exact (adjacent_leaf p j).symm
    | inr u =>
      cases u
      exact (adjacent_last_root ha p).symm

theorem root_degree_one {a k : ℕ} (ha : 0 < a) (p : Fin k → Fin a) (r : Root k) :
    (graph p).degree (Sum.inr r) = 1 := by
  have h : (graph p).neighborFinset (Sum.inr r) = {Sum.inl (rootParent ha p r)} := by
    ext v
    simp [SimpleGraph.mem_neighborFinset, root_adj_iff ha p]
  simp [SimpleGraph.degree, h]

/-- The displayed root and nonroot sets really partition all vertices. -/
theorem roots_compl_nonroots (a k : ℕ) : (roots a k)ᶜ = nonroots a k := by
  apply Finset.ext
  intro v
  cases v with
  | inl i => simp [roots, nonroots, coreSet]
  | inr r => simp [roots, nonroots, coreSet]

/-- The predecessor core vertex (used only when the index is positive). -/
def previous {a : ℕ} (i : Fin a) : Fin a := ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Initial vertices of selected runs except the run starting at zero. -/
noncomputable def starts {a : ℕ} (S : Finset (Fin a)) : Finset (Fin a) :=
  univ.filter fun i => i ∈ S ∧ 0 < i.val ∧ previous i ∉ S

/-- Distinct marked leaves whose core neighbor belongs to `S`. -/
noncomputable def markedHits {a k : ℕ} (p : Fin k → Fin a) (S : Finset (Fin a)) : Finset (Fin k) :=
  univ.filter fun j => p j ∈ S

lemma previous_succ {a : ℕ} (i : Fin a) (hi : 0 < i.val) :
    (previous i).val + 1 = i.val := by
  simp only [previous]
  omega

lemma starts_previous_injOn {a : ℕ} (S : Finset (Fin a)) :
    Set.InjOn previous (starts S : Set (Fin a)) := by
  intro i hi j hj hij
  have hi' : 0 < i.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.2.1
  have hj' : 0 < j.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.2.1
  have hv := congrArg Fin.val hij
  have hpi := previous_succ i hi'
  have hpj := previous_succ j hj'
  apply Fin.ext
  omega

lemma starts_previous_disjoint {a : ℕ} (S : Finset (Fin a)) :
    Disjoint S ((starts S).image previous) := by
  apply Finset.disjoint_left.mpr
  intro i hi himage
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp himage
  have hn : previous j ∉ S := (Finset.mem_filter.mp hj).2.2.2
  exact hn (he ▸ hi)

lemma start_mem_previous_edge {a k : ℕ} (i : Fin a) (hi : 0 < i.val) :
    (Sum.inl i : Vertex a k) ∈ baseEdge (previous i) := by
  have hp := previous_succ i hi
  have hn : (previous i).val + 1 < a := by rw [hp]; exact i.isLt
  have he : (⟨(previous i).val + 1, hn⟩ : Fin a) = i := Fin.ext hp
  simp [baseEdge, hn, he]

/-- Labels of three pairwise distinct kinds of incident edge: one base edge
per selected core vertex; the incoming edge at each later run start; and the
marked rooted edges. -/
noncomputable def candidateIndices {a k : ℕ} (p : Fin k → Fin a) (S : Finset (Fin a)) :
    Finset (EdgeLabel a k) :=
  (S ∪ (starts S).image previous).disjSum (markedHits p S)

lemma candidateIndices_card {a k : ℕ} (p : Fin k → Fin a) (S : Finset (Fin a)) :
    (candidateIndices p S).card = S.card + (starts S).card + (markedHits p S).card := by
  rw [candidateIndices, Finset.card_disjSum,
    Finset.card_union_of_disjoint (starts_previous_disjoint S),
    Finset.card_image_iff.mpr (starts_previous_injOn S)]

/-- All selected base edges, incoming run-boundary edges and hit leaf edges
are actual, distinct edges meeting `coreSet S`. -/
theorem candidates_are_incident {a k : ℕ} (p : Fin k → Fin a) (S : Finset (Fin a)) :
    (candidateIndices p S).image (edgeOf p) ⊆
      E571Greedy.incidentEdges (graph p) (coreSet (k := k) S) := by
  intro e he
  obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp he
  apply (E571Greedy.mem_incidentEdges_iff _ _ _).mpr
  refine ⟨edgeOf_mem p idx, ?_⟩
  cases idx with
  | inl i =>
    have hb : i ∈ S ∪ (starts S).image previous := by
      exact Finset.inl_mem_disjSum.mp hidx
    rcases Finset.mem_union.mp hb with hi | hi
    · refine ⟨Sum.inl i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
      exact core_mem_baseEdge i
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have hjs : j ∈ S := (Finset.mem_filter.mp hj).2.1
      have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2.2.1
      refine ⟨Sum.inl j, Finset.mem_image.mpr ⟨j, hjs, rfl⟩, ?_⟩
      exact start_mem_previous_edge j hjpos
  | inr j =>
    have hj : j ∈ markedHits p S := Finset.inr_mem_disjSum.mp hidx
    have hpj : p j ∈ S := (Finset.mem_filter.mp hj).2
    refine ⟨Sum.inl (p j), Finset.mem_image.mpr ⟨p j, hpj, rfl⟩, ?_⟩
    simp [edgeOf, leafEdge]

/-- Lower bound in terms of three genuinely distinct classes of graph edges. -/
theorem incident_lower_bound {a k : ℕ} (p : Fin k → Fin a) (S : Finset (Fin a)) :
    S.card + (starts S).card + (markedHits p S).card ≤
      (E571Greedy.incidentEdges (graph p) (coreSet (k := k) S)).card := by
  calc
    _ = (candidateIndices p S).card := (candidateIndices_card p S).symm
    _ = ((candidateIndices p S).image (edgeOf p)).card :=
      (Finset.card_image_of_injective _ (edgeOf_injective p)).symm
    _ ≤ _ := Finset.card_le_card (candidates_are_incident p S)

/-- All edges meet the nonroot set: hence `e(U)` is the total number of
edges, as required by the rooted-tree density definition. -/
theorem all_edges_meet_nonroots {a k : ℕ} (p : Fin k → Fin a) :
    E571Greedy.incidentEdges (graph p) (nonroots a k) = (graph p).edgeFinset := by
  apply Finset.Subset.antisymm
  · intro e he
    exact ((E571Greedy.mem_incidentEdges_iff _ _ _).mp he).1
  · intro e he
    rw [edgeFinset_eq] at he
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp he
    apply (E571Greedy.mem_incidentEdges_iff _ _ _).mpr
    refine ⟨edgeOf_mem p idx, ?_⟩
    cases idx with
    | inl i =>
      refine ⟨Sum.inl i, ?_, core_mem_baseEdge i⟩
      simp [nonroots, coreSet]
    | inr j =>
      refine ⟨Sum.inl (p j), ?_, ?_⟩
      · simp [nonroots, coreSet]
      · simp [edgeOf, leafEdge]

/-- The number of roots adjacent to a core vertex is the number of marked
leaves there, plus one exactly at the terminal core vertex. -/
theorem root_neighbors_count {a k : ℕ} (ha : 0 < a) (p : Fin k → Fin a) (i : Fin a) :
    ((roots a k).filter (fun r => (graph p).Adj r (Sum.inl i))).card =
      (markedHits p {i}).card + (if i = last ha then 1 else 0) := by
  rw [roots, Finset.filter_image, Finset.card_image_of_injective _ Sum.inr_injective]
  have hsets : ((univ : Finset (Root k)).filter fun r =>
        (graph p).Adj (Sum.inr r) (Sum.inl i)) =
      (markedHits p {i}).disjSum (if i = last ha then univ else ∅) := by
    apply Finset.ext
    intro r
    cases r with
    | inl j =>
      simp [markedHits, root_adj_iff ha p, rootParent, eq_comm]
    | inr u =>
      cases u
      by_cases h : i = last ha <;> simp [root_adj_iff ha p, rootParent, h]
  rw [hsets, Finset.card_disjSum]
  by_cases h : i = last ha <;> simp [h]

end E571CanonicalGraph
