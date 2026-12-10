import Submission.GraphCost
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition

/-!
# From edge-multiset certificates to subgraphs

Decode each cyclic word through the vertex embedding and close it up to a walk in the
original graph. The nodup multiset sum in a certificate then gives both coverage and
pairwise edge disjointness. No inverse on unused Nat labels (and no inhabited vertex
type) is required.
-/

namespace EG184
open SimpleGraph

namespace CostBridge
variable {V : Type*}

/-- The cyclic edge word before choosing Nat labels. -/
private def cyclic (l : List V) : List (Sym2 V) := l.zipWith (s(·, ·)) (l.rotate 1)

private theorem cyclic_map (f : V → ℕ) (l : List V) :
    cycleEdges (l.map f) = (cyclic l).map (Sym2.map f) := by
  rw [cycleEdges, ← List.map_rotate, List.zipWith_map, cyclic, List.map_zipWith]
  rfl

private theorem on_cyclic {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    ∃ e ∈ cycleEdges l, x ∈ e := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have h : i < (cycleEdges l).length := by simpa [cycleEdges] using hi
  refine ⟨_, List.getElem_mem h, ?_⟩
  simp only [cycleEdges, List.getElem_zipWith]
  exact Sym2.mem_mk_left ..

private theorem lift_list {f : V → ℕ} (l : List ℕ) (h : ∀ x ∈ l, x ∈ Set.range f) :
    ∃ w : List V, w.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨a, rfl⟩ := h x (by simp)
    obtain ⟨w, rfl⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨a :: w, rfl⟩

private theorem closed_zip (v : V) (l : List V) :
    ((v :: l) ++ [v]).zipWith (s(·, ·)) (((v :: l) ++ [v]).tail) = cyclic (v :: l) := by
  simpa [cyclic] using List.zipWith_append (f := (s(·, ·))) (l₁ := v :: l) (l₁' := [v])
    (l₂ := l ++ [v]) (l₂' := []) (by simp)

/-- Realize a simple cyclic word all of whose edges are present in a graph. -/
private theorem walk_of_cyclic (G : SimpleGraph V) (l : List V) (hn : l.Nodup)
    (hl : 3 ≤ l.length) (he : ∀ e ∈ cyclic l, e ∈ G.edgeSet) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.edges = cyclic l := by
  cases l with
  | nil => simp at hl
  | cons v l =>
    let w := (v :: l) ++ [v]
    have hz : w ≠ [] := by simp [w]
    have hc : w.IsChain G.Adj := by
      refine List.isChain_iff_getElem.mpr fun i hi => ?_
      have hj : i < (w.zipWith (s(·, ·)) w.tail).length := by simp; omega
      have hm := List.getElem_mem hj
      rw [List.getElem_zipWith, List.getElem_tail] at hm
      exact he _ (closed_zip v l ▸ hm)
    let p : G.Walk v v := (Walk.ofSupport w hz hc).copy (by simp [w]) (by simp [w])
    have hs : p.support = w := (Walk.support_copy _ _ _).trans (Walk.support_ofSupport hz hc)
    have hlen : 3 ≤ p.length := by
      have h := p.length_support
      rw [hs] at h
      simp [w] at h
      simp at hl
      omega
    refine ⟨v, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen⟩, ?_⟩
    · rw [Walk.isPath_def, p.support_tail_of_not_nil (fun h => by have := h.length_eq_zero; omega), hs]
      simpa only [w, List.cons_append, List.tail_cons, List.concat_eq_append] using
        (List.nodup_concat l v).mpr (List.nodup_cons.mp hn)
    · rw [Walk.edges_eq_zipWith_support, hs]
      exact closed_zip v l

open scoped Classical in
private abbrev Good [Fintype V] {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

open scoped Classical in
private theorem good_cycle [Fintype V] {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) : Good p.toSubgraph := by
  refine Or.inl ⟨p.toSubgraph_connected.coe, fun x => ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp x.prop)

open scoped Classical in
private theorem good_edge [Fintype V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    Good (G.subgraphOfAdj h) := by
  let H := G.subgraphOfAdj h
  refine Or.inr ?_
  change H.coe.edgeFinset.card = 1
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard,
    ← Set.ncard_image_of_injective _ (Sym2.map.injective (Subtype.val_injective (p := (· ∈ H.verts)))),
    H.image_coe_edgeSet_coe, edgeSet_subgraphOfAdj]
  simp

variable [Fintype V] (G : SimpleGraph V) (f : V ↪ ℕ)

open scoped Classical in
private theorem realize {E : Multiset Edge} (hp : Piece E)
    (hm : ∀ a ∈ E, a ∈ G.edgeFinset.map f.sym2Map) :
    ∃ H : G.Subgraph, Good H ∧ ∀ e, e ∈ H.edgeSet ↔ f.sym2Map e ∈ E := by
  rcases hp with ⟨e, _, rfl⟩ | ⟨l, hn, hl, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hm e (by simp))
    induction a using Sym2.ind with
    | _ u v =>
      have h : G.Adj u v := mem_edgeFinset.mp ha
      refine ⟨_, good_edge h, fun b => ?_⟩
      simp only [edgeSet_subgraphOfAdj, Set.mem_singleton_iff, Multiset.mem_singleton]
      exact f.sym2Map.injective.eq_iff.symm
  · obtain ⟨w, rfl⟩ := lift_list (f := f) l fun x hx => by
      obtain ⟨e, he, hx⟩ := on_cyclic hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hm e he)
      obtain ⟨v, _, rfl⟩ := Sym2.mem_map.mp hx
      exact ⟨v, rfl⟩
    have he (e) (h : e ∈ cyclic w) : e ∈ G.edgeSet := by
      apply mem_edgeFinset.mp <| (Finset.mem_map' f.sym2Map).mp <| hm (f.sym2Map e) ?_
      rw [cyclic_map]; exact List.mem_map_of_mem h
    obtain ⟨v, p, hp, hed⟩ := walk_of_cyclic G w (hn.of_map f) (by simpa using hl) he
    refine ⟨_, good_cycle hp, fun e => ?_⟩
    rw [p.mem_edges_toSubgraph, hed, cyclic_map, Multiset.mem_coe]
    exact (List.mem_map_of_injective f.sym2Map.injective).symm

open scoped Classical in
/-- Use the sum invariant also for partial lists, for which the union need not be
all of `G.edgeSet`. This avoids placing any disjointness condition on *vertices*. -/
private theorem assemble (L : List (Multiset Edge)) (hp : ∀ E ∈ L, Piece E)
    (hn : L.sum.Nodup) (hm : ∀ a ∈ L.sum, a ∈ G.edgeFinset.map f.sym2Map) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Good H) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
      (∀ e, (∃ H ∈ D, e ∈ H.edgeSet) ↔ f.sym2Map e ∈ L.sum) ∧ D.card ≤ L.length := by
  induction L with
  | nil => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | cons E L ih =>
    rw [List.sum_cons] at hn hm ⊢
    obtain ⟨_, hL, hd⟩ := Multiset.nodup_add.mp hn
    obtain ⟨H, goodH, edgesH⟩ := realize G f (hp E (by simp))
      (fun a ha => hm a (Multiset.mem_add.mpr (Or.inl ha)))
    obtain ⟨D, goodD, disjD, unionD, cardD⟩ := ih (fun A hA => hp A (by simp [hA])) hL
      (fun a ha => hm a (Multiset.mem_add.mpr (Or.inr ha)))
    refine ⟨insert H D, ?_, ?_, ?_, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ cardD)⟩
    · intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hK
      · exact goodH
      · exact goodD _ hK
    · rw [Finset.coe_insert]
      refine disjD.insert fun K hK _ => Set.disjoint_left.mpr fun {e} heH heK => ?_
      exact Multiset.disjoint_left.mp hd ((edgesH e).mp heH) ((unionD e).mp ⟨K, hK, heK⟩)
    · intro e
      simp only [Finset.exists_mem_insert, Multiset.mem_add, unionD, edgesH]

end CostBridge

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- A certificate for the edge finset encoded by *any* injective Nat labelling
exports to actual subgraphs on the original vertex type, with the same bound. -/
theorem decomposition_of_cost (G : SimpleGraph V) (f : V ↪ ℕ) {k : ℕ}
    (hc : Cost (G.edgeFinset.map f.sym2Map).val k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      G.IsDecomposition D ∧ D.card ≤ k := by
  obtain ⟨L, hp, hsum, hlen⟩ := hc
  obtain ⟨D, hD, hdis, hcov, hcard⟩ := CostBridge.assemble G f L hp
    (hsum ▸ (G.edgeFinset.map f.sym2Map).nodup) (fun a h => by rwa [hsum] at h)
  refine ⟨D, hD, ⟨hdis, ?_⟩, hcard.trans hlen⟩
  ext e
  simpa only [Set.mem_iUnion, exists_prop, hsum, Finset.mem_val, Finset.mem_map', mem_edgeFinset] using hcov e

open scoped Classical in
/-- The labelled edges of a finite simple graph are valid on its labelled vertices. -/
theorem valid_encoded_edges (G : SimpleGraph V) (f : V ↪ ℕ) :
    Valid (Finset.univ.map f) (G.edgeFinset.map f.sym2Map) := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
  refine ⟨(Sym2.isDiag_map f.injective).not.mpr (G.not_isDiag_of_mem_edgeFinset ha), ?_⟩
  intro x hx
  obtain ⟨v, _, rfl⟩ := Sym2.mem_map.mp hx
  exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩

open scoped Classical in
/-- Apply a uniform Nat-finset bound to arbitrary finite graphs, including those
on an empty vertex type. -/
theorem decomposition_of_uniform_cost {C : ℕ}
    (hC : ∀ (S : Finset ℕ) (F : Finset Edge), Valid S F → Cost F.val (C * S.card))
    (G : SimpleGraph V) : ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      G.IsDecomposition D ∧ D.card ≤ C * Fintype.card V := by
  let f : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  let S := Finset.univ.map f
  let F := G.edgeFinset.map f.sym2Map
  have hv : Valid S F := valid_encoded_edges G f
  exact decomposition_of_cost G f (k := C * Fintype.card V) (by simpa [F, S] using hC S F hv)

/-- The spec tests an abstract graph on its own vertex type. Keep exactly that
placement of the classical instances so the positive theorem can be applied directly. -/
abbrev SpecCycleOrEdge {U : Type*} [Fintype U] (J : SimpleGraph U) : Prop :=
  open scoped Classical in
  (J.Connected ∧ J.IsRegularOfDegree 2) ∨ J.edgeFinset.card = 1

open Filter in
open scoped Classical in
/-- Positive asymptotic formulation, without importing the problem declaration. -/
theorem positive_of_uniform_cost {C : ℕ}
    (hC : ∀ (S : Finset ℕ) (F : Finset Edge), Valid S F → Cost F.val (C * S.card)) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ => (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph,
          (∀ H ∈ D, SpecCycleOrEdge H.coe) ∧
          G.IsDecomposition D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  refine ⟨fun n => (C : ℝ) * (n : ℝ), (Asymptotics.isBigO_refl _ _).const_mul_left _, ?_⟩
  intro V _ _ G
  obtain ⟨D, good, hd, hk⟩ := decomposition_of_uniform_cost hC G
  refine ⟨D, ?_, hd, ?_⟩
  · intro H hH
    rcases good H hH with ⟨hc, hr⟩ | he
    · refine Or.inl ⟨hc, fun v => ?_⟩
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hr v
    · refine Or.inr ?_
      simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using he
  · change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ)
    exact_mod_cast hk

end EG184
