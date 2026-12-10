import Submission.Base
import FormalConjecturesUtil

/-! # Transporting partitions of numerically labelled edges to finite simple graphs -/

namespace E184

open Filter SimpleGraph

/-- The two kinds of subgraphs allowed in the decomposition. -/
def IsCycleOrEdgeAux {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V ↪ ℕ)

open scoped Classical in
/-- Edges of a finite graph, written using an injective labelling of its vertices. -/
noncomputable def labelledEdges : Edges := G.edgeFinset.map f.sym2Map

open scoped Classical in
private theorem mem_labelledEdges (q : Sym2 V) :
    f.sym2Map q ∈ labelledEdges G f ↔ q ∈ G.edgeSet :=
  (Finset.mem_map' f.sym2Map).trans mem_edgeFinset

private theorem liftEdge {i j : ℕ} (h : s(i,j) ∈ labelledEdges G f) :
    ∃ x y : V, f x = i ∧ f y = j ∧ G.Adj x y := by
  classical
  obtain ⟨q, hq, he⟩ := Finset.mem_map.mp h
  induction q using Sym2.inductionOn with
  | _ x y =>
    have ha : G.Adj x y := (G.mem_edgeSet).mp (mem_edgeFinset.mp hq)
    change s(f x, f y) = s(i,j) at he
    rcases Sym2.eq_iff.mp he with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact ⟨x, y, hi, hj, ha⟩
    · exact ⟨y, x, hi, hj, ha.symm⟩

/-- Lift a word with specified endpoint labels, using each consecutive encoded edge. -/
private theorem liftWord (x y : V) (t : List ℕ)
    (h : pedges ((f x :: t) ++ [f y]) ⊆ labelledEdges G f) :
    ∃ w : G.Walk x y, w.support.map f = (f x :: t) ++ [f y] := by
  induction t generalizing x with
  | nil =>
    have he : s(f x, f y) ∈ labelledEdges G f := h (by simp)
    have ha : G.Adj x y := (G.mem_edgeSet).mp ((mem_labelledEdges G f s(x,y)).mp he)
    exact ⟨ha.toWalk, rfl⟩
  | cons a t ih =>
    obtain ⟨u, v, hu, hv, ha⟩ := liftEdge G f (i := f x) (j := a) (h (by simp))
    obtain rfl := f.injective hu
    subst a
    obtain ⟨w, hw⟩ := ih v (fun q hq ↦ h (by
      simp only [List.cons_append, pedges_cons_cons, Finset.mem_insert]
      exact Or.inr hq))
    exact ⟨.cons ha w, by simp [hw]⟩

omit [Fintype V] in
private theorem encoded_walk_edges {x y : V} (w : G.Walk x y) :
    w.edges.map f.sym2Map = wordEdges (w.support.map f) := by
  induction w with
  | nil => rfl
  | cons h p ih => cases p <;> simp_all

open scoped Classical in
private theorem cycleWalk_good {x : V} {w : G.Walk x x} (hw : w.IsCycle) :
    IsCycleOrEdgeAux w.toSubgraph.coe := by
  left
  refine ⟨w.toSubgraph_connected.coe, fun v ↦ ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hw.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp v.property)

omit [Fintype V] in
open scoped Classical in
private theorem coe_edge_card (H : G.Subgraph) [Fintype H.coe.edgeSet] : H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

open scoped Classical in
private theorem realizePiece {e : Edges} (hg : Piece e) (he : e ⊆ labelledEdges G f) :
    ∃ H : G.Subgraph, IsCycleOrEdgeAux H.coe ∧
      ∀ q : Sym2 V, q ∈ H.edgeSet ↔ f.sym2Map q ∈ e := by
  rcases hg with ⟨p, hnod, hlen, rfl⟩ | ⟨a, b, _, rfl⟩
  · match p with
    | [] | [_] => simp at hlen
    | a :: b :: t =>
      obtain ⟨x, _, hx, _, _⟩ := liftEdge G f (i := a) (j := b) (he (by simp [cedges]))
      subst a
      obtain ⟨w, hw⟩ := liftWord G f x x (b :: t) he
      have hwlen : 3 ≤ w.length := by
        have hl := congrArg List.length hw
        simp only [List.length_map, Walk.length_support, List.length_append, List.length_cons,
          List.length_nil] at hl hlen
        omega
      have hc : w.IsCycle := by
        apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        refine ⟨?_, hwlen⟩
        rw [Walk.isPath_def, w.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega))]
        apply List.Nodup.of_map f
        rw [List.map_tail, hw]
        exact (List.perm_append_singleton (f x) (b :: t)).nodup_iff.mpr hnod
      refine ⟨w.toSubgraph, cycleWalk_good G hc, fun q ↦ ?_⟩
      change q ∈ w.toSubgraph.edgeSet ↔ f.sym2Map q ∈ (wordEdges (((f x :: b :: t) ++ [f x]))).toFinset
      rw [w.mem_edges_toSubgraph, List.mem_toFinset, ← hw, ← encoded_walk_edges,
        List.mem_map_of_injective f.sym2Map.injective]
  · obtain ⟨x, y, rfl, rfl, ha⟩ := liftEdge G f (i := a) (j := b) (he (by simp))
    refine ⟨G.subgraphOfAdj ha, Or.inr ?_, fun q ↦ ?_⟩
    · rw [coe_edge_card, edgeSet_subgraphOfAdj, Set.ncard_singleton]
    · rw [edgeSet_subgraphOfAdj, Set.mem_singleton_iff, Finset.mem_singleton]
      exact f.sym2Map.injective.eq_iff.symm

private theorem labelled_isGraph : IsGraph (Finset.univ.map f) (labelledEdges G f) := by
  intro i j he
  obtain ⟨x, y, rfl, rfl, ha⟩ := liftEdge G f he
  exact ⟨(Finset.mem_map' f).mpr (Finset.mem_univ x),
    (Finset.mem_map' f).mpr (Finset.mem_univ y), fun h ↦ ha.ne (f.injective h)⟩

open scoped Classical in
/-- A numerical partition for any injective labelling gives a subgraph decomposition
with the same bound on the number of parts. -/
theorem decomposition_of_labelled_parts {k : ℕ} (h : HasParts (labelledEdges G f) k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdgeAux H.coe) ∧
      IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨l, ht, hgood, hlen⟩ := h
  have rep (a : ↥l.toFinset) : ∃ H : G.Subgraph, IsCycleOrEdgeAux H.coe ∧
      ∀ q : Sym2 V, q ∈ H.edgeSet ↔ f.sym2Map q ∈ a.val := by
    have ha := List.mem_toFinset.mp a.property
    apply realizePiece G f (hgood a ha)
    intro q hq
    rw [← ht.2]
    exact mem_union_iff.mpr ⟨a, ha, hq⟩
  choose H hH hedge using rep
  let D : Finset G.Subgraph := l.toFinset.attach.image H
  have memD {K : G.Subgraph} : K ∈ D ↔ ∃ a : ↥l.toFinset, H a = K := by simp [D]
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨a, rfl⟩ := memD.mp hK
    exact hH a
  · intro K hK K' hK' hne
    obtain ⟨a, rfl⟩ := memD.mp hK
    obtain ⟨b, rfl⟩ := memD.mp hK'
    have hab : a.val ≠ b.val := fun h ↦ hne (congrArg H (Subtype.ext h))
    have hd := ht.1.set_pairwise (List.mem_toFinset.mp a.property)
      (List.mem_toFinset.mp b.property) hab
    exact Set.disjoint_left.mpr fun q hq hr ↦
      Finset.disjoint_left.mp hd ((hedge a q).mp hq) ((hedge b q).mp hr)
  · ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨K, _, hq⟩
      exact K.edgeSet_subset hq
    · intro hq
      have hr := (mem_labelledEdges G f q).mpr hq
      rw [← ht.2, mem_union_iff] at hr
      obtain ⟨b, hb, hqb⟩ := hr
      let a : ↥l.toFinset := ⟨b, List.mem_toFinset.mpr hb⟩
      exact ⟨H a, memD.mpr ⟨a, rfl⟩, (hedge a q).mpr hqb⟩
  · calc D.card ≤ l.toFinset.attach.card := Finset.card_image_le
         _ = l.toFinset.card := Finset.card_attach
         _ ≤ l.length := l.toFinset_card_le
         _ ≤ k := hlen

open scoped Classical in
/-- A uniform linear numerical bound suffices for the finite-graph statement. -/
theorem erdos_184_of_uniform_bound
    (h : ∃ C : ℕ, ∀ (v : Nodes) (e : Edges), IsGraph v e → HasParts e (C * v.card)) :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdgeAux H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨fun n ↦ (C : ℝ) * (n : ℝ), Asymptotics.isBigO_const_mul_self _ _ _, ?_⟩
  intro V _ _ G
  let f : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  obtain ⟨D, hD, hdec, hlen⟩ := decomposition_of_labelled_parts G f (hC _ _ (labelled_isGraph G f))
  refine ⟨D, hD, hdec, ?_⟩
  have hcard : D.card ≤ C * Fintype.card V := by simpa using hlen
  change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hcard

end E184
