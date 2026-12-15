/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.SublinearCycle

/-!
# Simple Path Primitives, List Conversion, Concatenation, and Cycle Closing

This module defines `SimplePath G` (a non-trivial simple path walk between distinct endpoints in a
`SimpleGraph`) together with:
1. Equivalence with duplicate-free `G.Adj`-chains `l : List V` of length `≥ 2` (`ofList`);
2. Reversal (`reverse`), monotonicity (`mono`), and injective homomorphism pushforward (`map`);
3. Concatenation (`concat`) of two internally vertex-disjoint `SimplePath`s sharing one endpoint;
4. Closing (`close_cycle`) two edge-disjoint, internally vertex-disjoint `SimplePath`s between the
   same pair of endpoints into a single simple cycle (`HasCycleEdgeDecomp (P.graph ⊔ Q.graph) 1`).
-/

open SimpleGraph

namespace Erdos184Proof

/-- A non-empty simple path in `G` between two distinct endpoints `u ≠ v`. -/
structure SimplePath {V : Type*} (G : SimpleGraph V) where
  u : V
  v : V
  ne_endpoints : u ≠ v
  walk : G.Walk u v
  isPath : walk.IsPath

namespace SimplePath

/-- Spanning subgraph on `V` consisting of the edges of `P`. -/
def graph {V : Type*} {G : SimpleGraph V} (P : SimplePath G) : SimpleGraph V :=
  P.walk.toSubgraph.spanningCoe

lemma graph_le {V : Type*} {G : SimpleGraph V} (P : SimplePath G) : P.graph ≤ G :=
  fun _ _ hab ↦ P.walk.toSubgraph.adj_sub hab

lemma length_pos {V : Type*} {G : SimpleGraph V} (P : SimplePath G) : 0 < P.walk.length := by
  rcases P with ⟨u, v, hne, w, _⟩
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => simp

lemma two_le_support_length {V : Type*} {G : SimpleGraph V} (P : SimplePath G) :
    2 ≤ P.walk.support.length := by
  rw [Walk.length_support]
  have := P.length_pos
  omega

lemma support_nodup {V : Type*} {G : SimpleGraph V} (P : SimplePath G) :
    P.walk.support.Nodup :=
  P.isPath.support_nodup

lemma u_mem_support {V : Type*} {G : SimpleGraph V} (P : SimplePath G) :
    P.u ∈ P.walk.support :=
  Walk.start_mem_support P.walk

lemma v_mem_support {V : Type*} {G : SimpleGraph V} (P : SimplePath G) :
    P.v ∈ P.walk.support :=
  Walk.end_mem_support P.walk

/-- Internal vertices of `P` are support vertices distinct from both endpoints. -/
def IsInternal {V : Type*} {G : SimpleGraph V} (P : SimplePath G) (x : V) : Prop :=
  x ∈ P.walk.support ∧ x ≠ P.u ∧ x ≠ P.v

lemma graph_adj_iff_mem_edges {V : Type*} {G : SimpleGraph V} (P : SimplePath G) (a b : V) :
    P.graph.Adj a b ↔ s(a, b) ∈ P.walk.edges := by
  simp [graph, Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges]

lemma adj_imp_mem_support {V : Type*} {G : SimpleGraph V} (P : SimplePath G) {a b : V}
    (h : P.graph.Adj a b) : a ∈ P.walk.support ∧ b ∈ P.walk.support := by
  rw [graph_adj_iff_mem_edges] at h
  exact ⟨Walk.fst_mem_support_of_mem_edges P.walk h, Walk.snd_mem_support_of_mem_edges P.walk h⟩

open scoped Classical in
lemma card_edgeFinset_graph {V : Type*} [Fintype V] {G : SimpleGraph V} (P : SimplePath G) :
    P.graph.edgeFinset.card = P.walk.length := by
  have heq : P.graph.edgeFinset = P.walk.edges.toFinset := by
    ext e
    induction e with
    | h a b =>
      simp [graph_adj_iff_mem_edges]
  rw [heq, List.toFinset_card_of_nodup P.isPath.edges_nodup, Walk.length_edges]

/-- Reverse a `SimplePath`, preserving its underlying `graph` and `support` set. -/
def reverse {V : Type*} {G : SimpleGraph V} (P : SimplePath G) : SimplePath G where
  u := P.v
  v := P.u
  ne_endpoints := P.ne_endpoints.symm
  walk := P.walk.reverse
  isPath := P.isPath.reverse

@[simp]
lemma reverse_u {V : Type*} {G : SimpleGraph V} (P : SimplePath G) : P.reverse.u = P.v := rfl

@[simp]
lemma reverse_v {V : Type*} {G : SimpleGraph V} (P : SimplePath G) : P.reverse.v = P.u := rfl

@[simp]
lemma reverse_graph {V : Type*} {G : SimpleGraph V} (P : SimplePath G) :
    P.reverse.graph = P.graph := by
  ext a b
  simp [reverse, graph]

lemma mem_support_reverse {V : Type*} {G : SimpleGraph V} (P : SimplePath G) (x : V) :
    x ∈ P.reverse.walk.support ↔ x ∈ P.walk.support := by
  simp [reverse]

/-- Lift a `SimplePath` along `G ≤ G'`. -/
def mono {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G') (P : SimplePath G) : SimplePath G' where
  u := P.u
  v := P.v
  ne_endpoints := P.ne_endpoints
  walk := P.walk.map (Hom.ofLE hle)
  isPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact P.support_nodup.map Function.injective_id

@[simp]
lemma mono_u {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G') (P : SimplePath G) :
    (P.mono hle).u = P.u := rfl

@[simp]
lemma mono_v {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G') (P : SimplePath G) :
    (P.mono hle).v = P.v := rfl

@[simp]
lemma mono_graph {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G') (P : SimplePath G) :
    (P.mono hle).graph = P.graph := by
  ext a b
  simp [mono, graph_adj_iff_mem_edges, Walk.edges_map]

@[simp]
lemma mono_support {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G') (P : SimplePath G) :
    (P.mono hle).walk.support = P.walk.support := by
  simp [mono]

/-- Push a `SimplePath` forward along an injective graph homomorphism `f : G →g H`. -/
def map {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (P : SimplePath G) : SimplePath H where
  u := f P.u
  v := f P.v
  ne_endpoints := fun h ↦ P.ne_endpoints (hf h)
  walk := P.walk.map f
  isPath := P.isPath.map hf

@[simp]
lemma map_u {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (P : SimplePath G) :
    (P.map f hf).u = f P.u := rfl

@[simp]
lemma map_v {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (P : SimplePath G) :
    (P.map f hf).v = f P.v := rfl

lemma map_support {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (P : SimplePath G) :
    (P.map f hf).walk.support = P.walk.support.map f := by
  simp [map]

lemma map_graph_adj {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (P : SimplePath G) (a b : W) :
    (P.map f hf).graph.Adj a b ↔ ∃ x y : U, P.graph.Adj x y ∧ f x = a ∧ f y = b := by
  rw [graph_adj_iff_mem_edges]
  simp only [map, Walk.edges_map, List.mem_map]
  constructor
  · rintro ⟨e, he, hmap⟩
    induction e with
    | h x y =>
      have hxy : P.graph.Adj x y := (P.graph_adj_iff_mem_edges x y).mpr he
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmap
      rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, y, hxy, rfl, rfl⟩
      · exact ⟨y, x, hxy.symm, rfl, rfl⟩
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    rw [graph_adj_iff_mem_edges] at hxy
    exact ⟨s(x, y), hxy, rfl⟩

/-- Single-edge `SimplePath` from `h : G.Adj u v`. -/
def ofAdj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : SimplePath G where
  u := u
  v := v
  ne_endpoints := h.ne
  walk := Walk.cons h Walk.nil
  isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne])

@[simp]
lemma ofAdj_u {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (ofAdj h).u = u := rfl

@[simp]
lemma ofAdj_v {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (ofAdj h).v = v := rfl

lemma ofAdj_support {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (ofAdj h).walk.support = [u, v] := rfl

lemma ofAdj_graph_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) (a b : V) :
    (ofAdj h).graph.Adj a b ↔ s(a, b) = s(u, v) := by
  simp [ofAdj, graph_adj_iff_mem_edges]

/- Walk construction from `List V` -/

/-- Build a `G.Walk` from a non-empty `G.Adj`-chain `l : List V` with exact support `l`. -/
def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []) (_ : l.IsChain (fun a b ↦ G.Adj a b)),
      { w : G.Walk (l.head hl) (l.getLast hl) // w.support = l }
  | [], hl, _ => False.elim (hl rfl)
  | [x], _, _ => ⟨Walk.nil, rfl⟩
  | x :: y :: rest, _, hch =>
    let hadj : G.Adj x y := by
      rw [List.isChain_cons_cons] at hch
      exact hch.1
    let hch' : (y :: rest).IsChain (fun a b ↦ G.Adj a b) := by
      rw [List.isChain_cons_cons] at hch
      exact hch.2
    let ⟨w', hw'⟩ := walkOfChain (y :: rest) (List.cons_ne_nil y rest) hch'
    ⟨Walk.cons hadj w', congrArg (x :: ·) hw'⟩

/-- Construct a `SimplePath G` from a duplicate-free `G.Adj`-chain `l : List V` of length `≥ 2`. -/
def ofList {V : Type*} {G : SimpleGraph V} (l : List V)
    (hlen : 2 ≤ l.length) (hnd : l.Nodup) (hch : l.IsChain (fun a b ↦ G.Adj a b)) :
    SimplePath G :=
  have hl : l ≠ [] := by
    intro h
    simp [h] at hlen
  let ⟨w, hw⟩ := walkOfChain l hl hch
  { u := l.head hl
    v := l.getLast hl
    ne_endpoints := by
      rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · simp only [List.head_cons, List.nodup_cons] at hnd ⊢
        intro hEq
        have hmem : (x :: y :: rest).getLast hl ∈ y :: rest := by
          simp
        exact hnd.1 (hEq ▸ hmem)
    walk := w
    isPath := Walk.IsPath.mk' (by rw [hw]; exact hnd) }

@[simp]
lemma ofList_support {V : Type*} {G : SimpleGraph V} (l : List V)
    (hlen : 2 ≤ l.length) (hnd : l.Nodup) (hch : l.IsChain (fun a b ↦ G.Adj a b)) :
    (ofList l hlen hnd hch).walk.support = l :=
  (walkOfChain l _ hch).2

@[simp]
lemma ofList_u {V : Type*} {G : SimpleGraph V} (l : List V)
    (hlen : 2 ≤ l.length) (hnd : l.Nodup) (hch : l.IsChain (fun a b ↦ G.Adj a b)) :
    (ofList l hlen hnd hch).u = l.head (by intro h; simp [h] at hlen) := rfl

@[simp]
lemma ofList_v {V : Type*} {G : SimpleGraph V} (l : List V)
    (hlen : 2 ≤ l.length) (hnd : l.Nodup) (hch : l.IsChain (fun a b ↦ G.Adj a b)) :
    (ofList l hlen hnd hch).v = l.getLast (by intro h; simp [h] at hlen) := rfl

/-- The support of any `SimplePath G` is a `G.Adj`-chain. -/
lemma support_isChain {V : Type*} {G : SimpleGraph V} (P : SimplePath G) :
    P.walk.support.IsChain (fun a b ↦ G.Adj a b) := by
  have aux : ∀ {a b : V} (w : G.Walk a b), w.support.IsChain (fun x y ↦ G.Adj x y) := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z h w' ih =>
      cases w' with
      | nil => simp [h]
      | cons h' w'' =>
        simp only [Walk.support_cons, List.isChain_cons_cons]
        exact ⟨h, ih⟩
  exact aux P.walk

/- Concatenation and Cycle Closing -/

/-- Concatenate two `SimplePath`s `P` (from `P.u` to `P.v`) and `Q` (from `Q.u = P.v` to `Q.v`)
that intersect ONLY at their shared endpoint `P.v = Q.u`. -/
def concat {V : Type*} {G : SimpleGraph V} (P Q : SimplePath G)
    (hjoin : P.v = Q.u)
    (hinter : ∀ x, x ∈ P.walk.support → x ∈ Q.walk.support → x = P.v) :
    SimplePath G where
  u := P.u
  v := Q.v
  ne_endpoints := by
    intro hEq
    have hmemP : P.u ∈ P.walk.support := P.u_mem_support
    have hmemQ : P.u ∈ Q.walk.support := by
      rw [hEq]
      exact Q.v_mem_support
    exact P.ne_endpoints (hinter P.u hmemP hmemQ)
  walk := P.walk.append (Q.walk.copy hjoin.symm rfl)
  isPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_append, Walk.support_copy, List.nodup_append]
    refine ⟨P.support_nodup, Q.support_nodup.tail, fun x hxP y hyQtail hxy ↦ ?_⟩
    subst hxy
    have hxQ : x ∈ Q.walk.support := List.mem_of_mem_tail hyQtail
    have hxv : x = P.v := hinter x hxP hxQ
    have hxu : x = Q.u := hxv.trans hjoin
    rcases Q with ⟨qu, qv, qne, qw, qhp⟩
    dsimp at hxu hyQtail
    subst hxu
    cases qw with
    | nil => exact qne rfl
    | cons _ w' =>
      have hnd := qhp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      rw [Walk.support_cons, List.tail_cons] at hyQtail
      exact hnd.1 hyQtail

@[simp]
lemma concat_u {V : Type*} {G : SimpleGraph V} (P Q : SimplePath G)
    (hjoin : P.v = Q.u)
    (hinter : ∀ x, x ∈ P.walk.support → x ∈ Q.walk.support → x = P.v) :
    (P.concat Q hjoin hinter).u = P.u := rfl

@[simp]
lemma concat_v {V : Type*} {G : SimpleGraph V} (P Q : SimplePath G)
    (hjoin : P.v = Q.u)
    (hinter : ∀ x, x ∈ P.walk.support → x ∈ Q.walk.support → x = P.v) :
    (P.concat Q hjoin hinter).v = Q.v := rfl

lemma concat_support_mem {V : Type*} {G : SimpleGraph V} (P Q : SimplePath G)
    (hjoin : P.v = Q.u)
    (hinter : ∀ x, x ∈ P.walk.support → x ∈ Q.walk.support → x = P.v) (x : V) :
    x ∈ (P.concat Q hjoin hinter).walk.support ↔ x ∈ P.walk.support ∨ x ∈ Q.walk.support := by
  simp only [concat, Walk.mem_support_append_iff, Walk.support_copy]

lemma concat_graph {V : Type*} {G : SimpleGraph V} (P Q : SimplePath G)
    (hjoin : P.v = Q.u)
    (hinter : ∀ x, x ∈ P.walk.support → x ∈ Q.walk.support → x = P.v) :
    (P.concat Q hjoin hinter).graph = P.graph ⊔ Q.graph := by
  ext a b
  simp [concat, graph_adj_iff_mem_edges]

lemma concat_disjoint {V : Type*} {G : SimpleGraph V} (P Q : SimplePath G)
    (hinter : ∀ x, x ∈ P.walk.support → x ∈ Q.walk.support → x = P.v) :
    Disjoint P.graph Q.graph := by
  rw [disjoint_iff]
  ext a b
  simp only [inf_adj, bot_adj, iff_false]
  rintro ⟨hP, hQ⟩
  have ⟨haP, hbP⟩ := P.adj_imp_mem_support hP
  have ⟨haQ, hbQ⟩ := Q.adj_imp_mem_support hQ
  have ha : a = P.v := hinter a haP haQ
  have hb : b = P.v := hinter b hbP hbQ
  exact hP.ne (ha.trans hb.symm)

/-- Close two edge-disjoint, internally vertex-disjoint `SimplePath`s `P` (`u → v`) and
`Q` (`v → u`) into a single simple cyclewalk `(P.walk.append ...)`! -/
lemma close_isCycle {V : Type*} {G : SimpleGraph V} (P Q : SimplePath G)
    (hu : Q.u = P.v) (hv : Q.v = P.u)
    (hdisj : Disjoint P.graph Q.graph)
    (hinter : ∀ x, x ∈ P.walk.support → x ∈ Q.walk.support → x = P.u ∨ x = P.v) :
    ∃ c : G.Walk P.u P.u, c.IsCycle ∧ c.toSubgraph.spanningCoe = P.graph ⊔ Q.graph := by
  rcases P with ⟨u, v, hne, p, hp⟩
  rcases Q with ⟨qu, qv, qne, q, hq⟩
  dsimp at hu hv hinter hdisj ⊢
  subst qu
  subst qv
  cases p with
  | nil => exact False.elim (hne rfl)
  | @cons _ w _ hadj p' =>
    have hp' : p'.IsPath := hp.of_cons
    have hu_not_p' : u ∉ p'.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hpath_append : (p'.append q).IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_append, List.nodup_append]
      refine ⟨hp'.support_nodup, hq.support_nodup.tail, fun x hxp' y hyqtail hxy ↦ ?_⟩
      subst hxy
      have hxp : x ∈ (Walk.cons hadj p').support := by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem u hxp'
      have hxq : x ∈ q.support := List.mem_of_mem_tail hyqtail
      rcases hinter x hxp hxq with rfl | rfl
      · exact hu_not_p' hxp'
      · cases hqw : q with
        | nil => exact qne rfl
        | cons _ q' =>
          have hndq := hq.support_nodup
          rw [hqw, Walk.support_cons, List.nodup_cons] at hndq
          rw [hqw, Walk.support_cons, List.tail_cons] at hyqtail
          exact hndq.1 hyqtail
    have hlen_two : 2 ≤ (p'.append q).length := by
      rw [Walk.length_append]
      by_contra hlt
      have hq_pos : 1 ≤ q.length := by
        cases q with
        | nil => exact False.elim (qne rfl)
        | cons _ _ => simp
      have hp'_zero : p'.length = 0 := by omega
      have hq_one : q.length = 1 := by omega
      cases p' with
      | cons _ _ => simp at hp'_zero
      | nil =>
        cases q with
        | nil => simp at hq_one
        | @cons _ z _ hadjq q'' =>
          cases q'' with
          | cons _ _ => simp at hq_one
          | nil =>
            have hP_uv : (SimplePath.mk u v hne (Walk.cons hadj Walk.nil) hp).graph.Adj u v := by
              rw [graph_adj_iff_mem_edges]
              simp
            have hQ_uv : (SimplePath.mk v u qne (Walk.cons hadjq Walk.nil) hq).graph.Adj u v := by
              rw [graph_adj_iff_mem_edges]
              simp [Sym2.eq_swap]
            have hbot : (⊥ : SimpleGraph V).Adj u v :=
              Disjoint.le_bot hdisj ⟨hP_uv, hQ_uv⟩
            exact hbot
    refine ⟨Walk.cons hadj (p'.append q),
      cons_isCycle_of_isPath_of_two_le_length hpath_append hlen_two hadj, ?_⟩
    ext a b
    simp only [Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges, sup_adj,
      graph_adj_iff_mem_edges, Walk.edges_cons, Walk.edges_append, List.mem_cons, List.mem_append,
      or_assoc]

/-- Closing two edge-disjoint, internally vertex-disjoint `SimplePath`s `P` and `Q` between the
same pair of endpoints (`{P.u, P.v} = {Q.u, Q.v}`) yields a 1-piece cycle decomposition! -/
lemma close_cycle {V : Type*} [Fintype V] {G : SimpleGraph V} (P Q : SimplePath G)
    (hu : Q.u = P.v) (hv : Q.v = P.u)
    (hdisj : Disjoint P.graph Q.graph)
    (hinter : ∀ x, x ∈ P.walk.support → x ∈ Q.walk.support → x = P.u ∨ x = P.v) :
    HasCycleEdgeDecomp (P.graph ⊔ Q.graph) 1 := by
  obtain ⟨c, hc, hspan⟩ := close_isCycle P Q hu hv hdisj hinter
  exact (HasCycleEdgeDecomp.of_walk_isCycle hc).congr_graph hspan

/-- Symmetric endpoint version of `close_cycle` when `Q.u = P.u` and `Q.v = P.v`. -/
lemma close_cycle_same_ends {V : Type*} [Fintype V] {G : SimpleGraph V} (P Q : SimplePath G)
    (hu : Q.u = P.u) (hv : Q.v = P.v)
    (hdisj : Disjoint P.graph Q.graph)
    (hinter : ∀ x, x ∈ P.walk.support → x ∈ Q.walk.support → x = P.u ∨ x = P.v) :
    HasCycleEdgeDecomp (P.graph ⊔ Q.graph) 1 := by
  have hdisj' : Disjoint P.graph Q.reverse.graph := by
    rwa [Q.reverse_graph]
  have hinter' : ∀ x, x ∈ P.walk.support → x ∈ Q.reverse.walk.support → x = P.u ∨ x = P.v := by
    intro x hxP hxQ
    rw [Q.mem_support_reverse] at hxQ
    exact hinter x hxP hxQ
  have h := close_cycle P Q.reverse hv hu hdisj' hinter'
  rwa [Q.reverse_graph] at h

end SimplePath

end Erdos184Proof
