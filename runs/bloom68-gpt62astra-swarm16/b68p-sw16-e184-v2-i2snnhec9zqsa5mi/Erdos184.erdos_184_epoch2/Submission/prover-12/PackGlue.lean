import Submission.LocalEdges
import Submission.DenseCleanBounded
import Submission.DenseAllowance

/-! # The three simultaneous packs in a single-proxy contraction

The physical edges of the proxy pack, the matched-spokes pack and the internal
pack are intrinsically disjoint. Their routed edges all lie in the same reserve
band, but are disjoint by simultaneous scheduling. This file checks that their
union has exactly the coverage required for the three cleanup families.
-/
namespace EGPackGlue
open Finset SimpleGraph EGLocalEdges EGCyclePacking
open scoped Classical
variable {V : Type*}

/-- Membership in a set of *oriented* spokes, viewed as undirected edges. -/
def spoke (S : Finset (V × V)) (a b : V) := (a,b) ∈ S ∨ (b,a) ∈ S

/-- The three kinds of edges available without routing. `T` is the set of
unpaired oriented spokes; normal `S` is `links G C E`. -/
structure Index (V : Type*) where
  C : Finset V
  U : Finset V
  S : Finset (V × V)
  T : Finset (V × V)
  sub : T ⊆ S
  sides : ∀ ⦃a b⦄, (a,b) ∈ S → a ∈ C ∧ b ∉ C

variable (d : Index V)

namespace Index

/-- Unordered endpoints should be internal to the non-reserve host. -/
def inner (a b : V) : Prop := a ∈ d.C \ d.U ∧ b ∈ d.C \ d.U

/-- Unordered endpoints form a matched spoke. -/
def matched (a b : V) : Prop := spoke (d.S \ d.T) a b

/-- Edges of the quotient with their original witnesses restored. -/
def outer (a b : V) : Prop := (a ∉ d.C ∧ b ∉ d.C) ∨ spoke d.T a b

/-- The possible (not necessarily used) routing edges. -/
def band (a b : V) : Prop := a ∈ d.C ∧ b ∈ d.C ∧ (a ∈ d.U ∨ b ∈ d.U)

private lemma cross_spoke {a b : V} {P : Finset (V × V)} (h : P ⊆ d.S) :
    spoke P a b → (a ∈ d.C ∧ b ∉ d.C) ∨ (b ∈ d.C ∧ a ∉ d.C) :=
  fun v ↦ v.elim (fun hm ↦ .inl (d.sides (h hm))) (fun hm ↦ .inr (d.sides (h hm)))

/-- The oriented spoke is unique given its unordered pair. -/
lemma matched_not_single (a b : V) : d.matched a b → ¬spoke d.T a b := by
  classical
  intro hw hq
  rcases hw with h|h <;> obtain ⟨hs,hns⟩ := Finset.mem_sdiff.mp h <;> rcases hq with ht|ht
  · exact hns ht
  · exact (d.sides (d.sub ht)).2 (d.sides hs).1
  · exact (d.sides (d.sub ht)).2 (d.sides hs).1
  · exact hns ht

lemma statuses (a b : V) :
    (d.inner a b → ¬d.matched a b ∧ ¬d.outer a b ∧ ¬d.band a b) ∧
    (d.matched a b → ¬d.outer a b ∧ ¬d.band a b) ∧ (d.outer a b → ¬d.band a b) := by
  classical
  have h1 : d.matched a b → _ := d.cross_spoke (Finset.sdiff_subset : d.S\d.T ⊆ d.S)
  have h2 := d.cross_spoke (a:=a) (b:=b) d.sub
  have h3 := d.matched_not_single a b
  simp only [inner, Finset.mem_sdiff, outer, band]
  tauto

end Index

/-- An edge set in the common ambient graph, with a classification separating its
physical edges from its scheduled edges. `r a b` typically says that `s(a,b)`
occurs on one of this pack's scheduled paths. -/
structure Pack (G : SimpleGraph V) (base route : V → V → Prop) (k : ℕ) [Fintype V] where
  graph : SimpleGraph V
  le : graph ≤ G
  bounded : Bounded graph k
  adj : ∀ a b, graph.Adj a b ↔ (G.Adj a b ∧ base a b) ∨ route a b

/-- Index for the local healthy shell and an arbitrary choice `T` of singleton spokes. -/
noncomputable def shell [Fintype V] (G : SimpleGraph V) (B Z X U : Finset V)
    (T : Finset (V × V)) (ht : T ⊆ links G (B \ Z) ((univ \ B) \ X)) : Index V :=
  ⟨B \ Z, U, links G (B \ Z) ((univ \ B) \ X), T, ht, fun ⦃_ _⦄ h ↦ by
    obtain ⟨ha,hy,_⟩ := mem_links.mp h
    exact ⟨ha, fun hb ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (Finset.mem_sdiff.mp hb).1⟩⟩

/-- Three edge packs with separately scheduled returns, also applicable before final cleanup. -/
theorem combine [Fintype V] {G : SimpleGraph V} {ri rw rq : V → V → Prop} {i w q : ℕ}
    (pi : Pack G d.inner ri i) (pw : Pack G d.matched rw w) (pq : Pack G d.outer rq q)
    (hband : ∀ a b, ri a b ∨ rw a b ∨ rq a b → d.band a b)
    (hd : ∀ a b, (ri a b → ¬rw a b ∧ ¬rq a b) ∧ (rw a b → ¬rq a b)) :
    let H := pi.graph ⊔ pw.graph ⊔ pq.graph
    H ≤ G ∧ Bounded H (q + (i + w)) ∧
      ∀ a b, G.Adj a b → (d.inner a b ∨ d.matched a b ∨ d.outer a b) → H.Adj a b := by
  intro H
  have dis (a b : V) : (pi.graph.Adj a b → ¬pw.graph.Adj a b ∧ ¬pq.graph.Adj a b) ∧
      (pw.graph.Adj a b → ¬pq.graph.Adj a b) := by
    have hs := d.statuses a b
    have h := hband a b
    have e := hd a b
    rw [pi.adj,pw.adj,pq.adj]; tauto
  have diw : Disjoint pi.graph pw.graph := SimpleGraph.disjoint_left.mpr (fun a b e ↦ ((dis a b).1 e).1)
  have diq : Disjoint pi.graph pq.graph := SimpleGraph.disjoint_left.mpr (fun a b e ↦ ((dis a b).1 e).2)
  have dwq : Disjoint pw.graph pq.graph := SimpleGraph.disjoint_left.mpr (fun a b ↦ (dis a b).2)
  refine ⟨sup_le (sup_le pi.le pw.le) pq.le,?_,?_⟩
  · simpa only [Nat.add_comm q] using Bounded.sup (disjoint_sup_left.mpr ⟨diq,dwq⟩) (Bounded.sup diw pi.bounded pw.bounded) pq.bounded
  · intro a b hg h; simp only [H,sup_adj,pi.adj,pw.adj,pq.adj]; tauto

/-- Exact coverage of the shell once all three packs have been realized. The
conclusion is immediately consumable by `EGDenseClean.bounded_cleanup`. -/
theorem prepare [Fintype V] {G : SimpleGraph V} {B Z X U : Finset V}
    {T : Finset (V × V)} (ht : T ⊆ links G (B \ Z) ((univ \ B) \ X))
    {ri rw rq : V → V → Prop} {i w q : ℕ}
    (pi : Pack G (shell G B Z X U T ht).inner ri i)
    (pw : Pack G (shell G B Z X U T ht).matched rw w)
    (pq : Pack G (shell G B Z X U T ht).outer rq q)
    (hband : ∀ a b, ri a b ∨ rw a b ∨ rq a b → (shell G B Z X U T ht).band a b)
    (hd : ∀ a b, (ri a b → ¬rw a b ∧ ¬rq a b) ∧ (rw a b → ¬rq a b)) :
    ∃ H ≤ G, Bounded H (q + (i + w)) ∧ ∀ a b, G.Adj a b →
      ¬EGDenseClean.cross (B\Z) X a b → ¬EGDenseClean.cross (B\Z) Z a b →
      ¬EGDenseClean.reservoir (B\Z) U a b → H.Adj a b := by
  classical
  obtain ⟨hle,hb,hcov⟩ := combine _ pi pw pq hband hd
  refine ⟨_,hle,hb,EGLocalEdges.cov ?_ ?_ ?_⟩
  · intro a b ha hb e; exact hcov a b e (.inl ⟨ha,hb⟩)
  · intro a b ha hb e; exact hcov a b e (.inr (.inr (.inl ⟨ha,hb⟩)))
  · intro a b e; apply hcov a b (mem_links.mp e).2.2
    by_cases h : (a,b) ∈ T
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inl (.inl (Finset.mem_sdiff.mpr ⟨e,h⟩)))

/-- A marked edge belongs to some walk of a routed family. -/
def routed {I : Type*} {G : SimpleGraph V} {s t : I → V} (p : ∀ i, G.Walk (s i) (t i))
    (a b : V) : Prop := ∃ i, s(a,b) ∈ (p i).edgeSet

lemma routed_le_band {I : Type*} {K : SimpleGraph V} {s t : I → V} (p : ∀ i, K.Walk (s i) (t i))
    (hs : ∀ i v, v ∈ (p i).support → v ∈ d.C)
    (ht : ∀ a b, K.Adj a b → a ∈ d.U ∨ b ∈ d.U) {a b : V} (h : routed p a b) : d.band a b := by
  obtain ⟨i,hi⟩ := h
  exact ⟨hs i _ ((p i).fst_mem_support_of_mem_edges hi),hs i _ ((p i).snd_mem_support_of_mem_edges hi),
    ht _ _ (K.mem_edgeSet.mp ((p i).edges_subset_edgeSet hi))⟩

lemma routed_separate {I J : Type*} {G K : SimpleGraph V} {s t : I → V} {s' t' : J → V}
    {p : ∀ i, G.Walk (s i) (t i)} {q : ∀ j, K.Walk (s' j) (t' j)}
    (h : ∀ i j, Disjoint (p i).edgeSet (q j).edgeSet) {a b : V} :
    routed p a b → ¬routed q a b := fun ⟨i,hi⟩ ⟨j,hj⟩ ↦ Set.disjoint_left.mp (h i j) hi hj

lemma spoke_iff_exists (P : Finset (V × V)) (a b : V) :
    spoke P a b ↔ ∃ z ∈ P, s(a,b) = s(z.1,z.2) := by
  constructor
  · rintro (h|h)
    · exact ⟨(a,b),h,rfl⟩
    · exact ⟨(b,a),h,Sym2.eq_swap⟩
  · rintro ⟨⟨u,v⟩,hi,he⟩
    rcases Sym2.eq_iff.mp he with h|h <;> obtain ⟨rfl,rfl⟩ := h
    · exact Or.inl hi
    · exact Or.inr hi

/-- Supremum membership, specialized to walks, with no naming requirement on the graph. -/
lemma routed_sup [Fintype V] {I : Type*} [Fintype I] {K : SimpleGraph V} {s t : I → V}
    (p : ∀ i, K.Walk (s i) (t i)) (a b : V) :
    (univ.sup (fun i ↦ (p i).toSubgraph.spanningCoe)).Adj a b ↔ routed p a b := by
  classical
  have aux (S : Finset I) (e : Sym2 V) : e ∈ (S.sup fun i ↦ (p i).toSubgraph.spanningCoe).edgeSet ↔
      ∃ i∈S, e∈(p i).edgeSet := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hn ih => simp [Finset.sup_insert,edgeSet_sup,Subgraph.edgeSet_spanningCoe,Walk.edgeSet_toSubgraph,ih]
  simpa only [routed, mem_univ, true_and, SimpleGraph.mem_edgeSet] using aux univ s(a,b)

/-- Convenient choice of the domain graph for the internal path partition. -/
noncomputable def slab (G : SimpleGraph V) (A : Finset V) := G.between (A : Set V) A

@[simp] lemma slab_adj (G : SimpleGraph V) (A : Finset V) (a b : V) :
    (slab G A).Adj a b ↔ G.Adj a b ∧ (a∈A ∧ b∈A) := by simp [slab,between_adj]

lemma support_slab (G : SimpleGraph V) (A : Finset V) : (slab G A).support ⊆ A :=
  fun _ ⟨_,e⟩ ↦ ((slab_adj ..).mp e).2.1

/-- Package the exact supremum bound returned by `PathSystem.close_paths_in_block`. -/
def of_inner [Fintype V] {G K H : SimpleGraph V} {I : Type*} [Fintype I]
    {s t : I → V} (p : ∀ i, K.Walk (s i) (t i)) (hK : K ≤ G)
    (hH : ∀ a b, H.Adj a b ↔ G.Adj a b ∧ d.inner a b) {k : ℕ}
    (hp : Bounded (H ⊔ univ.sup fun i ↦ (p i).toSubgraph.spanningCoe) k) :
    Pack G d.inner (routed p) k :=
  ⟨_, sup_le (fun a b e ↦ ((hH a b).mp e).1)
    (Finset.sup_le fun i _ ↦ (p i).toSubgraph.spanningCoe_le.trans hK), hp,
    fun a b ↦ by simp only [sup_adj,routed_sup,hH]⟩

/-- Package the edge-set formula returned by `EGWithin.Plan.realize`. -/
def of_matched [Fintype V] {G H : SimpleGraph V} {I : Type*} {K : SimpleGraph V}
    {s t : I → V} (p : ∀ i, K.Walk (s i) (t i)) {k : ℕ} (hl : H ≤ G) (hb : Bounded H k)
    (h : ∀ e, e ∈ H.edgeSet ↔ (∃ z ∈ d.S \ d.T, e = s(z.1,z.2)) ∨ ∃ i, e ∈ (p i).edges) :
    Pack G d.matched (routed p) k := by
  refine ⟨H,hl,hb,?_⟩
  intro a b
  have aux : H.Adj a b ↔ d.matched a b ∨ routed p a b := by
    simpa only [SimpleGraph.mem_edgeSet,←spoke_iff_exists,Index.matched,routed,Walk.mem_edgeSet] using h s(a,b)
  constructor
  · intro e; exact (aux.mp e).imp (fun hm ↦ ⟨hl e,hm⟩) id
  · intro hh; exact aux.mpr <| hh.imp And.right id

/-- Package `EGProxy.Plan.realize`. Its physical edge set `F` can be expressed
using actual graph adjacency or just an edge-set membership formula. -/
def of_outer [Fintype V] {G H K : SimpleGraph V} {I : Type*} {s t : I → V}
    (p : ∀ i, K.Walk (s i) (t i)) {F : Set (Sym2 V)} {k : ℕ} (hl : H ≤ G) (hb : Bounded H k)
    (he : H.edgeSet = F ∪ (⋃ i, (p i).edgeSet))
    (hF : ∀ a b, s(a,b) ∈ F ↔ (G.Adj a b ∧ a ∉ d.C ∧ b ∉ d.C) ∨ spoke d.T a b) :
    Pack G d.outer (routed p) k := by
  refine ⟨H,hl,hb,?_⟩
  intro a b
  have hh : H.Adj a b ↔ ((G.Adj a b ∧ a ∉ d.C ∧ b ∉ d.C) ∨ spoke d.T a b) ∨ routed p a b := by
    rw [← mem_edgeSet, he, Set.mem_union, hF, Set.mem_iUnion]; rfl
  have hg : H.Adj a b → G.Adj a b := fun e ↦ hl e
  unfold Index.outer; tauto

section Final
variable [Fintype V] {G : SimpleGraph V} {B Z X U : Finset V}
  {T : Finset (V × V)} {ht : T ⊆ links G (B \ Z) ((univ \ B) \ X)}
  {ri rw rq : V → V → Prop} {i w q : ℕ}
  (pi : Pack G (shell G B Z X U T ht).inner ri i)
  (pw : Pack G (shell G B Z X U T ht).matched rw w)
  (pq : Pack G (shell G B Z X U T ht).outer rq q)
  (hband : ∀ a b, ri a b ∨ rw a b ∨ rq a b → (shell G B Z X U T ht).band a b)
  (hd : ∀ a b, (ri a b → ¬rw a b ∧ ¬rq a b) ∧ (rw a b → ¬rq a b))
include pi pw pq hband hd

/-- The three realized packs, after the bipartite and weak cleanup operations. -/
theorem finish (hX : X ⊆ univ \ B) (hU : U ⊆ B \ Z) :
    let C := B \ Z
    Bounded G (q+(i+w) + 2*(C.card+X.card+Z.card) + 2*C.card + 2*U.card*(U.card.log2+1)) := by
  classical
  intro C
  obtain ⟨H,hHG,hb,hcov⟩ := prepare ht pi pw pq hband hd
  refine EGDenseClean.bounded_cleanup G H C X Z U hHG hb ?_ ?_ hU hcov
  · exact Finset.disjoint_left.mpr (fun y hy hX' ↦ (Finset.mem_sdiff.mp (hX hX')).2 (Finset.mem_sdiff.mp hy).1)
  · exact Finset.disjoint_left.mpr (fun y hy ↦ (Finset.mem_sdiff.mp hy).2)

/-- The dense branch on `G`: after the recursive quotient was solved and its
paths scheduled together with the other paths, all costs fit the allowance. -/
theorem finish_allowance {D A coef r : ℕ} (hX : X ⊆ univ \ B) (hU : U ⊆ B \ Z) (hZ : Z ⊆ B)
    (hsize : 128*D ≤ B.card) (hD : 0<D) (hz : Z.card ≤ D) (hx : X.card ≤ A * B.card)
    (hulog : 2*U.card*((Fintype.card V).log2+1) ≤ B.card) (hr : r+(B \ Z).card ≤ Fintype.card V+1)
    (hpi : i ≤ 4*B.card) (hpw : w ≤ 2*B.card+2*D+1) (hpq : q ≤ EGOverlap.allowance coef r)
    (hc : 2*EGDenseAllowance.K A ≤ coef) : Bounded G (EGOverlap.allowance coef (Fintype.card V)) := by
  classical
  have h := EGDenseAllowance.step_relaxed (Finset.card_sdiff_add_card_eq_card hZ) hsize hD hz hx
    (Finset.card_le_card hU) hulog B.card_le_univ hr hpi hpw hc
  apply (finish pi pw pq hband hd hX hU).mono; omega

end Final

end EGPackGlue
