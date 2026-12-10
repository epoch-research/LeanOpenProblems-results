import Submission.StarWindowHostGeometry

/-!
# Extract the actual current outside paths

Deleting at least one edge from each touched physical cycle leaves a forest
of maximum degree two. Its positive components are constructed as literal
simple paths with exact edge ownership. Untouched cycles are NOT extracted
or discarded. The endpoint test is degree one in this actual remainder.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalGraph PhysicalPathCover SelectiveScaffold StarWindowLocal
open scoped BigOperators Classical
noncomputable section
namespace StarWindowHost
variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

/-- A cycle in a graph of maximum degree two exhausts its whole component. -/
lemma cycle_component {v : V} (p : H.Walk v v) (hp : p.IsCycle)
    (hd : ∀ w, H.degree w ≤ 2) :
    ∀ x y, p.toSubgraph.Adj x y ↔ H.Adj x y ∧ H.Reachable v x := by
  have hfull : ∀ x ∈ p.toSubgraph.verts, ∀ y, H.Adj x y → p.toSubgraph.Adj x y := by
    intro x hx y hxy
    have hpdeg : (p.toSubgraph.neighborSet x).ncard = 2 :=
      hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hx)
    have hHdeg : (H.neighborSet x).ncard ≤ 2 := by
      rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
      exact hd x
    have heq := Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
      (by omega : (H.neighborSet x).ncard ≤ (p.toSubgraph.neighborSet x).ncard)
    change y ∈ p.toSubgraph.neighborSet x
    rw [heq]
    exact hxy
  intro x y
  constructor
  · intro h
    exact ⟨p.toSubgraph.adj_sub h, (p.takeUntil x (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert h))).reachable⟩
  · intro h
    exact hfull x (h.2.mem_subgraphVerts hfull p.start_mem_verts_toSubgraph) y h.1

namespace CycleFamily
variable (F : CycleFamily G)

def restrict (S : Finset G.Subgraph) (hS : S ⊆ F.pieces) : CycleFamily G :=
  ⟨S, fun C hC => F.cycles C (hS hC), fun _ hC _ hB h => F.disjoint (hS hC) (hS hB) h⟩

lemma graph_degree_le (v : V) : (familyGraph F.pieces).degree v ≤ 2 := by
  rw [StarWindowCompletion.degree_familyGraph F.edges_disjoint]
  by_cases hv : ∃ C ∈ F.pieces, v ∈ C.verts
  · obtain ⟨C, hC, hvC⟩ := hv
    rw [Finset.sum_eq_single C]
    · rw [StarWindowCompletion.degree_cycle C (F.cycles C hC), if_pos hvC]
    · intro B hB hBC
      have hn : v ∉ B.verts := fun hvB => hBC (F.vertex_owner hB hC hvB hvC)
      rw [StarWindowCompletion.degree_cycle B (F.cycles B hB), if_neg hn]
    · exact fun h => (h hC).elim
  · have hz : ∀ C ∈ F.pieces, C.spanningCoe.degree v = 0 := by
      intro C hC
      rw [StarWindowCompletion.degree_cycle C (F.cycles C hC), if_neg (fun h => hv ⟨C, hC, h⟩)]
    rw [Finset.sum_eq_zero hz]
    exact Nat.zero_le _

/-- Removing an edge of EVERY member destroys every cycle. -/
lemma delete_acyclic (released : Set (Sym2 V))
    (htouch : ∀ C ∈ F.pieces, F.Touched released C) :
    ((familyGraph F.pieces).deleteEdges released).IsAcyclic := by
  intro v p hp
  let q := p.mapLe ((familyGraph F.pieces).deleteEdges_le released)
  have hq : q.IsCycle := hp.mapLe _
  have hfirst : (familyGraph F.pieces).Adj v q.snd := q.adj_snd hq.not_nil
  obtain ⟨C, hC, hadj⟩ := hfirst
  have hvC : v ∈ C.verts := C.edge_vert hadj
  obtain ⟨e, heC, her⟩ := htouch C hC
  induction e using Sym2.ind with | _ x y =>
    let hom : C.coe →g familyGraph F.pieces := {
      toFun := Subtype.val
      map_rel' := fun h => ⟨C, hC, h⟩ }
    have hr : (familyGraph F.pieces).Reachable v x :=
      ((F.cycles C hC).1 ⟨v, hvC⟩ ⟨x, C.edge_vert heC⟩).map hom
    have heq : s(x, y) ∈ q.edges := Walk.adj_toSubgraph_iff_mem_edges.mp
      ((cycle_component q hq F.graph_degree_le x y).mpr ⟨⟨C, hC, heC⟩, hr⟩)
    have hep : s(x, y) ∈ p.edges := by simpa only [q, Walk.edges_mapLe_eq_edges] using heq
    exact (deleteEdges_adj.mp (p.adj_of_mem_edges hep)).2 her

/-- The released part of touched cycles only; untouched cycles stay separate. -/
def residual (released : Set (Sym2 V)) : SimpleGraph V :=
  (familyGraph (F.touched released)).deleteEdges released

lemma residual_le (released : Set (Sym2 V)) : F.residual released ≤ G :=
  ((familyGraph _).deleteEdges_le _).trans (familyGraph_le _)

lemma residual_acyclic (released : Set (Sym2 V)) : (F.residual released).IsAcyclic := by
  let E := F.restrict (F.touched released) (Finset.filter_subset _ _)
  exact E.delete_acyclic released (fun C hC => (F.mem_touched released C).mp hC |>.2)

lemma residual_degree_le (released : Set (Sym2 V)) (v : V) : (F.residual released).degree v ≤ 2 := by
  unfold residual
  convert (degree_le_of_le ((familyGraph _).deleteEdges_le released)).trans
    ((F.restrict (F.touched released) (Finset.filter_subset _ _)).graph_degree_le v) using 1 <;> congr!

lemma residual_edges (released : Set (Sym2 V)) (e : Sym2 V) :
    e ∈ (F.residual released).edgeSet ↔
      ∃ C ∈ F.touched released, e ∈ C.edgeSet ∧ e ∉ released := by
  induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet, residual, deleteEdges_adj]
    change ((∃ C ∈ F.touched released, C.Adj x y) ∧ s(x, y) ∉ released) ↔ _
    constructor
    · rintro ⟨⟨C, hC, he⟩, hn⟩; exact ⟨C, hC, he, hn⟩
    · rintro ⟨C, hC, he, hn⟩; exact ⟨⟨C, hC, he⟩, hn⟩
end CycleFamily

/-- Positive components only; removed connector vertices do not become fake
singleton outside paths. -/
def PositiveComponent (H : SimpleGraph V) :=
  {c : H.ConnectedComponent // ∃ x y, x ∈ c.supp ∧ H.Adj x y}

instance : Fintype (PositiveComponent H) := inferInstanceAs (Fintype {c : H.ConnectedComponent // ∃ x y, x ∈ c.supp ∧ H.Adj x y})

/-- A positive maximum-degree-two tree component has a full physical path. -/
theorem positive_component_path (hf : H.IsAcyclic) (hd : ∀ v, H.degree v ≤ 2)
    (c : PositiveComponent H) :
    ∃ e f : V, e ≠ f ∧ H.degree e = 1 ∧ H.degree f = 1 ∧
      ∃ p : H.Walk e f, p.IsPath ∧
      (∀ v, v ∈ p.support ↔ v ∈ c.val.supp) ∧
      (∀ x y, p.toSubgraph.Adj x y ↔ H.Adj x y ∧ x ∈ c.val.supp) := by
  obtain ⟨x, y, hx, hxy⟩ := c.property
  let x' : c.val := ⟨x, hx⟩
  let y' : c.val := ⟨y, c.val.mem_supp_of_adj_mem_supp hx hxy⟩
  have hxy' : x' ≠ y' := fun h => hxy.ne (congrArg Subtype.val h)
  let : Nontrivial c.val := ⟨⟨x', y', hxy'⟩⟩
  have ht := tree_two_leaves (hf.isTree_connectedComponent c.val)
    (fun v => c.val.connected_toSimpleGraph.preconnected.degree_pos_of_nontrivial v)
    (fun v => by rw [component_degree]; exact hd v)
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp ht
  have ha : c.val.toSimpleGraph.degree a = 1 := by
    have ha : a ∈ (Finset.univ.filter fun v : c.val => c.val.toSimpleGraph.degree v = 1) := by rw [hpair]; simp
    exact (Finset.mem_filter.mp ha).2
  have hb : c.val.toSimpleGraph.degree b = 1 := by
    have hb : b ∈ (Finset.univ.filter fun v : c.val => c.val.toSimpleGraph.degree v = 1) := by rw [hpair]; simp
    exact (Finset.mem_filter.mp hb).2
  rw [component_degree] at ha hb
  obtain ⟨p, hp⟩ := (c.val.reachable_of_mem_supp a.property b.property).exists_isPath
  have hgeom := leaf_path_component p hp (fun h => hab (Subtype.ext h)) ha hb hd
  have hreach (v : V) : H.Reachable a.val v ↔ v ∈ c.val.supp := by
    constructor
    · intro hr
      exact (ConnectedComponent.mem_supp_iff _ _).mpr
        ((ConnectedComponent.sound hr).symm.trans ((ConnectedComponent.mem_supp_iff _ _).mp a.property))
    · exact c.val.reachable_of_mem_supp a.property
  exact ⟨a.val, b.val, (fun h => hab (Subtype.ext h)), ha, hb, p, hp,
    fun v => (hgeom.1 v).trans (hreach v),
    fun x y => (hgeom.2 x y).trans (and_congr_right fun _ => hreach x)⟩

/-- The constructed path in each component, before lifting to the ambient. -/
def componentPath (hf : H.IsAcyclic) (hd : ∀ v, H.degree v ≤ 2) (c : PositiveComponent H) : PositivePath H where
  first := Classical.choose (positive_component_path hf hd c)
  last := Classical.choose (Classical.choose_spec (positive_component_path hf hd c))
  distinct := (Classical.choose_spec (Classical.choose_spec (positive_component_path hf hd c))).1
  walk := Classical.choose (Classical.choose_spec (Classical.choose_spec (positive_component_path hf hd c))).2.2.2
  simple := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (positive_component_path hf hd c))).2.2.2).1

lemma componentPath_spec (hf : H.IsAcyclic) (hd : ∀ v, H.degree v ≤ 2) (c : PositiveComponent H) :
    (∀ v, v ∈ (componentPath hf hd c).walk.support ↔ v ∈ c.val.supp) ∧
    (∀ x y, (componentPath hf hd c).walk.toSubgraph.Adj x y ↔ H.Adj x y ∧ x ∈ c.val.supp) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (positive_component_path hf hd c))).2.2.2).2

lemma componentPath_degrees (hf : H.IsAcyclic) (hd : ∀ v, H.degree v ≤ 2) (c : PositiveComponent H) :
    H.degree (componentPath hf hd c).first = 1 ∧ H.degree (componentPath hf hd c).last = 1 :=
  ⟨(Classical.choose_spec (Classical.choose_spec (positive_component_path hf hd c))).2.1,
    (Classical.choose_spec (Classical.choose_spec (positive_component_path hf hd c))).2.2.1⟩

/-- An exact physical path system, constructed from the realized forest. -/
def forestSystem (hHG : H ≤ G) (hf : H.IsAcyclic) (hd : ∀ v, H.degree v ≤ 2) :
    PathSystem G (PositiveComponent H) where
  path c := {
    first := (componentPath hf hd c).first
    last := (componentPath hf hd c).last
    walk := (componentPath hf hd c).walk.mapLe hHG
    simple := (componentPath hf hd c).simple.mapLe hHG
    distinct := (componentPath hf hd c).distinct }
  disjoint := by
    intro c d hcd v hc hd'
    have hc' : v ∈ c.val.supp := (componentPath_spec hf hd c).1 v |>.mp (by simpa only [Walk.support_mapLe_eq_support] using hc)
    have hd' : v ∈ d.val.supp := (componentPath_spec hf hd d).1 v |>.mp (by simpa only [Walk.support_mapLe_eq_support] using hd')
    exact hcd (Subtype.ext (((ConnectedComponent.mem_supp_iff _ _).mp hc').symm.trans
      ((ConnectedComponent.mem_supp_iff _ _).mp hd')))

lemma forestSystem_edges (hHG : H ≤ G) (hf : H.IsAcyclic) (hd : ∀ v, H.degree v ≤ 2) (e : Sym2 V) :
    (∃ c, e ∈ ((forestSystem hHG hf hd).path c).walk.edges) ↔ e ∈ H.edgeSet := by
  induction e using Sym2.ind with | _ x y =>
    constructor
    · rintro ⟨c, hc⟩
      have hc' : s(x, y) ∈ (componentPath hf hd c).walk.edges := by
        simpa only [forestSystem, Walk.edges_mapLe_eq_edges] using hc
      exact (componentPath hf hd c).walk.adj_of_mem_edges hc'
    · intro hxy
      let c : PositiveComponent H := ⟨H.connectedComponentMk x, x, y, rfl, hxy⟩
      refine ⟨c, ?_⟩
      change s(x, y) ∈ ((componentPath hf hd c).walk.mapLe hHG).edges
      rw [Walk.edges_mapLe_eq_edges, ← Walk.adj_toSubgraph_iff_mem_edges]
      exact (componentPath_spec hf hd c).2 x y |>.mpr ⟨hxy, rfl⟩

namespace CycleFamily
variable (F : CycleFamily G) (released : Set (Sym2 V))

/-- Release is now an OUTPUT, with no assumed path-decomposition premise. -/
def extract : F.Release released (PositiveComponent (F.residual released)) where
  paths := forestSystem (F.residual_le released) (F.residual_acyclic released) (F.residual_degree_le released)
  exact_edges e := (forestSystem_edges _ _ _ e).trans (F.residual_edges released e)

end CycleFamily
end StarWindowHost
