import Submission.CoronaFrontierSource

/-!
# Rooted finite-tree cuts, without enumeration

An oriented edge determines its actual deletion component.  Connected sets
avoiding an endpoint lie on one side.  At least one of two distinct ports
points away from an arbitrary global root.  Reverse rooted distance is a
finite height strictly decreasing throughout every such pendant component.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier
open SimpleGraph Finset StationaryTree

variable {U : Type*} [Fintype U]

/-- The literal component on the y side after deleting the edge xy. -/
def cutSide (G : SimpleGraph U) (x y : U) : Finset U :=
  {v | (G.deleteEdges {s(x,y)}).Reachable y v}.toFinset

@[simp] theorem mem_cutSide (G : SimpleGraph U) (x y v : U) :
    v ∈ cutSide G x y ↔ (G.deleteEdges {s(x,y)}).Reachable y v := Set.mem_toFinset

lemma cutSide_self (G : SimpleGraph U) (x y : U) : y ∈ cutSide G x y := by simp

lemma cutSide_not_anchor {G : SimpleGraph U} (hG : G.IsAcyclic) {x y : U} (hxy : G.Adj x y) :
    x ∉ cutSide G x y := by
  rw [mem_cutSide]
  intro hr
  exact (isAcyclic_iff_forall_adj_isBridge.mp hG hxy) hr.symm

/-- An edge leaving this component is exactly the deleted edge, in this direction. -/
theorem cutSide_boundary {G : SimpleGraph U} (hG : G.IsAcyclic) {x y u v : U}
    (hxy : G.Adj x y) (hu : u ∈ cutSide G x y) (hv : v ∉ cutSide G x y) (huv : G.Adj u v) :
    u = y ∧ v = x := by
  have he : s(u,v) = s(x,y) := by
    by_contra hn
    exact hv ((mem_cutSide _ _ _ _).mpr
      (((mem_cutSide _ _ _ _).mp hu).trans
        (show (G.deleteEdges {s(x,y)}).Adj u v from deleteEdges_adj.mpr ⟨huv, by simpa only [Set.mem_singleton_iff] using hn⟩).reachable))
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | he
  · exact (cutSide_not_anchor hG hxy hu).elim
  · exact he

/-- The deletion component is connected in the original core, not just in a
new combinatorial representation of it. -/
theorem cutSide_connected (G : SimpleGraph U) (x y : U) :
    (G.induce (cutSide G x y : Set U)).Connected := by
  let H := G.deleteEdges {s(x,y)}
  let c := H.connectedComponentMk y
  have he : (cutSide G x y : Set U) = c.supp := by
    ext v
    simp only [Finset.mem_coe, mem_cutSide, ConnectedComponent.mem_supp_iff]
    change (G.deleteEdges {s(x,y)}).Reachable y v ↔ H.connectedComponentMk v = H.connectedComponentMk y
    rw [ConnectedComponent.eq]
    exact reachable_comm
  rw [he]
  apply c.connected_toSimpleGraph.mono
  intro u v h
  exact (deleteEdges_adj.mp h).1

/-- A path in a set avoiding either endpoint survives deletion of the edge. -/
theorem connected_reachable_delete {G : SimpleGraph U} {S : Finset U}
    (hS : (G.induce (S : Set U)).Connected) {x y u v : U}
    (ha : x ∉ S ∨ y ∉ S) (hu : u ∈ S) (hv : v ∈ S) :
    (G.deleteEdges {s(x,y)}).Reachable u v := by
  let e : G.induce (S : Set U) →g G.deleteEdges {s(x,y)} := {
    toFun := Subtype.val
    map_rel' := by
      intro a b hab
      apply deleteEdges_adj.mpr
      refine ⟨hab, ?_⟩
      intro he
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨he, hf⟩ | ⟨he, hf⟩
      · rcases ha with hx | hy
        · exact hx (he ▸ a.property)
        · exact hy (hf ▸ b.property)
      · rcases ha with hx | hy
        · exact hx (hf ▸ b.property)
        · exact hy (he ▸ a.property) }
  exact (hS ⟨u, hu⟩ ⟨v, hv⟩).map e

/-- The connected input lies wholly on the anchor side. -/
theorem cutSide_disjoint {G : SimpleGraph U} (hG : G.IsAcyclic) {N : Finset U}
    (hN : (G.induce (N : Set U)).Connected) {x y : U}
    (hx : x ∈ N) (hy : y ∉ N) (hxy : G.Adj x y) : Disjoint N (cutSide G x y) := by
  apply Finset.disjoint_left.mpr
  intro u hu hd
  have hp := connected_reachable_delete hN (x := x) (Or.inr hy) hu hx
  exact cutSide_not_anchor hG hxy ((mem_cutSide _ _ _ _).mpr
    (((mem_cutSide _ _ _ _).mp hd).trans hp))

/-- A different boundary port cannot lie in this pendant component. -/
theorem other_port_not_cutSide {G : SimpleGraph U} (hG : G.IsAcyclic) {N : Finset U}
    (hN : (G.induce (N : Set U)).Connected) {x y z w : U}
    (hx : x ∈ N) (hy : y ∉ N) (hxy : G.Adj x y)
    (hz : z ∈ N) (hzw : G.Adj z w) (hwy : w ≠ y) : w ∉ cutSide G x y := by
  intro hw
  have hzout : z ∉ cutSide G x y := fun h => Finset.disjoint_left.mp
    (cutSide_disjoint hG hN hx hy hxy) hz h
  exact hwy (cutSide_boundary hG hxy hw hzout hzw.symm).1

/-- Distinct outward boundary branches of a connected set are disjoint. -/
theorem port_cutSides_disjoint {G : SimpleGraph U} (hG : G.IsAcyclic) {N : Finset U}
    (hN : (G.induce (N : Set U)).Connected) {x y z w : U}
    (hx : x ∈ N) (hy : y ∉ N) (hxy : G.Adj x y)
    (hz : z ∈ N) (hw : w ∉ N) (hzw : G.Adj z w) (hwy : w ≠ y) :
    Disjoint (cutSide G x y) (cutSide G z w) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  have hxout : x ∉ cutSide G z w := fun h => Finset.disjoint_left.mp
    (cutSide_disjoint hG hN hz hw hzw) hx h
  have hr := connected_reachable_delete (cutSide_connected G z w)
    (y := y) (Or.inl hxout) hv' (cutSide_self G z w)
  have hwin : w ∈ cutSide G x y := (mem_cutSide _ _ _ _).mpr
    (((mem_cutSide _ _ _ _).mp hv).trans hr)
  exact other_port_not_cutSide hG hN hx hy hxy hz hzw hwy hwin

/-- Uniqueness of tree paths identifies their lengths with rooted distance. -/
theorem tree_path_length {G : SimpleGraph U} (hG : G.IsTree) {x y : U}
    (p : G.Walk x y) (hp : p.IsPath) : p.length = G.dist x y := by
  obtain ⟨q, hq, hd⟩ := hG.connected.exists_path_of_dist x y
  have he : p = q := congrArg Subtype.val (hG.isAcyclic.subsingleton_path x y |>.elim ⟨p,hp⟩ ⟨q,hq⟩)
  exact he ▸ hd

/-- Rooted distance strictly increases past an edge whose far side misses the root. -/
theorem dist_lt_on_cutSide {G : SimpleGraph U} (hG : G.IsTree) {r x y v : U}
    (hxy : G.Adj x y) (hr : r ∉ cutSide G x y) (hv : v ∈ cutSide G x y) :
    G.dist r x < G.dist r v := by
  obtain ⟨p, hp, hd⟩ := hG.connected.exists_path_of_dist r v
  have hsep : ¬ (G.deleteEdges {s(x,y)}).Reachable r v := by
    intro hh
    exact hr ((mem_cutSide _ _ _ _).mpr (((mem_cutSide _ _ _ _).mp hv).trans hh.symm))
  have hx := p.fst_mem_support_of_mem_edges (p.mem_edges_of_not_reachable_deleteEdges hsep)
  have hne : x ≠ v := fun he => cutSide_not_anchor hG.isAcyclic hxy (he ▸ hv)
  rw [← tree_path_length hG (p.takeUntil x hx) (hp.takeUntil hx), ← hd]
  exact Walk.length_takeUntil_lt_length hx hne

/-- Reverse height has exactly the descendant decrease needed for a DAG rank.
It need not distinguish unrelated vertices on the same level. -/
def height (G : SimpleGraph U) (r v : U) : ℕ := Fintype.card U - G.dist r v

lemma dist_lt_card {G : SimpleGraph U} (hG : G.IsTree) (r v : U) :
    G.dist r v < Fintype.card U := by
  obtain ⟨p, hp, hd⟩ := hG.connected.exists_path_of_dist r v
  rw [← hd]
  exact hp.length_lt

theorem height_lt_on_cutSide {G : SimpleGraph U} (hG : G.IsTree) {r x y v : U}
    (hxy : G.Adj x y) (hr : r ∉ cutSide G x y) (hv : v ∈ cutSide G x y) :
    height G r v < height G r x := by
  have hlt := dist_lt_on_cutSide hG hxy hr hv
  have hb := dist_lt_card hG r v
  unfold height
  omega

namespace Core
variable {A B : Type*} [Fintype A] [Fintype B] (C : Core A B)

/-- The whole branch beyond a port, including the consumed A vertex. -/
def pendant {N : Finset (A ⊕ B)} (p : C.Port N) : Finset (A ⊕ B) :=
  cutSide C.graph (.inr (C.anchor p)) (.inl p.val)

lemma pendant_self {N : Finset (A ⊕ B)} (p : C.Port N) : Sum.inl p.val ∈ C.pendant p :=
  cutSide_self _ _ _

lemma pendant_connected {N : Finset (A ⊕ B)} (p : C.Port N) :
    (C.graph.induce (C.pendant p : Set (A ⊕ B))).Connected := cutSide_connected _ _ _

lemma pendant_disjoint {N : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N) :
    Disjoint N (C.pendant p) :=
  cutSide_disjoint C.tree.isAcyclic hN.connected (C.anchor_mem p) p.property.1 (C.anchor_adj p).symm

lemma pendant_boundary {N : Finset (A ⊕ B)} (p : C.Port N) {u v : A ⊕ B}
    (hu : u ∈ C.pendant p) (hv : v ∉ C.pendant p) (huv : C.graph.Adj u v) :
    u = Sum.inl p.val ∧ v = Sum.inr (C.anchor p) :=
  cutSide_boundary C.tree.isAcyclic (C.anchor_adj p).symm hu hv huv

lemma other_port_outside_pendant {N : Finset (A ⊕ B)} (hN : C.Admissible N)
    (p q : C.Port N) (hqp : q ≠ p) : Sum.inl q.val ∉ C.pendant p :=
  other_port_not_cutSide C.tree.isAcyclic hN.connected (C.anchor_mem p) p.property.1
    (C.anchor_adj p).symm (C.anchor_mem q) (C.anchor_adj q).symm
    (fun he => hqp (Subtype.ext (Sum.inl_injective he)))

/-- At least one of any two ports points away from the chosen global root. -/
theorem exists_downward_port {N : Finset (A ⊕ B)} (hN : C.Admissible N)
    (hports : 2 ≤ Fintype.card (C.Port N)) (r : A ⊕ B) :
    ∃ p : C.Port N, r ∉ C.pendant p ∧ ∃ q : C.Port N, q ≠ p := by
  let : Nontrivial (C.Port N) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (C.Port N)
  by_cases hp : r ∈ C.pendant p
  · refine ⟨q, ?_, p, hpq⟩
    have hd := port_cutSides_disjoint C.tree.isAcyclic hN.connected
      (C.anchor_mem p) p.property.1 (C.anchor_adj p).symm
      (C.anchor_mem q) q.property.1 (C.anchor_adj q).symm
      (fun he => hpq (Subtype.ext (Sum.inl_injective he).symm))
    exact fun hq => Finset.disjoint_left.mp hd hp hq
  · exact ⟨p, hp, q, hpq.symm⟩

/-- The union with a whole pendant is admissible; a second port makes it proper. -/
theorem pendant_parent_admissible {N : Finset (A ⊕ B)} (hN : C.Admissible N)
    (p q : C.Port N) (hqp : q ≠ p) : C.Admissible (N ∪ C.pendant p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    have hq : Sum.inl q.val ∈ N ∪ C.pendant p := he ▸ Finset.mem_univ _
    exact (Finset.mem_union.mp hq).elim q.property.1 (C.other_port_outside_pendant hN p q hqp)
  · rw [Finset.coe_union]
    exact connected_induce_union hN.connected.preconnected (C.pendant_connected p).preconnected
      (C.anchor_mem p) (C.pendant_self p) (C.anchor_adj p).symm
  · intro a ha b hab
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (hN.closedA a ha b hab)
    · by_cases hb : Sum.inr b ∈ C.pendant p
      · exact Finset.mem_union_right _ hb
      · have he := (C.pendant_boundary p ha hb hab).2
        exact Finset.mem_union_left _ (he.symm ▸ C.anchor_mem p)
  · intro b hb a a' ha ha' hab hab'
    rcases Finset.mem_union.mp hb with hb | hb
    · exact hN.atB b hb a a' (fun h => ha (Finset.mem_union_left _ h))
        (fun h => ha' (Finset.mem_union_left _ h)) hab hab'
    · have he := (C.pendant_boundary p hb (fun h => ha (Finset.mem_union_right _ h)) hab.symm).1
      cases he

/-- Every vertex of a downward pendant has strictly smaller reverse height. -/
theorem pendant_height_lt {N : Finset (A ⊕ B)} (p : C.Port N) (r : A ⊕ B)
    (hr : r ∉ C.pendant p) {v : A ⊕ B} (hv : v ∈ C.pendant p) :
    height C.graph r v < height C.graph r (.inr (C.anchor p)) :=
  height_lt_on_cutSide C.tree (C.anchor_adj p).symm hr hv

end Core
end Erdos571.CoronaFrontier
