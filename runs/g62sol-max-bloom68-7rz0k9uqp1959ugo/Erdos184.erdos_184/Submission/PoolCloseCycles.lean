import Submission.PoolCloseBodies
import Submission.PoolCloseRouting

/-!
# Closing one body

The closure of each body path starts with its first spoke, traverses the
pool route, takes the second spoke backwards, then returns along the body
path. The body and route supports are disjoint; this includes the case in
which both spokes lead to the same pool vertex and the route is empty.
-/

namespace Erdos184.PoolClose

open SimpleGraph Pool Routing

variable {V I : Type*}

/-- The graph consists of one simple cycle, allowing ambient isolated vertices. -/
def CyclePiece (H : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : H.Walk v v), p.IsCycle ∧ p.edgeSet = H.edgeSet

private def closeWalk {G : SimpleGraph V} {a b x y : V} (p : G.Walk a b)
    (ha : G.Adj a x) (hb : G.Adj b y) (q : G.Walk x y) : G.Walk a a :=
  Walk.cons ha (q.append (Walk.cons hb.symm p.reverse))

private theorem closeWalk_mem {G : SimpleGraph V} {a b x y : V} (p : G.Walk a b)
    (ha : G.Adj a x) (hb : G.Adj b y) (q : G.Walk x y) (e : Sym2 V) :
    e ∈ (closeWalk p ha hb q).edgeSet ↔ e ∈ p.edgeSet ∨ e ∈ q.edgeSet ∨ e = s(a, x) ∨ e = s(b, y) := by
  simp only [closeWalk, Walk.edgeSet_cons, Walk.edgeSet_append, Walk.edgeSet_reverse,
    Set.mem_insert_iff, Set.mem_union, show s(y, b) = s(b, y) from Sym2.eq_swap]
  tauto

private theorem closeWalk_isCycle {G : SimpleGraph V} {W : Finset V} {a b x y : V}
    {p : G.Walk a b} {ha : G.Adj a x} {hb : G.Adj b y} {q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (hpW : ∀ v ∈ p.support, v ∉ W)
    (hqW : ∀ v ∈ q.support, v ∈ W) (hne : s(a, x) ≠ s(b, y)) :
    (closeWalk p ha hb q).IsCycle := by
  apply (Walk.cons_isCycle_iff _ _).mpr
  constructor
  · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append']
    refine ⟨hq.support_nodup, hp.reverse.support_nodup, List.disjoint_left.mpr ?_⟩
    intro v hv hv'
    exact hpW v (by simpa only [Walk.support_reverse, List.mem_reverse] using hv') (hqW v hv)
  · change s(a, x) ∉ (q.append (Walk.cons hb.symm p.reverse)).edgeSet
    simp only [Walk.edgeSet_append, Walk.edgeSet_cons, Walk.edgeSet_reverse, Set.mem_union,
      Set.mem_insert_iff, show s(y, b) = s(b, y) from Sym2.eq_swap]
    rintro (hr | hs | hp')
    · exact hpW a p.start_mem_support (walk_edge_ends hqW hr).1
    · exact hne hs
    · exact hpW x (p.snd_mem_support_of_mem_edges hp') (hqW x q.start_mem_support)

private theorem reachable_of_walk {H : SimpleGraph V} {Q : SimpleGraph I}
    {cluster : V → I} (h : ∀ ⦃v w⦄, H.Adj v w → Q.Reachable (cluster v) (cluster w))
    {x y : V} (p : H.Walk x y) : Q.Reachable (cluster x) (cluster y) := by
  induction p with
  | nil => exact .rfl
  | cons hadj _ ih => exact (h hadj).trans ih

private theorem cyclePiece_walkGraph {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) : CyclePiece (walkGraph p) := by
  have h (e : Sym2 V) (he : e ∈ p.edges) : e ∈ (walkGraph p).edgeSet := by
    rw [edgeSet_walkGraph]
    exact he
  exact ⟨v, p.transfer _ h, hp.transfer h, (Walk.edgeSet_transfer _ _).trans (edgeSet_walkGraph p).symm⟩

/-- Each indexed piece is the closure of one body path. The auxiliary
edge graphs record just the actually used routes and spokes. -/
structure BodyClosure (G H S : SimpleGraph V) (W : Finset V) (n : ℕ) where
  count : ℕ
  paths : Fin count → Paths.Piece H
  pieces : Fin count → SimpleGraph V
  routes : SimpleGraph V
  spokes : SimpleGraph V
  count_le : count ≤ n
  body_partition : ∀ e ∈ H.edgeSet, ∃! j, e ∈ (paths j).walk.edgeSet
  extends_path : ∀ j, (paths j).walk.edgeSet ⊆ (pieces j).edgeSet
  cycles : ∀ j, CyclePiece (pieces j)
  routes_le : routes ≤ DFS.restrict G W
  spokes_le : spokes ≤ S
  partition : EdgePartition (H ⊔ spokes ⊔ routes) pieces

variable [DecidableEq V]

/-- Close the body outside one pool into at most `s.card` simple cycles.
Each body path is extended with two distinct assigned spokes and one
path in the pool; each of the three edge categories is used disjointly. -/
theorem exists_body_closure {G H : SimpleGraph V} {s W : Finset V} {cluster : V → I}
    {Q : SimpleGraph I} {K : Finset I} {rank : V → V → ℕ} {dest : V → Bool → V}
    {R M B A T F : ℕ} (hc : LocalCertificate G s cluster W rank R M)
    (hq : QuotientCertificate G s cluster Q K W B) (hbudget : Budget s.card K.card R M B A T F)
    (hBody : On H (s \ W)) (hHG : H ≤ G) (hBS : Disjoint H (spokeGraph (s \ W) dest))
    (hcomp : ∀ ⦃v w⦄, H.Adj v w → Q.Reachable (cluster v) (cluster w))
    (hs : IsSpokes G s cluster W dest A) :
    Nonempty (BodyClosure G H (spokeGraph (s \ W) dest) W s.card) := by
  classical
  obtain ⟨k, P, hk, hpW, hpE, hpEnds⟩ := exists_supported_paths hBody
  obtain ⟨slot, hslot⟩ := exists_endpoint_slots P hpEnds
  let S := spokeGraph (s \ W) dest
  let ep (t : Fin k × Bool) := (P t.1).endpoint t.2
  let c (t : Fin k × Bool) := dest (ep t) (slot t)
  let E (t : Fin k × Bool) : Sym2 V := s(ep t, c t)
  let x (j : Fin k) := c (j, false)
  let y (j : Fin k) := c (j, true)
  have hep (t : Fin k × Bool) : ep t ∈ s \ W := by
    rcases t with ⟨j, b⟩
    cases b
    · exact hpW j _ (P j).walk.start_mem_support
    · exact hpW j _ (P j).walk.end_mem_support
  have hc' (t : Fin k × Bool) : c t ∈ W ∧ cluster (c t) = cluster (ep t) :=
    mem_core.mp (hs.in_core _ (hep t) (slot t))
  have hE (t : Fin k × Bool) : E t ∈ S.edgeSet := hs.spoke_adj (hep t) (slot t)
  have hEinj : Function.Injective E := fun t u he ↦
    let h := hs.edge_inj (hep t) (hep u) he
    hslot (Prod.ext h.1 h.2)
  have hEnds (j : Fin k) : x j ∈ W ∧ y j ∈ W ∧ Q.Reachable (cluster (x j)) (cluster (y j)) := by
    refine ⟨(hc' (j, false)).1, (hc' (j, true)).1, ?_⟩
    rw [(hc' (j, false)).2, (hc' (j, true)).2]
    exact reachable_of_walk hcomp (P j).walk
  have hLoad (v : V) : endpointLoad Finset.univ x y v ≤ A :=
    (endpointLoad_slots_le_spokeLoad (dest := dest) hep hslot v).trans (hs.load v)
  obtain ⟨q, hq'⟩ := exists_pool_linkage hc hq hbudget x y
    ((Fintype.card_fin k).le.trans (hk.trans (Finset.card_le_card Finset.sdiff_subset))) hEnds hLoad
  let U := usedGraph Finset.univ q
  let S' := SimpleGraph.fromEdgeSet (Set.range E)
  have hU : U ≤ DFS.restrict G W := by
    have hUon : On U W := usedGraph_on fun j _ v hv ↦ hq'.support_subset j v (List.mem_toFinset.mp hv)
    exact fun _ _ hu ↦ ⟨usedGraph_le Finset.univ q hu, hUon hu⟩
  have hSE (e : Sym2 V) : e ∈ S'.edgeSet ↔ ∃ t, E t = e := by
    change e ∈ (SimpleGraph.fromEdgeSet (Set.range E)).edgeSet ↔ _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨fun he ↦ he.1, ?_⟩
    rintro ⟨t, rfl⟩
    exact ⟨⟨t, rfl⟩, S.not_isDiag_of_mem_edgeSet (hE t)⟩
  have hS' : S' ≤ S := by
    rw [← edgeSet_subset_edgeSet]
    intro e he
    obtain ⟨t, rfl⟩ := (hSE e).mp he
    exact hE t
  have hsp (t : Fin k × Bool) : G.Adj (ep t) (c t) := hs.adj _ (hep t) (slot t)
  have hstart (j : Fin k) : G.Adj (P j).start (x j) := hsp (j, false)
  have hfinish (j : Fin k) : G.Adj (P j).finish (y j) := hsp (j, true)
  let p (j : Fin k) := closeWalk ((P j).walk.mapLe hHG) (hstart j) (hfinish j) (q j)
  have hp (j : Fin k) : (p j).IsCycle := by
    have hout : ∀ v ∈ ((P j).walk.mapLe hHG).support, v ∉ W := by
      intro v hv
      rw [Walk.support_mapLe_eq_support] at hv
      exact (Finset.mem_sdiff.mp (hpW j v hv)).2
    have hne : E (j, false) ≠ E (j, true) := fun h ↦
      Bool.false_ne_true (congrArg Prod.snd (hEinj h))
    exact closeWalk_isCycle ((P j).simple.mapLe hHG) (hq'.isPath j) hout (hq'.support_subset j) hne
  let D (j : Fin k) := walkGraph (p j)
  have hmem (j : Fin k) (e : Sym2 V) : e ∈ (D j).edgeSet ↔
      e ∈ (P j).walk.edgeSet ∨ e ∈ (q j).edgeSet ∨ ∃ b, E (j, b) = e := by
    change e ∈ (walkGraph (p j)).edgeSet ↔ _
    rw [edgeSet_walkGraph]
    refine (closeWalk_mem ((P j).walk.mapLe hHG) (hstart j) (hfinish j) (q j) e).trans ?_
    rw [Walk.edgeSet_mapLe_eq_edgeSet, Bool.exists_bool]
    change _ ∨ _ ∨ e = E (j, false) ∨ e = E (j, true) ↔ _
    simp only [eq_comm (a := e)]
  have hBU : Disjoint H.edgeSet U.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he heU
    obtain ⟨⟨v, w⟩, rfl⟩ := e.exists_rep
    exact (Finset.mem_sdiff.mp (hBody (H.mem_edgeSet.mp he)).1).2 (hU (U.mem_edgeSet.mp heU)).2.1
  have hSU : Disjoint S.edgeSet U.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he heU
    obtain ⟨⟨v, w⟩, rfl⟩ := e.exists_rep
    obtain ⟨_, hv, hw⟩ := hU (U.mem_edgeSet.mp heU)
    exact hs.not_adj_internal (Or.inl (fun _ h ↦ h)) hv hw (S.mem_edgeSet.mp he)
  have hBS' : Disjoint H.edgeSet S.edgeSet := SimpleGraph.disjoint_edgeSet.mpr hBS
  have hQedge (j : Fin k) : (q j).edgeSet ⊆ U.edgeSet :=
    fun _ he ↦ mem_edgeSet_usedGraph.mpr ⟨j, Finset.mem_univ _, he⟩
  refine ⟨⟨k, P, D, U, S', hk.trans (Finset.card_le_card Finset.sdiff_subset), hpE,
    fun j e he ↦ (hmem j e).mpr (Or.inl he), fun j ↦ cyclePiece_walkGraph (hp j), hU, hS', ⟨?_, ?_⟩⟩⟩
  · intro e
    simp only [edgeSet_sup, Set.mem_union]
    constructor
    · rintro ((he | he) | he)
      · obtain ⟨j, hj, _⟩ := hpE e he
        exact ⟨j, (hmem j e).mpr (Or.inl hj)⟩
      · obtain ⟨⟨j, b⟩, hj⟩ := (hSE e).mp he
        exact ⟨j, (hmem j e).mpr (Or.inr (Or.inr ⟨b, hj⟩))⟩
      · obtain ⟨j, _, hj⟩ := mem_edgeSet_usedGraph.mp he
        exact ⟨j, (hmem j e).mpr (Or.inr (Or.inl hj))⟩
    · rintro ⟨j, hj⟩
      rcases (hmem j e).mp hj with he | he | he
      · exact Or.inl (Or.inl ((P j).walk.edges_subset_edgeSet he))
      · exact Or.inr (hQedge j he)
      · obtain ⟨b, hb⟩ := he
        exact Or.inl (Or.inr ((hSE e).mpr ⟨(j, b), hb⟩))
  · intro j l hjl
    apply Set.disjoint_left.mpr
    intro e hej hel
    rcases (hmem j e).mp hej with he | he | ⟨b, hb⟩
      <;> rcases (hmem l e).mp hel with he' | he' | ⟨d, hd⟩
    · exact hjl ((hpE e ((P j).walk.edges_subset_edgeSet he)).unique he he')
    · exact Set.disjoint_left.mp hBU ((P j).walk.edges_subset_edgeSet he) (hQedge l he')
    · exact Set.disjoint_left.mp hBS' ((P j).walk.edges_subset_edgeSet he) (hd ▸ hE (l, d))
    · exact Set.disjoint_left.mp hBU ((P l).walk.edges_subset_edgeSet he') (hQedge j he)
    · exact Set.disjoint_left.mp (hq'.edge_disjoint hjl) he he'
    · exact Set.disjoint_left.mp hSU (hd ▸ hE (l, d)) (hQedge j he)
    · exact Set.disjoint_left.mp hBS' ((P l).walk.edges_subset_edgeSet he') (hb ▸ hE (j, b))
    · exact Set.disjoint_left.mp hSU (hb ▸ hE (j, b)) (hQedge l he')
    · exact hjl (congrArg Prod.fst (hEinj (hb.trans hd.symm)))

end Erdos184.PoolClose
