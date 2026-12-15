import Submission.LiftCycles
import Submission.RoutingLoads

/-!
# Lifting a packed contraction

`Contraction.plan` chooses the pieces of a `Packed` witness and exposes one `Plan.Request`
per cycle through the center. `Plan.endpointEdge` assigns its two endpoint slots injectively
to original crossing edges. `Plan.lift` preserves the packing bound after adding exactly the
edges of the chosen connectors. Only simplicity, locality, and edge-disjointness of the
connectors are needed; paths belonging to different requests may meet at vertices.
-/

namespace Erdos184.Lift

open SimpleGraph

universe u
variable {V : Type u} {F H : SimpleGraph V} {A : Finset V} {w : V} {k : ℝ}

/-- Express the crossing-edge count in the cut-density library's notation. -/
theorem edgeCount_crossGraph_eq_crossEdges [DecidableEq V] {S : Finset V} (hF : On F S) :
    edgeCount (crossGraph F A) = CutDense.crossEdges F A (S \ A) := by
  classical
  let E (a : V) := ((S \ A).filter (F.Adj a)).image (fun x ↦ s(a, x))
  have hmem {e : Sym2 V} {a : V} : e ∈ E a ↔ ∃ b, b ∈ S ∧ b ∉ A ∧ F.Adj a b ∧ s(a, b) = e := by
    simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff, and_assoc]
  have hE : (crossGraph F A).edgeSet = ↑(A.biUnion E) := by
    ext e
    refine e.inductionOn fun x y ↦ ?_
    simp only [mem_edgeSet, crossGraph_adj, Finset.mem_coe, Finset.mem_biUnion, hmem]
    constructor
    · rintro ⟨hxy, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
      · exact ⟨x, hx, y, (hF hxy).2, hy, hxy, rfl⟩
      · exact ⟨y, hy, x, (hF hxy).1, hx, hxy.symm, Sym2.eq_swap⟩
    · rintro ⟨a, ha, b, _, hb, hab, he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab, Or.inl ⟨ha, hb⟩⟩
      · exact ⟨hab.symm, Or.inr ⟨ha, hb⟩⟩
  have hd : (A : Set V).PairwiseDisjoint E := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨x, _, hx, _, hxe⟩ := hmem.mp he
    obtain ⟨y, _, hy, _, hye⟩ := hmem.mp he'
    rcases Sym2.eq_iff.mp (hxe.trans hye.symm) with ⟨h, _⟩ | ⟨h, _⟩
    · exact hab h
    · exact hy (h ▸ ha)
  rw [edgeCount, hE, Set.ncard_coe_finset, Finset.card_biUnion hd, CutDense.crossEdges]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.card_image_of_injective _ (fun _ _ he ↦ Sym2.congr_right.mp he)

/-- A selected packing of the contraction, to be lifted one piece at a time. -/
structure Plan (F : SimpleGraph V) (A : Finset V) (w : V) (k : ℝ) where
  contraction : Contraction F A w
  pieces : Finset (SimpleGraph V)
  partition : EdgePartition (contract F A w) (fun i : ↥pieces ↦ (i : SimpleGraph V))
  goodPiece : ∀ i : ↥pieces, GoodPiece (i : SimpleGraph V)
  card_le : (pieces.card : ℝ) ≤ k

/-- Extract finite lifting data from a `Packed` proof. -/
noncomputable def Contraction.plan (c : Contraction F A w) (h : Packed (contract F A w) k) :
    Plan F A w k := Classical.choice <| by
  obtain ⟨D, hsup, hd, hg, hcard⟩ := h
  refine ⟨⟨c, D, ⟨?_, ?_⟩, fun i ↦ hg i i.property, hcard⟩⟩
  · intro e
    rw [← hsup, mem_edgeSet_sup_finset]
    exact ⟨fun ⟨G, hG, he⟩ ↦ ⟨⟨G, hG⟩, he⟩, fun ⟨i, he⟩ ↦ ⟨i, i.property, he⟩⟩
  · intro i j hij
    exact hd i.property j.property (fun h ↦ hij (Subtype.ext h))

namespace Plan

variable (p : Plan F A w k)

open Classical in
/-- Exactly the packed pieces which are cycles through the contraction center. -/
noncomputable def requestPieces : Finset (SimpleGraph V) := p.pieces.filter (NeedsRoute w)

@[simp] theorem mem_requestPieces {D : SimpleGraph V} :
    D ∈ p.requestPieces ↔ D ∈ p.pieces ∧ NeedsRoute w D := by
  classical
  exact Finset.mem_filter

/-- The finite request type. Distinct cycles remain distinct requests even when their
endpoint pairs are the same. -/
abbrev Request := ↥p.requestPieces

/-- The original index of a request's piece. -/
def pieceIndex (i : p.Request) : ↥p.pieces := ⟨i, (p.mem_requestPieces.mp i.property).1⟩

/-- The request associated to a packed piece which is a cycle through the center. -/
def requestOf (i : ↥p.pieces) (hi : NeedsRoute w (i : SimpleGraph V)) : p.Request :=
  ⟨i, p.mem_requestPieces.mpr ⟨i.property, hi⟩⟩

/-- The open preimage of the requested cycle. -/
noncomputable def openedCycle (i : p.Request) : OpenedCycle F A (pullPiece F A w i) :=
  Classical.choice (p.contraction.exists_openedCycle (p.partition.le (p.pieceIndex i))
    (p.mem_requestPieces.mp i.property).2)

/-- A connector goes from the end of the opened cycle back to its start. -/
noncomputable def src (i : p.Request) : V := (p.openedCycle i).finish

/-- The start of the opened cycle is the destination of the connector. -/
noncomputable def dst (i : p.Request) : V := (p.openedCycle i).start

theorem ends_mem (i : p.Request) : p.src i ∈ A ∧ p.dst i ∈ A :=
  ⟨(p.openedCycle i).finish_mem, (p.openedCycle i).start_mem⟩

/-- Slot `false` is the source and slot `true` is the destination. -/
noncomputable def endpoint (z : p.Request × Bool) : V := if z.2 then p.dst z.1 else p.src z.1

@[simp] theorem endpoint_false (i : p.Request) : p.endpoint (i, false) = p.src i := rfl

@[simp] theorem endpoint_true (i : p.Request) : p.endpoint (i, true) = p.dst i := rfl

/-- The outside endpoint of the crossing edge that gave rise to a request slot. -/
noncomputable def outerEndpoint (z : p.Request × Bool) : V :=
  if z.2 then (p.openedCycle z.1).entry else (p.openedCycle z.1).exit

theorem endpoint_mem (z : p.Request × Bool) : p.endpoint z ∈ A := by
  obtain ⟨i, b⟩ := z
  cases b
  · exact (p.ends_mem i).1
  · exact (p.ends_mem i).2

theorem outerEndpoint_notMem (z : p.Request × Bool) : p.outerEndpoint z ∉ A := by
  obtain ⟨i, b⟩ := z
  cases b
  · exact (p.openedCycle i).exit_notMem
  · exact (p.openedCycle i).entry_notMem

theorem endpoint_adj (z : p.Request × Bool) : F.Adj (p.endpoint z) (p.outerEndpoint z) := by
  obtain ⟨i, b⟩ := z
  cases b
  · exact (p.openedCycle i).last
  · exact (p.openedCycle i).first

/-- The unique original edge inducing the given endpoint slot. -/
noncomputable def endpointEdge (z : p.Request × Bool) : Sym2 V := s(p.endpoint z, p.outerEndpoint z)

theorem endpointEdge_mem_crossGraph (z : p.Request × Bool) :
    p.endpointEdge z ∈ (crossGraph F A).edgeSet :=
  ⟨p.endpoint_adj z, Or.inl ⟨p.endpoint_mem z, p.outerEndpoint_notMem z⟩⟩

theorem endpointEdge_mem_pullPiece (z : p.Request × Bool) :
    p.endpointEdge z ∈ (pullPiece F A w (z.1 : SimpleGraph V)).edgeSet := by
  obtain ⟨i, b⟩ := z
  cases b
  · exact (p.openedCycle i).last_mem_edgeSet
  · exact (p.openedCycle i).first_mem_edgeSet

theorem endpointEdge_map (z : p.Request × Bool) :
    (p.endpointEdge z).map (collapse A w) = s(w, p.outerEndpoint z) := by
  simp only [endpointEdge, Sym2.map_mk, collapse_of_mem (p.endpoint_mem z),
    collapse_of_notMem (p.outerEndpoint_notMem z)]

theorem centerEdge_mem_piece (z : p.Request × Bool) :
    s(w, p.outerEndpoint z) ∈ (z.1 : SimpleGraph V).edgeSet := by
  rw [← p.endpointEdge_map z]
  exact (mem_edgeSet_pullPiece.mp (p.endpointEdge_mem_pullPiece z)).2

/-- The two selected edges are exactly the edges of the packed cycle incident to `w`. -/
theorem incidenceSet_center_eq (i : p.Request) :
    (i : SimpleGraph V).incidenceSet w =
      {s(w, p.outerEndpoint (i, false)), s(w, p.outerEndpoint (i, true))} := by
  let o := p.openedCycle i
  have hD : (i : SimpleGraph V) ≤ contract F A w := p.partition.le (p.pieceIndex i)
  have hE : (i : SimpleGraph V).edgeSet = insert s(w, o.entry)
      (insert s(o.exit, w) (Sym2.map (collapse A w) '' o.middle.edgeSet)) := by
    rw [← p.contraction.image_edgeSet_pullPiece hD, ← o.edgeSet_eq, Walk.edgeSet_cons,
      Walk.edgeSet_concat, Set.image_insert_eq, Set.image_insert_eq, Sym2.map_mk, Sym2.map_mk,
      collapse_of_mem o.start_mem, collapse_of_mem o.finish_mem, collapse_of_notMem o.entry_notMem,
      collapse_of_notMem o.exit_notMem]
  ext e
  change (e ∈ (i : SimpleGraph V).edgeSet ∧ w ∈ e) ↔
    e = s(w, p.outerEndpoint (i, false)) ∨ e = s(w, p.outerEndpoint (i, true))
  constructor
  · rintro ⟨he, hw⟩
    rw [hE] at he
    simp only [Set.mem_insert_iff, Set.mem_image] at he
    rcases he with he | he | ⟨f, hf, rfl⟩
    · exact Or.inr he
    · exact Or.inl (he.trans Sym2.eq_swap)
    · induction f using Sym2.inductionOn with
      | _ a b =>
        have ha := o.outside (o.middle.fst_mem_support_of_mem_edges hf)
        have hb := o.outside (o.middle.snd_mem_support_of_mem_edges hf)
        rw [Sym2.map_mk, collapse_of_notMem ha, collapse_of_notMem hb, Sym2.mem_iff] at hw
        exact (hw.elim (fun h ↦ ha (h ▸ p.contraction.center_mem))
          (fun h ↦ hb (h ▸ p.contraction.center_mem))).elim
  · rintro (rfl | rfl)
    · exact ⟨p.centerEdge_mem_piece (i, false), Sym2.mem_mk_left _ _⟩
    · exact ⟨p.centerEdge_mem_piece (i, true), Sym2.mem_mk_left _ _⟩

/-- Both slots, even of a coincident-endpoint request, use distinct original edges. -/
theorem endpointEdge_injective : Function.Injective p.endpointEdge := by
  rintro ⟨i, b⟩ ⟨j, d⟩ h
  have hij : i = j := by
    by_contra hn
    have hn' : p.pieceIndex i ≠ p.pieceIndex j := fun he ↦
      hn (Subtype.ext (congrArg (fun l : ↥p.pieces ↦ (l : SimpleGraph V)) he))
    have hi := (mem_edgeSet_pullPiece.mp (p.endpointEdge_mem_pullPiece (i, b))).2
    have hj := (mem_edgeSet_pullPiece.mp (p.endpointEdge_mem_pullPiece (j, d))).2
    rw [h] at hi
    exact Set.disjoint_left.mp (p.partition.disjoint hn') hi hj
  subst j
  cases b <;> cases d
  · rfl
  · exact ((p.openedCycle i).first_ne_last h.symm).elim
  · exact ((p.openedCycle i).first_ne_last h).elim
  · rfl

private theorem goodPiece_finite_edgeSet {D : SimpleGraph V} (hg : GoodPiece D) : D.edgeSet.Finite := by
  rcases hg with h | ⟨_, q, _, he⟩
  · obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h
    rw [he]
    exact Set.finite_singleton e
  · rw [← he]
    exact q.edges.finite_toSet

include p in
/-- A packing of the contraction implies finiteness of the original edge set, even on an
infinite ambient vertex type. -/
theorem finite_edgeSet : F.edgeSet.Finite := by
  have hR : (contract F A w).edgeSet.Finite := by
    have hE : (contract F A w).edgeSet = ⋃ i : ↥p.pieces, (i : SimpleGraph V).edgeSet := by
      ext e
      simpa only [Set.mem_iUnion] using p.partition.cover e
    rw [hE]
    exact Set.finite_iUnion fun i ↦ goodPiece_finite_edgeSet (p.goodPiece i)
  rw [p.contraction.edgeSet_contract] at hR
  exact hR.of_finite_image p.contraction.edge_injOn

/-- In fact each request accounts for two distinct original crossing edges. -/
theorem two_mul_card_request_le_edgeCount :
    2 * Fintype.card p.Request ≤ edgeCount (crossGraph F A) := by
  have hfin := p.finite_edgeSet.subset (edgeSet_subset_edgeSet.mpr (crossGraph_le F A))
  let _ : Fintype (crossGraph F A).edgeSet := hfin.fintype
  have hc := Fintype.card_le_of_injective
    (fun z ↦ (⟨p.endpointEdge z, p.endpointEdge_mem_crossGraph z⟩ : (crossGraph F A).edgeSet))
    (fun _ _ h ↦ p.endpointEdge_injective (congrArg Subtype.val h))
  simpa only [Fintype.card_prod, Fintype.card_bool, mul_comm _ 2, edgeCount,
    Set.ncard_eq_toFinset_card', Set.toFinset_card] using hc

theorem card_request_le_edgeCount : Fintype.card p.Request ≤ edgeCount (crossGraph F A) := by
  have h := p.two_mul_card_request_le_edgeCount
  omega

/-- One may count against the whole cut of an independent superset, such as `W` when
`A = W \ ports`. -/
theorem two_mul_card_request_le_edgeCount_of_subset {W : Finset V} (hAW : A ⊆ W)
    (hind : ∀ ⦃a b⦄, a ∈ W → b ∈ W → ¬ F.Adj a b) :
    2 * Fintype.card p.Request ≤ edgeCount (crossGraph F W) :=
  p.two_mul_card_request_le_edgeCount.trans
    (Set.ncard_le_ncard (edgeSet_subset_edgeSet.mpr (crossGraph_le_of_subset hAW hind))
      (p.finite_edgeSet.subset (edgeSet_subset_edgeSet.mpr (crossGraph_le F W))))

/-- The request count bound in `CutDense.crossEdges` notation. -/
theorem two_mul_card_request_le_crossEdges [DecidableEq V] {S : Finset V} (hF : On F S) :
    2 * Fintype.card p.Request ≤ CutDense.crossEdges F A (S \ A) := by
  rw [← edgeCount_crossGraph_eq_crossEdges hF]
  exact p.two_mul_card_request_le_edgeCount

/-- The routing library's endpoint load counts precisely the endpoint slots at `v`. -/
theorem endpointLoad_eq_card [DecidableEq V] (v : V) :
    Routing.endpointLoad Finset.univ p.src p.dst v =
      Fintype.card {z : p.Request × Bool // p.endpoint z = v} := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Routing.endpointLoad, Fintype.sum_bool, endpoint_false, endpoint_true, add_comm, eq_comm (a := v)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : p.src i = v <;> by_cases hy : p.dst i = v <;> simp [hx, hy]

/-- For a fixed vertex, distinct request slots there give distinct original neighbors. -/
noncomputable def endpointSlotEmbedding (v : V) :
    {z : p.Request × Bool // p.endpoint z = v} ↪ F.neighborSet v where
  toFun z := ⟨p.outerEndpoint z.val,
    (congrArg (fun x ↦ F.Adj x (p.outerEndpoint z.val)) z.property).mp (p.endpoint_adj z.val)⟩
  inj' := by
    intro a b hab
    apply Subtype.ext
    apply p.endpointEdge_injective
    change s(p.endpoint a.val, p.outerEndpoint a.val) = s(p.endpoint b.val, p.outerEndpoint b.val)
    rw [a.property, b.property, show p.outerEndpoint a.val = p.outerEndpoint b.val from congrArg Subtype.val hab]

/-- Endpoint multiplicity is at most the degree in the original graph, counting both
slots when one request has equal endpoints. -/
theorem endpointLoad_le_degree [DecidableEq V] (v : V) [Fintype (F.neighborSet v)] :
    Routing.endpointLoad Finset.univ p.src p.dst v ≤ F.degree v := by
  classical
  rw [p.endpointLoad_eq_card, ← F.card_neighborSet_eq_degree v]
  exact Fintype.card_le_of_injective _ (p.endpointSlotEmbedding v).injective

/-- The same budget for a finitely supported original graph, using `CutDense.degreeIn`. -/
theorem endpointLoad_le_degreeIn [DecidableEq V] {S : Finset V} (hF : On F S) (v : V) :
    Routing.endpointLoad Finset.univ p.src p.dst v ≤ CutDense.degreeIn F S v := by
  classical
  let t := S.filter (F.Adj v)
  let f (z : {z : p.Request × Bool // p.endpoint z = v}) : ↥t :=
    let e := p.endpointSlotEmbedding v z
    ⟨e.val, Finset.mem_filter.mpr ⟨(hF e.property).2, e.property⟩⟩
  have hf : Function.Injective f := fun _ _ h ↦ (p.endpointSlotEmbedding v).injective
    (Subtype.ext (congrArg (fun a : ↥t ↦ (a : V)) h))
  rw [p.endpointLoad_eq_card]
  exact (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_coe t)

/-- Union of exactly the connector edges, in the format used by `Routing`. -/
noncomputable abbrev usedConnectors (P : ∀ i : p.Request, H.Walk (p.src i) (p.dst i)) : SimpleGraph V :=
  Routing.usedGraph Finset.univ P

open Classical in
/-- The connector of one piece, or the empty graph if it has no request. -/
noncomputable def connectorPiece (P : ∀ i : p.Request, H.Walk (p.src i) (p.dst i)) (i : ↥p.pieces) :
    SimpleGraph V :=
  if h : NeedsRoute w (i : SimpleGraph V) then walkGraph (P (p.requestOf i h)) else ⊥

theorem mem_edgeSet_connectorPiece (P : ∀ i : p.Request, H.Walk (p.src i) (p.dst i))
    (i : ↥p.pieces) {e : Sym2 V} :
    e ∈ (p.connectorPiece P i).edgeSet ↔
      ∃ j : p.Request, (j : SimpleGraph V) = (i : SimpleGraph V) ∧ e ∈ (P j).edgeSet := by
  by_cases hi : NeedsRoute w (i : SimpleGraph V)
  · rw [connectorPiece, dif_pos hi, edgeSet_walkGraph]
    refine ⟨fun he ↦ ⟨p.requestOf i hi, rfl, he⟩, ?_⟩
    rintro ⟨j, hj, he⟩
    have h : j = p.requestOf i hi := Subtype.ext hj
    exact h ▸ he
  · rw [connectorPiece, dif_neg hi, edgeSet_bot]
    refine ⟨False.elim, ?_⟩
    rintro ⟨j, hj, _⟩
    exact hi (hj ▸ (p.mem_requestPieces.mp j.property).2)

/-- The lifted piece uses precisely its original edge representatives and its own connector. -/
noncomputable def liftedPiece (P : ∀ i : p.Request, H.Walk (p.src i) (p.dst i)) (i : ↥p.pieces) :
    SimpleGraph V :=
  pullPiece F A w (i : SimpleGraph V) ⊔ p.connectorPiece P i

/-- If the connectors are local and edge-disjoint, the lifted pieces partition the original
edges and the connector edges. Locality alone separates these two edge sets. -/
theorem liftedPartition [DecidableEq V] (P : ∀ i : p.Request, H.Walk (p.src i) (p.dst i))
    (hsupport : ∀ i, (P i).support.toFinset ⊆ A)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet) :
    EdgePartition (F ⊔ p.usedConnectors P) (p.liftedPiece P) := by
  have hB := p.contraction.pullPartition p.partition
  have hC (e : Sym2 V) : e ∈ (p.usedConnectors P).edgeSet ↔ ∃ i, e ∈ (p.connectorPiece P i).edgeSet := by
    simp only [usedConnectors, Routing.mem_edgeSet_usedGraph, Finset.mem_univ, true_and,
      mem_edgeSet_connectorPiece]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨p.pieceIndex j, j, rfl, hj⟩, fun ⟨_, j, _, hj⟩ ↦ ⟨j, hj⟩⟩
  have hsep : Disjoint F.edgeSet (p.usedConnectors P).edgeSet := disjoint_edgeSet.mpr
    (p.contraction.disjoint_of_on (Routing.usedGraph_on (fun i _ ↦ hsupport i)))
  refine ⟨fun e ↦ ?_, ?_⟩
  · simp only [liftedPiece, edgeSet_sup, Set.mem_union, hB.cover, hC, exists_or]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro e hi hj
    simp only [liftedPiece, edgeSet_sup, Set.mem_union] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Set.disjoint_left.mp (hB.disjoint hij) hi hj
    · exact Set.disjoint_left.mp hsep (mem_edgeSet_pullPiece.mp hi).1 ((hC e).mpr ⟨j, hj⟩)
    · exact Set.disjoint_left.mp hsep (mem_edgeSet_pullPiece.mp hj).1 ((hC e).mpr ⟨i, hi⟩)
    · obtain ⟨i', hii', hi⟩ := (p.mem_edgeSet_connectorPiece P i).mp hi
      obtain ⟨j', hjj', hj⟩ := (p.mem_edgeSet_connectorPiece P j).mp hj
      have hne : i' ≠ j' := fun he ↦ hij (Subtype.ext (hii'.symm.trans (he ▸ hjj')))
      exact Set.disjoint_left.mp (hdisjoint hne) hi hj

/-- Each lifted piece is still a singleton or simple cycle. -/
theorem liftedPiece_good [DecidableEq V] (P : ∀ i : p.Request, H.Walk (p.src i) (p.dst i))
    (hpath : ∀ i, (P i).IsPath) (hsupport : ∀ i, (P i).support.toFinset ⊆ A) (i : ↥p.pieces) :
    GoodPiece (p.liftedPiece P i) := by
  by_cases hi : NeedsRoute w (i : SimpleGraph V)
  · let j := p.requestOf i hi
    rw [liftedPiece, connectorPiece, dif_pos hi]
    exact (p.openedCycle j).goodPiece_close (P j) (hpath j)
      (fun {_} hz ↦ hsupport j (List.mem_toFinset.mpr hz))
  · rw [liftedPiece, connectorPiece, dif_neg hi, sup_bot_eq]
    exact p.contraction.goodPiece_pullPiece_of_not_needsRoute (p.partition.le i) (p.goodPiece i) hi

/-- Lift the packing with the same real bound `k`. The host needs no separate disjointness
assumption: the used connector edges are internal to `A`, while the original graph has none. -/
theorem lift [DecidableEq V] (P : ∀ i : p.Request, H.Walk (p.src i) (p.dst i))
    (hpath : ∀ i, (P i).IsPath) (hsupport : ∀ i, (P i).support.toFinset ⊆ A)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet) :
    Packed (F ⊔ p.usedConnectors P) k := by
  apply (Packed.of_indexed (p.liftedPartition P hsupport hdisjoint)
    (p.liftedPiece_good P hpath hsupport)).mono
  simpa only [Fintype.card_coe] using p.card_le

/-- List-support variant of `Plan.lift`, with no decidable-equality assumption on `V`. -/
theorem lift_of_list_support (P : ∀ i : p.Request, H.Walk (p.src i) (p.dst i))
    (hpath : ∀ i, (P i).IsPath) (hsupport : ∀ i ⦃v⦄, v ∈ (P i).support → v ∈ A)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet) :
    Packed (F ⊔ p.usedConnectors P) k := by
  classical
  exact p.lift P hpath (fun i _ hv ↦ hsupport i (List.mem_toFinset.mp hv)) hdisjoint

end Plan
end Erdos184.Lift
