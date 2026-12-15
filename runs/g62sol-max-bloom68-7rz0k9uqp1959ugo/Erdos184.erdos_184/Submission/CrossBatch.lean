import Submission.CrossBatchPlan
import Submission.CrossBatchStitch

/-! # Crossing-edge batching with supplied connectors

The combinatorial plan pairs crossing edges, batches the pairs, and exposes indexed routing
requests and their budgets. Given simple local routes which are vertex-disjoint in each
batch and edge-disjoint globally, each batch is one simple cycle. The packed part uses
exactly the paired edges and the supplied connectors; `Plan.residual` is unchanged by routing.

Use `CrossBatch.plan` to choose the plan. Its routing inputs are `Plan.src`, `Plan.dst`,
and `Plan.forbidden`, with equality of `Plan.batch` as the incompatibility relation.
Apply `Plan.validRoutes_of_finset` to supplied routes and then `Plan.pack_crossing` to
obtain the packing and its disjoint residual.
-/

namespace Erdos184.CrossBatch

open SimpleGraph

universe u
variable {V : Type u} {F H : SimpleGraph V} {S A W : Finset V} {b : ℕ}

namespace Plan

variable (p : Plan F A W b)
variable (q : ∀ i : p.Request, H.Walk (p.src i) (p.dst i))

/-- Conditions on the supplied routes. The locality on `A` separates all their used edges
from `F`; disjoint supports within a batch entail avoidance of the other batch endpoints. -/
structure ValidRoutes : Prop where
  isPath : ∀ i, (q i).IsPath
  support_subset : ∀ i ⦃v⦄, v ∈ (q i).support → v ∈ A
  sameBatch_disjoint : ∀ ⦃i j⦄, i ≠ j → p.batch i = p.batch j → (q i).support.Disjoint (q j).support
  edge_disjoint : Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet

/-- Form `ValidRoutes` using the finite support sets used by the routing library. -/
theorem validRoutes_of_finset [DecidableEq V] (hpath : ∀ i, (q i).IsPath)
    (hsupport : ∀ i, (q i).support.toFinset ⊆ A)
    (hbatch : ∀ ⦃i j⦄, i ≠ j → p.batch i = p.batch j →
      Disjoint (q i).support.toFinset (q j).support.toFinset)
    (hedge : Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet) : p.ValidRoutes q := by
  refine ⟨hpath, fun i {_} hv ↦ hsupport i (List.mem_toFinset.mpr hv), ?_, hedge⟩
  intro _ _ hne hb
  exact List.disjoint_left.mpr fun _ hx hy ↦
    Finset.disjoint_left.mp (hbatch hne hb) (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)

/-- The union of exactly the used connector edges; unused host edges are not included. -/
noncomputable def usedConnectors : SimpleGraph V := Routing.usedGraph Finset.univ q

@[simp] theorem mem_edgeSet_usedConnectors {e : Sym2 V} :
    e ∈ (p.usedConnectors q).edgeSet ↔ ∃ i, e ∈ (q i).edgeSet := by
  simp [usedConnectors]

theorem usedConnectors_le : p.usedConnectors q ≤ H := Routing.usedGraph_le _ _

namespace ValidRoutes

variable {p q} (h : p.ValidRoutes q)
include h

theorem avoids [DecidableEq V] (i : p.Request) :
    Disjoint (q i).support.toFinset (p.forbidden i) := by
  apply Finset.disjoint_left.mpr
  intro v hv hf
  obtain ⟨⟨j, t⟩, hne, hb, he⟩ := p.mem_forbidden.mp hf
  have hj : v ∈ (q j).support := by
    rw [← he]
    cases t
    · exact (q j).start_mem_support
    · exact (q j).end_mem_support
  exact List.disjoint_left.mp (h.sameBatch_disjoint hne hb) hj (List.mem_toFinset.mp hv)

theorem edge_not_mem_F (i : p.Request) {e : Sym2 V} (he : e ∈ (q i).edgeSet) : e ∉ F.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro hf
    exact p.pairing.independent
      (p.pairing.subset (h.support_subset i ((q i).fst_mem_support_of_mem_edges he)))
      (p.pairing.subset (h.support_subset i ((q i).snd_mem_support_of_mem_edges he)))
      (F.mem_edgeSet.mp hf)

/-- The host need not be globally disjoint from `F`; locality guarantees this for its used edges. -/
theorem used_disjoint_F : Disjoint (p.usedConnectors q).edgeSet F.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e he
  obtain ⟨i, hi⟩ := (p.mem_edgeSet_usedConnectors q).mp he
  exact h.edge_not_mem_F i hi

end ValidRoutes

private def segment (i : p.Request) : (F ⊔ H).Walk (p.pairing.x i) (p.pairing.x (p.next i)) :=
  ((p.pairing.walk i).mapLe le_sup_left).append ((q i).mapLe le_sup_right)

private theorem segment_edgeSet (i : p.Request) :
    (p.segment q i).edgeSet = (p.pairing.walk i).edgeSet ∪ (q i).edgeSet := by
  rw [segment, Walk.edgeSet_append, Walk.edgeSet_mapLe_eq_edgeSet, Walk.edgeSet_mapLe_eq_edgeSet]

private theorem segment_tail_support (i : p.Request) :
    (p.segment q i).support.tail = p.pairing.z i :: (q i).support := by
  rw [segment, Walk.tail_support_append, Walk.support_mapLe_eq_support, Walk.support_mapLe_eq_support,
    Pairing.support_walk, ← (q i).cons_tail_support]
  rfl

private theorem segment_isTrail (h : p.ValidRoutes q) (i : p.Request) : (p.segment q i).IsTrail := by
  apply (Walk.isTrail_append _ _).mpr
  refine ⟨(Walk.isTrail_mapLe _).mpr (p.pairing.walk_isPath i).isTrail,
    (Walk.isTrail_mapLe _).mpr (h.isPath i).isTrail, ?_⟩
  rw [Walk.edges_mapLe_eq_edges, Walk.edges_mapLe_eq_edges]
  exact List.disjoint_left.mpr fun _ hbase hroute ↦ h.edge_not_mem_F i hroute
    ((p.pairing.walk i).edges_subset_edgeSet hbase)

private theorem segment_tail_nodup (h : p.ValidRoutes q) (i : p.Request) :
    (p.segment q i).support.tail.Nodup := by
  rw [p.segment_tail_support, List.nodup_cons]
  exact ⟨fun hv ↦ p.pairing.center_outside i (p.pairing.subset (h.support_subset i hv)),
    (h.isPath i).support_nodup⟩

private theorem segment_edge_disjoint (h : p.ValidRoutes q) :
    Pairwise fun i j ↦ Disjoint (p.segment q i).edgeSet (p.segment q j).edgeSet := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro e hi hj
  simp only [p.segment_edgeSet, Set.mem_union] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact Set.disjoint_left.mp (p.pairing.walks_edge_disjoint hij) hi hj
  · exact h.edge_not_mem_F j hj ((p.pairing.walk i).edges_subset_edgeSet hi)
  · exact h.edge_not_mem_F i hi ((p.pairing.walk j).edges_subset_edgeSet hj)
  · exact Set.disjoint_left.mp (h.edge_disjoint hij) hi hj

private theorem segment_tail_disjoint (h : p.ValidRoutes q) {i j : p.Request} (hij : i ≠ j)
    (hb : p.batch i = p.batch j) : (p.segment q i).support.tail.Disjoint (p.segment q j).support.tail := by
  apply List.disjoint_left.mpr
  simp only [p.segment_tail_support, List.mem_cons]
  rintro v (hvi | hvi) (hvj | hvj)
  · have hi : v ∈ (p.pairing.walk i).support := by rw [hvi]; exact p.pairing.center_mem_support i
    have hj : v ∈ (p.pairing.walk j).support := by rw [hvj]; exact p.pairing.center_mem_support j
    exact List.disjoint_left.mp (p.support_disjoint hij hb) hi hj
  · exact p.pairing.center_outside i ((congrArg (· ∈ W) hvi).mp (p.pairing.subset (h.support_subset j hvj)))
  · exact p.pairing.center_outside j ((congrArg (· ∈ W) hvj).mp (p.pairing.subset (h.support_subset i hvi)))
  · exact List.disjoint_left.mp (h.sameBatch_disjoint hij hb) hvi hvj

private abbrev batchVertex (j : p.Batch) (r : p.blocks.Position j) : V :=
  p.pairing.x (p.blocks.atPos j r)

private def batchSegment (j : p.Batch) (r : p.blocks.Position j) :
    (F ⊔ H).Walk (p.batchVertex j r) (p.batchVertex j (finRotate (p.blocks.last j + 1) r)) :=
  (p.segment q (p.blocks.atPos j r)).copy rfl (congrArg p.pairing.x (p.blocks.next_atPos j r))

/-- Start of the first two-edge path in the batch. -/
abbrev root (j : p.Batch) : V := p.batchVertex j 0

/-- Traverse each original path followed by its connector in the order of the batch. -/
def cycle (j : p.Batch) : (F ⊔ H).Walk (p.root j) (p.root j) :=
  WalkStitch.stitch (p.batchVertex j) (p.batchSegment q j)

theorem cycle_isCycle (h : p.ValidRoutes q) (j : p.Batch) : (p.cycle q j).IsCycle := by
  apply WalkStitch.stitch_isCycle
  · intro r
    simpa only [batchSegment, Walk.isTrail_copy] using p.segment_isTrail q h (p.blocks.atPos j r)
  · intro r
    simpa only [batchSegment, Walk.support_copy] using p.segment_tail_nodup q h (p.blocks.atPos j r)
  · intro r s hrs
    simpa only [batchSegment, Walk.edgeSet_copy] using
      p.segment_edge_disjoint q h (fun he ↦ hrs (p.blocks.atPos_injective j he))
  · intro r s hrs
    simpa only [batchSegment, Walk.support_copy] using
      p.segment_tail_disjoint q h (fun he ↦ hrs (p.blocks.atPos_injective j he))
        ((p.blocks.batch_atPos j r).trans (p.blocks.batch_atPos j s).symm)
  · refine ⟨0, ?_⟩
    simp [batchSegment, segment]

private theorem mem_edgeSet_cycle_segment {j : p.Batch} {e : Sym2 V} :
    e ∈ (p.cycle q j).edgeSet ↔ ∃ i : p.Request, p.batch i = j ∧ e ∈ (p.segment q i).edgeSet := by
  rw [cycle, WalkStitch.mem_edgeSet_stitch]
  simp only [batchSegment, Walk.edgeSet_copy]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨p.blocks.atPos j r, p.blocks.batch_atPos j r, hr⟩
  · rintro ⟨i, hi, he⟩
    obtain ⟨r, _, hr⟩ := Finset.mem_map.mp (p.blocks.mem_members.mpr hi)
    change p.blocks.atPos j r = i at hr
    exact ⟨r, hr.symm ▸ he⟩

/-- The batch's cycle uses precisely the original path edges and its own connectors. -/
theorem mem_edgeSet_cycle {j : p.Batch} {e : Sym2 V} : e ∈ (p.cycle q j).edgeSet ↔
    ∃ i : p.Request, p.batch i = j ∧ (e ∈ (p.pairing.walk i).edgeSet ∨ e ∈ (q i).edgeSet) := by
  rw [p.mem_edgeSet_cycle_segment q]
  simp only [segment_edgeSet, Set.mem_union]

/-- One piece per batch. -/
noncomputable def cyclePiece (j : p.Batch) : SimpleGraph V := walkGraph (p.cycle q j)

theorem cyclePiece_good (h : p.ValidRoutes q) (j : p.Batch) : GoodPiece (p.cyclePiece q j) :=
  WalkStitch.goodPiece_of_edgeSet_eq (p.cycle_isCycle q h j) (edgeSet_walkGraph _).symm

/-- Batch cycles partition the paired edges and the used connector edges. -/
theorem partition (h : p.ValidRoutes q) : EdgePartition (p.paired ⊔ p.usedConnectors q) (p.cyclePiece q) := by
  refine ⟨fun e ↦ ?_, ?_⟩
  · simp only [edgeSet_sup, Set.mem_union, Plan.paired, Pairing.paired, Routing.mem_edgeSet_usedGraph,
      Finset.mem_univ, true_and, mem_edgeSet_usedConnectors, cyclePiece, edgeSet_walkGraph, mem_edgeSet_cycle]
    constructor
    · rintro (⟨i, he⟩ | ⟨i, he⟩)
      · exact ⟨p.batch i, i, rfl, Or.inl he⟩
      · exact ⟨p.batch i, i, rfl, Or.inr he⟩
    · rintro ⟨_, i, _, he | he⟩
      · exact Or.inl ⟨i, he⟩
      · exact Or.inr ⟨i, he⟩
  · intro j k hjk
    apply Set.disjoint_left.mpr
    intro e he hk
    simp only [cyclePiece, edgeSet_walkGraph, mem_edgeSet_cycle_segment] at he hk
    obtain ⟨i, hi, hei⟩ := he
    obtain ⟨l, hl, hel⟩ := hk
    have hne : i ≠ l := fun h ↦ hjk (hi.symm.trans (h ▸ hl))
    exact Set.disjoint_left.mp (p.segment_edge_disjoint q h hne) hei hel

/-- Conditional packing with at most one piece per batch. -/
theorem pack (h : p.ValidRoutes q) : Packed (p.paired ⊔ p.usedConnectors q) (p.blocks.count : ℝ) := by
  simpa only [Fintype.card_fin] using Packed.of_indexed (p.partition q h) (p.cyclePiece_good q h)

theorem pack_le_crossGraph (hF : On F S) (h : p.ValidRoutes q) :
    Packed (p.paired ⊔ p.usedConnectors q)
      ((W.card : ℝ) + (edgeCount (Lift.crossGraph F A) : ℝ) / (2 * (b : ℝ))) :=
  (p.pack q h).mono (p.count_le_crossGraph hF)

theorem pack_le_cluster (hF : On F S) (h : p.ValidRoutes q) :
    Packed (p.paired ⊔ p.usedConnectors q)
      ((W.card : ℝ) + (edgeCount (Lift.crossGraph F W) : ℝ) / (2 * (b : ℝ))) :=
  (p.pack q h).mono (p.count_le_cluster hF)

theorem sup_residual : (p.paired ⊔ p.usedConnectors q) ⊔ p.residual = F ⊔ p.usedConnectors q := by
  rw [sup_right_comm, p.pairing.paired_sup_residual]

theorem disjoint_residual (h : p.ValidRoutes q) :
    Disjoint (p.paired ⊔ p.usedConnectors q).edgeSet p.residual.edgeSet := by
  rw [edgeSet_sup]
  exact p.pairing.paired_residual_disjoint.sup_left
    (h.used_disjoint_F.mono_right (edgeSet_subset_edgeSet.mpr p.pairing.residual_le))

/-- Put the packed part and the residual together. The residual retains all noncrossing edges
(`Pairing.noncross_adj_residual`) and has at most one edge to `A` at every outside vertex. -/
theorem pack_crossing (hF : On F S) (h : p.ValidRoutes q) :
    Packed (p.paired ⊔ p.usedConnectors q)
        ((W.card : ℝ) + (edgeCount (Lift.crossGraph F A) : ℝ) / (b : ℝ)) ∧
      (p.paired ⊔ p.usedConnectors q) ⊔ p.residual = F ⊔ p.usedConnectors q ∧
      Disjoint (p.paired ⊔ p.usedConnectors q).edgeSet p.residual.edgeSet ∧
      (∀ ⦃z a a'⦄, a ∈ A → a' ∈ A → p.residual.Adj a z → p.residual.Adj a' z → a = a') :=
  ⟨(p.pack q h).mono (p.count_le_crossGraph_div hF), p.sup_residual q, p.disjoint_residual q h,
    fun {_ _ _} ha ha' hza hza' ↦ p.pairing.residual_unique ha ha' hza hza'⟩

end Plan
end Erdos184.CrossBatch
