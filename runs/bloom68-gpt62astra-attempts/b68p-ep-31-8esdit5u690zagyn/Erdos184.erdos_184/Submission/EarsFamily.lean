import Submission.Interfaces
import Submission.Schedule

/-! # Edge and vertex accounting for families of short paths -/

open Finset SimpleGraph

noncomputable section
namespace EG184.Ears

variable {V I A : Type*} {F : SimpleGraph V} {W : Finset V} {P : open Classical in Finpartition W}

/-- The three graph-theoretic inputs to `Schedule.Bins.schedule`, before binning. -/
structure Family (F : SimpleGraph V) (I : Type*) where
  piece : I → PathPiece F
  nontriv : ∀ i, (piece i).src ≠ (piece i).dst
  short : ∀ i, (piece i).walk.length ≤ 2
  disjoint : Pairwise fun i j => Disjoint (piece i).edgeFinset (piece j).edgeFinset

open Classical in
/-- Count all paths passing through `v`, including at their middle vertex. -/
def visits [Fintype I] (p : I → PathPiece F) (v : V) : ℕ :=
  (univ.filter fun i => v ∈ (p i).walk.support).card

open Classical in
/-- The set whose cardinal is `Schedule.initialSingles`. -/
def missed [Fintype V] [Fintype I] (p : I → PathPiece F) : Finset (Sym2 V) :=
  F.edgeFinset \ univ.biUnion (fun i => (p i).edgeFinset)

open Classical in
@[simp] theorem mem_missed [Fintype V] [Fintype I] {p : I → PathPiece F} {e : Sym2 V} :
    e ∈ missed p ↔ e ∈ F.edgeFinset ∧ ∀ i, e ∉ (p i).edgeFinset := by
  simp [missed]

namespace Family
variable (S : Family F I)

theorem edge_nonempty (i : I) : (S.piece i).edgeFinset.Nonempty := by
  obtain ⟨e, he, -⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_of_ne (S.nontriv i))).mp (S.piece i).walk.start_mem_support
  exact ⟨e, he⟩

theorem piece_injective : Function.Injective S.piece := by
  intro i j h
  obtain ⟨e, he⟩ := S.edge_nonempty i
  by_contra hij
  exact disjoint_left.mp (S.disjoint hij) he (h ▸ he)

/-- Count labels by charging each to one of its edges in a specified target set. -/
theorem count_by_edges (s : Finset I) (t : Finset (Sym2 V))
    (h : ∀ i ∈ s, ∃ e ∈ t, e ∈ (S.piece i).edgeFinset) : s.card ≤ t.card := by
  have witness (i : s) : ∃ e : t, e.val ∈ (S.piece i.val).edgeFinset := by
    obtain ⟨e, ht, hi⟩ := h i.val i.property
    exact ⟨⟨e, ht⟩, hi⟩
  choose f hf using witness
  apply Finset.card_le_card_of_injective (f := f)
  intro i j he
  apply Subtype.ext
  by_contra hij
  exact disjoint_left.mp (S.disjoint hij) (hf i) (he ▸ hf j)

variable [Fintype V] [Fintype I]

/-- Even if every uncovered edge is counted as an additional piece, the total
number of pieces is at most the number of graph edges. -/
theorem card_add_singles_le_edges [Fintype F.edgeSet] :
    Fintype.card I + Schedule.initialSingles S.piece ≤ F.edgeFinset.card := by
  classical
  let t := missed S.piece
  have h : Fintype.card I ≤ (F.edgeFinset \ t).card := by
    rw [← card_univ]
    apply S.count_by_edges
    intro i _
    obtain ⟨e, he⟩ := S.edge_nonempty i
    exact ⟨e, mem_sdiff.mpr ⟨mem_edgeFinset.mpr ((S.piece i).walk.edges_subset_edgeSet he),
      fun hm => (mem_missed.mp hm).2 i he⟩, he⟩
  have sub : t ⊆ F.edgeFinset := fun e he => by
    simpa only [mem_edgeFinset] using (mem_missed.mp he).1
  exact (Nat.add_le_add_right h t.card).trans_eq (card_sdiff_add_card_eq_card sub)

include S in
theorem card_le_edges [Fintype F.edgeSet] : Fintype.card I ≤ F.edgeFinset.card :=
  (Nat.le_add_right ..).trans S.card_add_singles_le_edges

omit [Fintype V] in
theorem visits_le (v : V) [Fintype (F.neighborSet v)] : visits S.piece v ≤ F.degree v := by
  classical
  rw [visits, ← card_incidenceFinset_eq_degree]
  apply S.count_by_edges
  intro i hi
  obtain ⟨e, he, hv⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_of_ne (S.nontriv i))).mp (mem_filter.mp hi).2
  exact ⟨e, (F.mem_incidenceFinset v e).mpr ⟨(S.piece i).walk.edges_subset_edgeSet he, hv⟩, he⟩

end Family

theorem endpointCount_le_visits [Fintype I] (p : I → PathPiece F) (v : V) :
    Schedule.endpointCount p v ≤ visits p v := by
  classical
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases (mem_filter.mp hi).2 with he | he
  · exact he ▸ (p i).walk.start_mem_support
  · exact he ▸ (p i).walk.end_mem_support

theorem occurrences_le_visits [Fintype I] {p : I → PathPiece F} (B : Schedule.Bins p P A)
    (a : A) (v : V) : B.occurrences a v ≤ visits p v := by
  classical
  exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩

theorem card_edges_le_card_mul_maxDegree [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    F.edgeFinset.card ≤ Fintype.card V * F.maxDegree := calc
  F.edgeFinset.card ≤ 2 * F.edgeFinset.card := by omega
  _ = ∑ v, F.degree v := F.sum_degrees_eq_twice_card_edges.symm
  _ ≤ ∑ _v : V, F.maxDegree := sum_le_sum fun v _ => F.degree_le_maxDegree v
  _ = _ := by simp

open Classical in
/-- The `Finpartition` type fixed by `Schedule.Bins` and `RingPlan`. -/
abbrev SchedulePart (W : Finset V) := Finpartition W

open Classical in
/-- Reuse a partition made with any decidable equality on `V` in the scheduler.
This is unnecessary for a partition made using `classical`. -/
def forSchedule [d : DecidableEq V] (P : Finpartition W) : SchedulePart W := by
  cases Subsingleton.elim (Classical.typeDecidableEq V) d
  exact P

@[simp] theorem forSchedule_parts [d : DecidableEq V] (P : Finpartition W) :
    @Finpartition.parts (Finset V) (@Finset.instLattice V (Classical.typeDecidableEq V)) _ W
      (forSchedule P) = P.parts := by
  cases Subsingleton.elim (Classical.typeDecidableEq V) d
  rfl

open Classical in
/-- Ordered cluster pairs, **including** the diagonal. -/
abbrev Bin (P : Finpartition W) := ↥P.parts × ↥P.parts

open Classical in
theorem card_bin (P : Finpartition W) : Fintype.card (Bin P) = P.parts.card ^ 2 := by
  simp [Bin, pow_two]

open Classical in
def partOf (P : Finpartition W) (v : V) (hv : v ∈ W) : ↥P.parts :=
  ⟨P.part v, P.part_mem.mpr hv⟩

open Classical in
/-- Keep the orientation of the given path. No order on `V` or on the parts is needed. -/
def orderedBins (p : I → PathPiece F) (P : Finpartition W)
    (hW : ∀ i, (p i).src ∈ W ∧ (p i).dst ∈ W) : Schedule.Bins p P (Bin P) where
  bin i := (partOf P _ (hW i).1, partOf P _ (hW i).2)
  left := Prod.fst
  right := Prod.snd
  ends i := Or.inl ⟨P.mem_part (hW i).1, P.mem_part (hW i).2⟩

open Classical in
theorem ordered_ends {p : I → PathPiece F} (hW : ∀ i, (p i).src ∈ W ∧ (p i).dst ∈ W)
    (i : I) : (p i).src ∈ ((orderedBins p P hW).bin i).1.val ∧
      (p i).dst ∈ ((orderedBins p P hW).bin i).2.val :=
  ⟨P.mem_part (hW i).1, P.mem_part (hW i).2⟩

end EG184.Ears
