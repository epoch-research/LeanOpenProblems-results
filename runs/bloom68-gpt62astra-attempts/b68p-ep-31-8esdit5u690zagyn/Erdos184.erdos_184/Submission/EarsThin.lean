import Submission.EarsRows

/-! # Pairing bipartite attachments at their outside vertices

`Thin.rows F W` groups the neighbors in `W` of each `y ∉ W` into disjoint
pairs. The path indexed by `i` is `(tip i 0, i.1, tip i 1)`. The attachment
hypothesis is needed only to show that these rows account for *all* edges.
See `Thin.singles_at`, `Thin.initialSingles_le` and `Thin.schedule`.
-/

open Finset SimpleGraph

noncomputable section
namespace EG184.Ears.Thin

variable {V : Type*} [Fintype V] (F : SimpleGraph V) (W : Finset V)

/-- Exactly the crossing condition in `ThinStatement`. -/
def Crossing : Prop := ∀ ⦃x y⦄, F.Adj x y → (x ∈ W ∧ y ∉ W) ∨ (y ∈ W ∧ x ∉ W)

open Classical in
def rows : Rows F ↥(Wᶜ) where
  mid b := b.val
  nbr b := F.neighborFinset b.val ∩ W
  adj _ _ hx := (F.mem_neighborFinset ..).mp (mem_inter.mp hx).1
  uniqueRow := by
    intro b c x z hx hz he
    rcases Sym2.eq_iff.mp he with h | h
    · exact Subtype.ext h.1
    · exact ((mem_compl.mp b.property) (h.1 ▸ (mem_inter.mp hz).2)).elim

open Classical in
abbrev Label := (rows F W).Label
open Classical in
abbrev family := (rows F W).family

open Classical in
theorem ends (i : Label F W) : ((family F W).piece i).src ∈ W ∧ ((family F W).piece i).dst ∈ W :=
  ⟨(mem_inter.mp ((rows F W).tip_mem i 0)).2, (mem_inter.mp ((rows F W).tip_mem i 1)).2⟩

open Classical in
theorem middle (i : Label F W) : i.1.val ∉ W ∧ ((family F W).piece i).walk.support =
    [((family F W).piece i).src, i.1.val, ((family F W).piece i).dst] :=
  ⟨mem_compl.mp i.1.property, rfl⟩

theorem length_eq_two (i : Label F W) : ((family F W).piece i).walk.length = 2 := rfl

open Classical in
/-- Every attachment is in the row of its unique outside vertex. -/
theorem represented (hF : Crossing F W) {e : Sym2 V} (he : e ∈ F.edgeFinset) :
    ∃ (b : ↥(Wᶜ)) (x : V), x ∈ (rows F W).nbr b ∧ e = s(b.val, x) := by
  induction e using Sym2.ind with
  | h x y =>
    have ha : F.Adj x y := mem_edgeFinset.mp he
    rcases hF ha with h | h
    · exact ⟨⟨y, mem_compl.mpr h.2⟩, x, mem_inter.mpr ⟨(F.mem_neighborFinset ..).mpr ha.symm, h.1⟩,
        Sym2.eq_swap⟩
    · exact ⟨⟨x, mem_compl.mpr h.2⟩, y, mem_inter.mpr ⟨(F.mem_neighborFinset ..).mpr ha, h.1⟩, rfl⟩

open Classical in
private theorem in_spare (b : ↥(Wᶜ)) {x : V} (hx : x ∈ (rows F W).nbr b)
    (hm : s(b.val, x) ∈ missed (family F W).piece) : s(b.val, x) ∈ (rows F W).spare b :=
  ((rows F W).covered_or_spare b hx).resolve_left fun ⟨i, hi⟩ => (mem_missed.mp hm).2 i hi

open Classical in
/-- Among uncovered edges, at most one is incident with a specified outside vertex. -/
theorem singles_at (hF : Crossing F W) {y : V} (hy : y ∉ W) :
    (missed (family F W).piece ∩ F.incidenceFinset y).card ≤ 1 := by
  apply (card_le_card ?_).trans ((rows F W).spare_le_one ⟨y, mem_compl.mpr hy⟩)
  intro e he
  obtain ⟨hm, hi⟩ := mem_inter.mp he
  obtain ⟨b, x, hx, rfl⟩ := represented F W hF (mem_missed.mp hm).1
  have hyb : y = b.val := (Sym2.mem_iff.mp (((F.mem_incidenceFinset y _).mp hi).2)).resolve_right
    (fun h => hy (h ▸ (mem_inter.mp hx).2))
  subst y
  exact in_spare F W b hx hm

open Classical in
/-- This sharp bound also implies at most `Fintype.card V` singleton edges. -/
theorem initialSingles_le (hF : Crossing F W) :
    Schedule.initialSingles (family F W).piece ≤ Wᶜ.card := by
  change (missed _).card ≤ _
  apply (card_le_card ?_).trans ((rows F W).spares_le.trans_eq (Fintype.card_coe _))
  intro e hm
  obtain ⟨b, x, hx, rfl⟩ := represented F W hF (mem_missed.mp hm).1
  exact mem_biUnion.mpr ⟨b, mem_univ _, in_spare F W b hx hm⟩

open Classical in
theorem initialSingles_le_card (hF : Crossing F W) :
    Schedule.initialSingles (family F W).piece ≤ Fintype.card V :=
  (initialSingles_le F W hF).trans (Finset.card_le_univ _)

theorem visits_le (v : V) [Fintype (F.neighborSet v)] : visits (family F W).piece v ≤ F.degree v :=
  (family F W).visits_le v

theorem endpoint_le (v : V) [Fintype (F.neighborSet v)] :
    Schedule.endpointCount (family F W).piece v ≤ F.degree v :=
  (endpointCount_le_visits _ v).trans (visits_le F W v)

theorem endpoint_eq_zero {v : V} (hv : v ∉ W) : Schedule.endpointCount (family F W).piece v = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  rcases (mem_filter.mp hi).2 with h | h
  · exact hv (h ▸ (ends F W i).1)
  · exact hv (h ▸ (ends F W i).2)

theorem card_le_edges [Fintype F.edgeSet] : Fintype.card (Label F W) ≤ F.edgeFinset.card :=
  (family F W).card_le_edges

theorem card_le_card_mul_maxDegree [DecidableRel F.Adj] : Fintype.card (Label F W) ≤ Fintype.card V * F.maxDegree :=
  (card_le_edges F W).trans (card_edges_le_card_mul_maxDegree F)

variable {W}

open Classical in
def bins (P : SchedulePart W) := orderedBins (family F W).piece P (ends F W)

theorem bin_ends (P : SchedulePart W) (i : Label F W) :
    ((family F W).piece i).src ∈ ((bins F P).bin i).1.val ∧
    ((family F W).piece i).dst ∈ ((bins F P).bin i).2.val := ordered_ends (ends F W) i

theorem occurrences_le (P : SchedulePart W) (a : Bin P) (v : V) [Fintype (F.neighborSet v)] :
    (bins F P).occurrences a v ≤ F.degree v := (occurrences_le_visits ..).trans (visits_le F W v)

open Classical in
/-- Direct handoff to the scheduler (which may subsequently reverse pieces). -/
theorem schedule (P : SchedulePart W) (R : ℕ) (hR : 0 < R) :
    ∃ T : RingPlan F W P, Schedule.Scheduled (bins F P) T R (fun _ => 3 * F.maxDegree + 1) :=
  (bins F P).schedule (fun _ => F.maxDegree) R hR (family F W).nontriv (family F W).short
    (family F W).disjoint (fun a v => (occurrences_le F P a v).trans (F.degree_le_maxDegree v))

end EG184.Ears.Thin
