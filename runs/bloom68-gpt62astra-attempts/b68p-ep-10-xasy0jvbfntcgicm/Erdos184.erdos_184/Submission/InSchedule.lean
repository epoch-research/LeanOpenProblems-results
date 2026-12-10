import Submission.InScheduleBatches

/-! # Buying all terminal edges internal to the blocks

The batches partition the path indices. Their items therefore partition the
inside graph, and their prices sum to the number of paths, at most `2*n`.
-/

open SimpleGraph Finset Function
namespace EGSolve.Pool

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {U T R : Finset V}
  {P : Finset (Finset V)} {d old D cap : ℕ}

namespace InSchedule

open Classical in
/-- Enumerate the fibers of the batch assignment, then enumerate the batches.
The price identity does not depend on the size of the batch index type. -/
theorem schedule_of_batches {J : Type*} [Fintype J]
    (hp : (P : Set (Finset V)).PairwiseDisjoint id) (avoid : ∀ v ∈ T, v ∉ R)
    (b : Idx G T P → J) (room : ∀ j, Nat.card {i // b i = j} ≤ cap)
    (ends : ∀ ⦃i j⦄, i ≠ j → b i = b j → Disjoint ({first i, last i} : Finset V) {first j, last j})
    (buy : CanBuyPaths G R P D cap) : ∃ S : Schedule G R D (inside G T P),
      S.m = Fintype.card J ∧ (∑ t, S.price t) = Fintype.card (Idx G T P) := by
  classical
  let F (j : J) := {i // b i = j}
  let e (j : J) := (Fintype.equivFin (F j)).symm
  let idx (j : J) (t : Fin (Fintype.card (F j))) : Idx G T P := (e j t).val
  have lab (j t) : b (idx j t) = j := (e j t).prop
  have inj (j) : Injective (idx j) := Subtype.val_injective.comp (e j).injective
  let item (j : J) := ⨆ t, (path (idx j t)).toSubgraph.spanningCoe
  have purchase (j : J) : Buy G R D (item j) (Fintype.card (F j)) := by
    have fits : Fintype.card (F j) ≤ cap := (Nat.card_eq_fintype_card.symm.le).trans (room j)
    refine buy _ fits (fun t => first (idx j t)) (fun t => last (idx j t))
      (fun t => path (idx j t)) ?_ ?_ ?_
    · intro t
      let i := idx j t
      have h := path_shape i
      refine ⟨h.1, h.2.1, i.1.val, i.1.prop, ?_⟩
      intro v hv
      have hm := h.2.2 v hv
      exact ⟨hm.2, avoid v hm.1⟩
    · intro t u h
      exact ends ((inj j).ne h) ((lab j t).trans (lab j u).symm)
    · intro t u h
      exact path_disjoint hp ((inj j).ne h)
  have separate {j k : J} (h : j ≠ k) : Disjoint (item j) (item k) := by
    rw [← SimpleGraph.disjoint_edgeSet]
    simp only [item, SimpleGraph.edgeSet_iSup, Subgraph.edgeSet_spanningCoe]
    apply Set.disjoint_iUnion_left.mpr
    intro t
    apply Set.disjoint_iUnion_right.mpr
    intro u
    apply path_disjoint hp
    intro hi
    exact h ((lab j t).symm.trans ((congrArg b hi).trans (lab k u)))
  have total : (⨆ j, item j) = inside G T P := by
    rw [← path_total]
    apply le_antisymm
    · exact iSup_le (fun j => iSup_le (fun t => le_iSup
        (fun i : Idx G T P => (path i).toSubgraph.spanningCoe) (idx j t)))
    · apply iSup_le
      intro i
      let z : F (b i) := ⟨i, rfl⟩
      let t := (e (b i)).symm z
      have hit : idx (b i) t = i := congrArg Subtype.val ((e (b i)).apply_symm_apply z)
      calc (path i).toSubgraph.spanningCoe = (path (idx (b i) t)).toSubgraph.spanningCoe :=
              congrArg (fun a : Idx G T P => (path a).toSubgraph.spanningCoe) hit.symm
           _ ≤ item (b i) := le_iSup (fun u => (path (idx (b i) u)).toSubgraph.spanningCoe) t
           _ ≤ ⨆ j, item j := le_iSup item (b i)
  let enum := (Fintype.equivFin J).symm
  refine ⟨{ m := Fintype.card J
            item := fun t => item (enum t)
            price := fun t => Fintype.card (F (enum t))
            disj := fun _ _ h => separate (enum.injective.ne h)
            total := enum.iSup_comp.trans total
            buy := fun t => purchase (enum t) }, rfl, ?_⟩
  exact (enum.sum_comp (fun j => Fintype.card (F j))).trans (sum_fiber_sizes b)

end InSchedule

/-- The inside schedule for the sampled terminals. Only the pairwise
disjointness of the hierarchy blocks and the ability to buy paths are needed
from the graph certificates. -/
theorem inside_schedule {n : ℕ} (hn : Fintype.card V = n) (sc : Hierarchy.Scales n)
    (blocks : Hierarchy.Blocks G U (Hierarchy.Q n) d (Hierarchy.K n) old D P)
    (buy : CanBuyPaths G R P D (Hierarchy.classSize n)) :
    ∃ S : Schedule G R D (inside G (Sampling.terminals U P R) P),
      S.m ≤ (Hierarchy.Q n)^12 ∧ (∑ i, S.price i) ≤ 2*n := by
  classical
  let T := Sampling.terminals U P R
  have avoid (v : V) (hv : v ∈ T) : v ∉ R := (mem_sdiff.mp hv).2
  obtain ⟨b, room, ends⟩ := InSchedule.path_batches (G := G) (T := T) hn sc blocks.pairwise
  obtain ⟨S, hm, hprice⟩ := InSchedule.schedule_of_batches blocks.pairwise avoid b room ends buy
  refine ⟨S, hm.le.trans (InSchedule.card_classes sc), hprice.le.trans ?_⟩
  exact (InSchedule.card_idx_le blocks.pairwise).trans_eq (congrArg (2 * ·) hn)

end EGSolve.Pool
