import Submission.Flag7Dispatch

set_option Elab.async false

/-!
# Splitting the permutation sum by its first position

Each of the seven groups has only 6! orderings. The partition is proved using
list permutation and nodup lemmas; the `permutations'` implementation is
structurally recursive and transparent to kernel reduction.
-/
namespace FiniteFlagAlgebra.Flag7Groups
open Finset FiniteFlagAlgebra.Flag7Dispatch FiniteFlagAlgebra.Flag7PermList
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def groupOrders (i : Fin 7) : List (List (Fin 7)) :=
  ((List.finRange 7).erase i).permutations'.map (List.cons i)

def groupedOrders : List (List (Fin 7)) := (List.finRange 7).flatMap groupOrders

/-- There are no repeated orderings inside a first-position group. -/
theorem groupOrders_nodup (i : Fin 7) : (groupOrders i).Nodup := by
  have h := List.nodup_permutations ((List.finRange 7).erase i)
    ((List.nodup_finRange 7).erase i)
  have hp := (List.permutations_perm_permutations' ((List.finRange 7).erase i)).nodup_iff.mp h
  exact hp.map List.cons_injective

/-- Different first positions give disjoint groups. -/
theorem groupOrders_disjoint {i j : Fin 7} (hij : i ≠ j) :
    (groupOrders i).Disjoint (groupOrders j) := by
  apply List.disjoint_left.mpr
  intro L hi hj
  obtain ⟨a, ha, haeq⟩ := List.mem_map.mp hi
  obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hj
  have h := haeq.trans hbeq.symm
  exact hij (List.cons.inj h).1

theorem groupedOrders_nodup : groupedOrders.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i hi
    exact groupOrders_nodup i
  · apply (List.nodup_finRange 7).pairwise_of_forall_ne
    intro i hi j hj hij
    exact groupOrders_disjoint hij

/-- The grouped and ungrouped lists contain exactly the same orderings. -/
theorem mem_grouped_iff (L : List (Fin 7)) : L ∈ groupedOrders ↔ L ∈ orders := by
  simp only [groupedOrders, List.mem_flatMap, List.mem_finRange, true_and,
    groupOrders, List.mem_map, List.mem_permutations', orders]
  constructor
  · rintro ⟨i, a, ha, rfl⟩
    exact (ha.cons i).trans (List.perm_cons_erase (List.mem_finRange i)).symm
  · intro h
    cases L with
    | nil =>
      have hh := h.length_eq
      simp at hh
    | cons i a =>
      refine ⟨i, a, ?_, rfl⟩
      exact (h.trans (List.perm_cons_erase (List.mem_finRange i))).cons_inv

theorem orders_perm_grouped : orders.Perm groupedOrders := by
  apply (List.perm_ext_iff_of_nodup orders_nodup groupedOrders_nodup).mpr
  intro L
  exact (mem_grouped_iff L).symm

def groupNumerator (D : Configuration (Fin 7) Unit) (i : Fin 7) : ℤ :=
  ((groupOrders i).map (fun L => rawLookup (D.pull (orderPos L)))).sum

/-- The full integer permutation sum is the sum of seven smaller exact sums. -/
theorem orderedNumerator_groups (D : Configuration (Fin 7) Unit) :
    orderedNumerator D = ∑ i : Fin 7, groupNumerator D i := by
  unfold orderedNumerator
  rw [(orders_perm_grouped.map (fun L => rawLookup (D.pull (orderPos L)))).sum_eq]
  unfold groupedOrders
  rw [List.map_flatMap]
  change ((List.map (fun i => (groupOrders i).map
      (fun L => rawLookup (D.pull (orderPos L)))) (List.finRange 7)).flatten).sum = _
  rw [List.sum_flatten, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

end FiniteFlagAlgebra.Flag7Groups
