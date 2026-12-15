import Submission.Flag7Groups

set_option Elab.async false

/-!
# Automorphism reduction of first-position sums

If an automorphism carries vertex `i` to vertex `j`, the two local sums are
exactly equal. The automorphisms used later are explicit permutations and
are independently checked against the entire adjacency table.
-/
namespace FiniteFlagAlgebra.Flag7GroupSymmetry
open Finset FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7Dispatch
open FiniteFlagAlgebra.Flag7PermList
open scoped BigOperators
set_option linter.unnecessarySimpa false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mem_groupOrders_iff (L : List (Fin 7)) (i : Fin 7) :
    L ∈ groupOrders i ↔ L ∈ orders ∧ orderPos L 0 = i := by
  constructor
  · intro h
    have hg : L ∈ groupedOrders := by
      apply List.mem_flatMap.mpr
      exact ⟨i, List.mem_finRange i, h⟩
    have ho := (mem_grouped_iff L).mp hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact ⟨ho, rfl⟩
  · rintro ⟨ho, hfirst⟩
    have hp := List.mem_permutations'.mp ho
    cases L with
    | nil =>
      have hh := hp.length_eq
      simp at hh
    | cons j a =>
      have hij : j = i := by simpa [orderPos] using hfirst
      subst j
      apply List.mem_map.mpr
      refine ⟨a, List.mem_permutations'.mpr ?_, rfl⟩
      exact (hp.trans (List.perm_cons_erase (List.mem_finRange i))).cons_inv

/-- A group is equivalently the sum over exactly those permutations whose
first image is the indicated vertex. -/
theorem groupNumerator_as_sum (D : Configuration (Fin 7) Unit) (i : Fin 7) :
    groupNumerator D i =
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 7))).filter (fun σ => σ 0 = i),
        rawLookup (D.pull σ) := by
  unfold groupNumerator
  rw [← List.sum_toFinset _ (groupOrders_nodup i)]
  symm
  apply Finset.sum_bij (fun σ _ => orderOf σ)
  · intro σ hσ
    have hh := (Finset.mem_filter.mp hσ).2
    apply List.mem_toFinset.mpr
    rw [mem_groupOrders_iff]
    exact ⟨orderOf_mem σ, by simpa using hh⟩
  · intro σ hσ τ hτ he
    exact orderOf_injective he
  · intro L hL
    have hL' := (mem_groupOrders_iff L i).mp (List.mem_toFinset.mp hL)
    obtain ⟨σ, hσ⟩ := orderOf_surjective L hL'.1
    refine ⟨σ, ?_, hσ⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [← hσ, orderPos_orderOf] using hL'.2
  · intro σ hσ
    have hh : orderPos (orderOf σ) = (σ : Fin 7 → Fin 7) := funext (orderPos_orderOf σ)
    rw [hh]

/-- Automorphisms identify all first-position sums in a vertex orbit. -/
theorem groupNumerator_automorphism (D : Configuration (Fin 7) Unit)
    (π : Equiv.Perm (Fin 7)) (hπ : D.pull π = D) (i : Fin 7) :
    groupNumerator D i = groupNumerator D (π i) := by
  rw [groupNumerator_as_sum, groupNumerator_as_sum]
  apply Finset.sum_bij (fun σ _ => π * σ)
  · intro σ hσ
    have hh := (Finset.mem_filter.mp hσ).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simpa [Equiv.Perm.mul_apply, hh]⟩
  · intro σ hσ τ hτ he
    exact (mul_left_cancel he)
  · intro σ hσ
    have hh := (Finset.mem_filter.mp hσ).2
    refine ⟨π⁻¹ * σ, ?_, by simp⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Equiv.Perm.mul_apply, hh]
    simp
  · intro σ hσ
    have hh : D.pull (π * σ) = (D.pull π).pull σ := rfl
    rw [hh, hπ]


/-- The catalog's finite Boolean check implies an actual configuration
automorphism, including diagonal entries and nonedges. -/
theorem automorphism_of_check (D : Configuration (Fin 7) Unit)
    (π : Equiv.Perm (Fin 7))
    (h : Flag7Catalog.isoCheck D.edge D.edge π = true) : D.pull π = D := by
  apply Flag7Degree.config_ext
  intro i j
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  exact (of_decide_eq_true hj).symm

/-- Every graph in the catalog is simple, regardless of its numeric code. -/
theorem representative_simple (i : Fin 107) : (Flag7Catalog.representative i).Simple := by
  exact Flag7Catalog.graphOfCode_simple 7 (Flag7Catalog.codes7 i)

end FiniteFlagAlgebra.Flag7GroupSymmetry
