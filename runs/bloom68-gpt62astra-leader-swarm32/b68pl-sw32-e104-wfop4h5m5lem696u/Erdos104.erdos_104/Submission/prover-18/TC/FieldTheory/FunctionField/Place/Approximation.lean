/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Submission.TC.FieldTheory.FunctionField.Place.Basic
public import Submission.TC.RingTheory.Valuation.Approximation

public section

open scoped WithZero

namespace TauCeti.Place

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

section Approximation

variable {ι : Type*} [Finite ι] {P : ι → Place k F}

theorem exists_forall_ord_sub_eq (hP : Function.Injective P) (f : ι → F) (r : ι → ℤ) :
    ∃ g : F, ∀ i, (P i).ord (g - f i) = r i := by
  obtain ⟨g, hg⟩ :=
    Valuation.exists_forall_sub_eq_exp (fun i ↦ (P i).valuation)
      (fun i ↦ (P i).valuation_surjective)
      (fun _ _ hij ↦ by simpa only [valuation_isEquiv_iff] using hP.ne hij) f r
  refine ⟨g, fun i ↦ ?_⟩
  have hne : g - f i ≠ 0 :=
    (P i).valuation.ne_zero_iff.mp (by rw [hg i]; exact WithZero.exp_ne_zero)
  exact ((P i).ord_eq_iff_valuation_eq_exp_neg hne).mpr (hg i)

theorem exists_forall_ord_eq (hP : Function.Injective P) (r : ι → ℤ) :
    ∃ g : F, ∀ i, (P i).ord g = r i := by
  simpa using exists_forall_ord_sub_eq hP 0 r

theorem exists_ne_zero_forall_ord_eq (hP : Function.Injective P) (r : ι → ℤ) :
    ∃ g : F, g ≠ 0 ∧ ∀ i, (P i).ord g = r i := by
  obtain ⟨g, hg⟩ := exists_forall_ord_eq hP r
  rcases eq_or_ne g 0 with rfl | hg0
  · exact ⟨1, one_ne_zero, fun i ↦ by simpa using hg i⟩
  · exact ⟨g, hg0, hg⟩

theorem exists_forall_mem_ord_sub_eq (s : Finset (Place k F)) (f : Place k F → F)
    (r : Place k F → ℤ) : ∃ g : F, ∀ P ∈ s, P.ord (g - f P) = r P := by
  obtain ⟨g, hg⟩ :=
    exists_forall_ord_sub_eq (P := fun P : {P // P ∈ s} ↦ (P : Place k F)) Subtype.val_injective
      (fun P ↦ f P) (fun P ↦ r P)
  exact ⟨g, fun P hP ↦ hg ⟨P, hP⟩⟩

theorem exists_forall_mem_ord_eq (s : Finset (Place k F)) (r : Place k F → ℤ) :
    ∃ g : F, ∀ P ∈ s, P.ord g = r P := by
  simpa using exists_forall_mem_ord_sub_eq s 0 r

end Approximation

section Independence

variable (P : Place k F) (s : Finset (Place k F))

theorem exists_ord_eq_one_and_forall_mem_ord_eq_zero :
    ∃ t : F, P.ord t = 1 ∧ ∀ Q ∈ s, Q ≠ P → Q.ord t = 0 := by
  classical
  obtain ⟨t, ht⟩ := exists_forall_mem_ord_eq (insert P s) fun Q ↦ if Q = P then 1 else 0
  refine ⟨t, ?_, fun Q hQ hQP ↦ ?_⟩
  · simpa using ht P (Finset.mem_insert_self P s)
  · simpa [hQP] using ht Q (Finset.mem_insert_of_mem hQ)

theorem exists_residue_eq_and_forall_mem_ord_eq (y : P.ResidueField) (r : Place k F → ℤ) :
    ∃ g : F, ∃ hg : g ∈ P.integers,
      IsLocalRing.residue P.integers ⟨g, hg⟩ = y ∧ ∀ Q ∈ s, Q ≠ P → Q.ord g = r Q := by
  classical
  obtain ⟨z, hz⟩ := IsLocalRing.residue_surjective (R := P.integers) y
  obtain ⟨g, hg⟩ := exists_forall_mem_ord_sub_eq (insert P s)
    (fun Q ↦ if Q = P then (z : F) else 0) (fun Q ↦ if Q = P then 1 else r Q)
  have hgP : P.ord (g - (z : F)) = 1 := by simpa using hg P (Finset.mem_insert_self P s)
  have hsub : g - (z : F) ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hmem : g ∈ P.integers := by
    have hrw : g = g - (z : F) + (z : F) := by ring
    rw [hrw]
    exact add_mem hsub z.2
  refine ⟨g, hmem, ?_, fun Q hQ hQP ↦ ?_⟩
  · have hne : g - (z : F) ≠ 0 := fun h ↦ by simp [h] at hgP
    have hvaluation : P.valuation (g - (z : F)) < 1 := by
      rw [P.valuation_eq_exp_neg_ord hne, hgP, ← WithZero.exp_zero (M := ℤ),
        WithZero.exp_lt_exp]
      norm_num
    have key : IsLocalRing.residue P.integers (⟨g, hmem⟩ - z) = 0 := by
      rw [P.residue_eq_zero_iff_valuation_lt_one]
      simpa only [AddSubgroupClass.coe_sub] using hvaluation
    rw [map_sub, sub_eq_zero] at key
    rw [key, hz]
  · simpa [hQP] using hg Q (Finset.mem_insert_of_mem hQ)

variable {P}

end Independence

section Residues

variable {ι : Type*} [Finite ι] {P : ι → Place k F}

end Residues

end TauCeti.Place
