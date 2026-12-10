/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Module
public import Submission.TC.Algebra.Polynomial.CommonXPower
public import Submission.TC.FieldTheory.FunctionField.Basic
public import Submission.TC.FieldTheory.FunctionField.Place.Basic
public import Submission.TC.FieldTheory.IntermediateField.Adjoin.Inv

public section

noncomputable section

open IntermediateField Polynomial

open scoped IntermediateField.algebraAdjoinAdjoin

namespace TauCeti

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

namespace Place

variable {P : Place k F}

@[simp] theorem residue_aeval_of_residue_eq_zero {t : P.integers}
    (ht : IsLocalRing.residue P.integers t = 0) (p : k[X]) :
    IsLocalRing.residue P.integers (aeval t p) =
      algebraMap k P.ResidueField (p.coeff 0) := by
  rw [aeval_def, Polynomial.hom_eval₂, ht, eval₂_at_zero]
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq]

private theorem linearIndependent_over_adjoin_of_linearIndependent_residue_of_ord_pos
    {x : F} (hx : 0 < P.ord x) {ι : Type*} {z : ι → P.integers}
    (hz : LinearIndependent k fun i ↦ IsLocalRing.residue P.integers (z i)) :
    LinearIndependent k⟮x⟯ fun i ↦ (z i : F) := by
  classical
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hxmem : x ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hx.le
  have ht : IsLocalRing.residue P.integers ⟨x, hxmem⟩ = 0 :=
    (P.residue_eq_zero_iff_ord_pos hx0).mpr hx
  have hxtr : Transcendental k x := P.transcendental_of_ord_ne_zero hx.ne'
  have hinj : Function.Injective (aeval x : k[X] →ₐ[k] F) := transcendental_iff_injective.mp hxtr
  -- The coercion `𝒪_P → F` as a `k`-algebra map, used to move relations between `F` and `𝒪_P`.
  have hcoe : ∀ (p : k[X]), ((aeval (⟨x, hxmem⟩ : P.integers) p : P.integers) : F) =
      aeval x p := fun p ↦ by
    have := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k P.integers F)
      (⟨x, hxmem⟩ : P.integers) p
    simpa using this.symm
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k {x}) k⟮x⟯]
  rw [linearIndependent_iff']
  intro s g hsum i₀ hi₀
  by_contra hg0
  -- Write the coefficients as polynomials in `x`.
  have hrange : ∀ y : F, y ∈ Algebra.adjoin k ({x} : Set F) → ∃ p : k[X], aeval x p = y := by
    intro y hy
    rwa [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hy
  choose p hp using fun i ↦ hrange (g i : F) (g i).2
  -- The same identity read through the structure map of the subalgebra, which is how the
  -- coefficients appear in the relation `hsum`.
  have hpa : ∀ i, algebraMap (Algebra.adjoin k ({x} : Set F)) F (g i) = aeval x (p i) :=
    fun i ↦ by rw [Subalgebra.algebraMap_apply]; exact (hp i).symm
  have hpzero : ∀ i, p i = 0 ↔ g i = 0 := by
    intro i
    rw [← hinj.eq_iff, map_zero, hp i, ZeroMemClass.coe_eq_zero]
  obtain ⟨m, q, hfactor, j, hjs, hqj⟩ := Polynomial.exists_common_X_pow_factor s p
    ⟨i₀, hi₀, fun h ↦ hg0 ((hpzero i₀).mp h)⟩
  -- The relation, with the common factor `x ^ m` removed, lives in `𝒪_P`.
  have hsumF : ∑ i ∈ s, aeval x (q i) * (z i : F) = 0 := by
    have hx0' : (x : F) ^ m ≠ 0 := pow_ne_zero _ hx0
    refine mul_left_cancel₀ hx0' ?_
    rw [Finset.mul_sum, mul_zero]
    rw [← hsum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Algebra.smul_def, hpa i, hfactor i hi]
    simp [mul_assoc]
  have hsumO : ∑ i ∈ s, aeval (⟨x, hxmem⟩ : P.integers) (q i) * z i = 0 := by
    apply Subtype.ext
    push_cast
    simpa [hcoe] using hsumF
  -- Reducing modulo the maximal ideal turns it into a `k`-relation between the residues.
  have hres : ∑ i ∈ s, (q i).coeff 0 • IsLocalRing.residue P.integers (z i) = 0 := by
    have := congrArg (IsLocalRing.residue P.integers) hsumO
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, residue_aeval_of_residue_eq_zero ht, Algebra.smul_def]
  have := linearIndependent_iff'.mp hz s (fun i ↦ (q i).coeff 0) hres j hjs
  exact hqj this

theorem linearIndependent_over_adjoin_of_linearIndependent_residue {x : F} (hx : P.ord x ≠ 0)
    {ι : Type*} {z : ι → P.integers}
    (hz : LinearIndependent k fun i ↦ IsLocalRing.residue P.integers (z i)) :
    LinearIndependent k⟮x⟯ fun i ↦ (z i : F) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · -- A pole of `x` at `P` is a zero of `x⁻¹`, and `k⟮x⁻¹⟯ = k⟮x⟯`.
    have hinv : 0 < P.ord x⁻¹ := by rw [P.ord_inv]; omega
    rw [← IntermediateField.adjoin_simple_inv (K := k) x]
    exact linearIndependent_over_adjoin_of_linearIndependent_residue_of_ord_pos hinv hz
  · exact linearIndependent_over_adjoin_of_linearIndependent_residue_of_ord_pos hpos hz

variable (P) in

theorem rank_residueField_le_finrank_over_adjoin {x : F} (hx : P.ord x ≠ 0)
    [FiniteDimensional k⟮x⟯ F] :
    Module.rank k P.ResidueField ≤ (Module.finrank k⟮x⟯ F : Cardinal) := by
  refine rank_le fun s hs ↦ ?_
  choose z hz using fun i : s ↦ IsLocalRing.residue_surjective (i : P.ResidueField)
  have hz' : LinearIndependent k fun i : s ↦ IsLocalRing.residue P.integers (z i) := by
    simpa only [hz] using hs
  simpa using
    (linearIndependent_over_adjoin_of_linearIndependent_residue hx hz').fintype_card_le_finrank

variable (P) in

theorem finiteDimensional_residueField_of_ord_ne_zero {x : F} (hx : P.ord x ≠ 0)
    [FiniteDimensional k⟮x⟯ F] : FiniteDimensional k P.ResidueField :=
  Module.rank_lt_aleph0_iff.mp
    ((rank_residueField_le_finrank_over_adjoin P hx).trans_lt Cardinal.natCast_lt_aleph0)

variable (P) in

theorem finiteDimensional_residueField (hF : IsFunctionField k F) :
    FiniteDimensional k P.ResidueField := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  rw [P.isUniformizer_iff_ord_eq_one] at ht
  have : FiniteDimensional k⟮t⟯ F :=
    hF.finiteDimensional_adjoin (P.transcendental_of_ord_ne_zero (by omega))
  exact P.finiteDimensional_residueField_of_ord_ne_zero (x := t) (by omega)

variable (P) in

theorem one_le_degree_of_isFunctionField (hF : IsFunctionField k F) : 1 ≤ P.degree := by
  let _ := P.finiteDimensional_residueField hF
  exact P.one_le_degree

variable (P) in

theorem degree_eq_one_of_isAlgClosed_of_isFunctionField [IsAlgClosed k]
    (hF : IsFunctionField k F) : P.degree = 1 := by
  let _ := P.finiteDimensional_residueField hF
  exact P.degree_eq_one_of_isAlgClosed_of_isIntegral

end Place

end TauCeti
