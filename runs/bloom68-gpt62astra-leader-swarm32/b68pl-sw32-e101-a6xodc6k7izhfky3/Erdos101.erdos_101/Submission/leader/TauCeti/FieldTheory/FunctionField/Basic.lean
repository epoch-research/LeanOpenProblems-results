/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.NumberTheory.FunctionField

/-!
# Algebraic function fields of one variable

This file defines an algebraic function field intrinsically: no rational parameter is chosen.
It proves that every transcendental element is a valid parameter, compares the intrinsic notion
with Mathlib's chosen-parameter `FunctionField`, and characterizes it by finite generation and
transcendence degree one.

The definition and the independence-of-parameter result follow Stichtenoth, *Algebraic Function
Fields and Codes*, second edition, Definition 1.1.1 and Remark 1.1.2.

The proof of independence of the parameter adapts Mathlib's
`FunctionField.finiteDimensional_of_adjoin_transcendental` to the intrinsic predicate defined
here. No code from external formalizations is used.
-/

public section

noncomputable section

namespace TauCeti

open IntermediateField

universe u v

variable (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]

/-- A field `F` is an algebraic function field of one variable over `k` if it is finite over
`k(x)` for some element `x` transcendental over `k`.

Unlike Mathlib's `FunctionField`, this proposition does not depend on a chosen embedding of the
rational function field. It is intentionally an explicit proposition rather than a typeclass. -/
def IsFunctionField : Prop :=
  ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F

variable {k F}

namespace IsFunctionField

/-- An algebraic function field contains an element transcendental over its base field. -/
theorem exists_transcendental (hF : IsFunctionField k F) : ∃ x : F, Transcendental k x :=
  hF.imp fun _ hx ↦ hx.1

/-- Every transcendental element of an algebraic function field is a rational parameter: the
field is finite over the intermediate field it generates. -/
theorem finiteDimensional_adjoin (hF : IsFunctionField k F) {y : F}
    (hy : Transcendental k y) : FiniteDimensional k⟮y⟯ F := by
  obtain ⟨x, hx, hfinite⟩ := hF
  let Fyx := restrictScalars k k⟮y⟯⟮x⟯
  let Fxy := restrictScalars k k⟮x⟯⟮y⟯
  let : Algebra k⟮y⟯ Fyx := k⟮y⟯⟮x⟯.algebra
  let : Module k⟮y⟯ Fyx := Algebra.toModule
  let : SMul k⟮y⟯ Fyx := Algebra.toSMul
  let : Algebra k⟮x⟯ Fxy := k⟮x⟯⟮y⟯.algebra
  let : Module k⟮x⟯ Fxy := Algebra.toModule
  let : SMul k⟮x⟯ Fxy := Algebra.toSMul
  let : FiniteDimensional k⟮x⟯ F := hfinite
  have : Algebra.IsAlgebraic k⟮x⟯ F := Algebra.IsAlgebraic.of_finite k⟮x⟯ F
  have hx_over_y : IsAlgebraic k⟮y⟯ x :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton hx hy
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y)))
  have : FiniteDimensional k⟮y⟯ Fyx :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hx_over_y)
  have : FiniteDimensional Fyx F := by
    unfold Fyx
    rw [adjoin_simple_comm]
    have : IsScalarTower k⟮x⟯ Fxy F := isScalarTower_mid' k⟮x⟯⟮y⟯
    exact FiniteDimensional.right k⟮x⟯ Fxy F
  have : IsScalarTower k⟮y⟯ Fyx F := isScalarTower_mid' k⟮y⟯⟮x⟯
  exact FiniteDimensional.trans k⟮y⟯ Fyx F




end IsFunctionField

namespace Algebra




end Algebra

namespace IsFunctionField




end IsFunctionField




/-- With a chosen embedding of the rational function field, the intrinsic predicate agrees with
Mathlib's `FunctionField`. -/
theorem isFunctionField_iff_functionField [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] : IsFunctionField k F ↔ FunctionField k F := by
  let y : F := algebraMap (RatFunc k) F RatFunc.X
  have hy : Transcendental k y :=
    (transcendental_algebraMap_iff (R := k)
      (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr RatFunc.transcendental_X
  constructor
  · intro hF
    let : FiniteDimensional k⟮y⟯ F := hF.finiteDimensional_adjoin hy
    let e := RatFunc.algEquivOfTranscendental y hy
    have hpoly :
        (algebraMap (RatFunc k) F).comp (algebraMap (Polynomial k) (RatFunc k)) =
          (Polynomial.aeval y).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.coe_comp, Function.comp_apply, RatFunc.algebraMap_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
        rw [← RatFunc.algebraMap_eq_C]
        exact (IsScalarTower.algebraMap_apply k (RatFunc k) F c).symm
      · simp [y]
    have he (r : RatFunc k) : algebraMap (RatFunc k) F r = (e r : F) := by
      rw [RatFunc.algEquivOfTranscendental_apply]
      conv_lhs => rw [← RatFunc.num_div_denom r]
      rw [map_div₀]
      exact congrArg₂ (· / ·) (RingHom.congr_fun hpoly r.num) (RingHom.congr_fun hpoly r.denom)
    let b := Module.finBasis k⟮y⟯ F
    refine (b.mapCoeffs e.symm ?_).finiteDimensional_of_finite
    intro c z
    rw [Algebra.smul_def, Algebra.smul_def, he]
    congr 1
    exact congrArg (fun t : k⟮y⟯ ↦ (t : F)) (e.apply_symm_apply c)
  · intro hF
    let : FunctionField k F := hF
    exact ⟨y, hy, FunctionField.FiniteDimensional.adjoin_algebraMap_X⟩







end TauCeti
