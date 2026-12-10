import Submission.Proof.Height
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Algebra.Polynomial.Derivation

/-!
# Derivations in a function-field parameter

Evaluation at a separating parameter identifies `Derivation k F F` with `F`.
This uses formally étale base change, both for localization and for passage to a
separable algebraic field extension. The clock is a *single element of the field*;
only the auxiliary uniformizer depends on the place.
-/

namespace Audit104.LocalDeriv
noncomputable section
open Audit104.Height Polynomial IntermediateField

section Etale
open KaehlerDifferential
variable (k A B : Type*) [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [Algebra.FormallyEtale A B]

/-- Unique extension with values in `B`, including non-finite formally étale extensions. -/
theorem restriction_bijective :
    Function.Bijective (fun d : Derivation k B B ↦ d.compAlgebraMap A) := by
  let H := isBaseChange_of_formallyEtale k A B
  constructor
  · intro d e he
    have h : d.liftKaehlerDifferential = e.liftKaehlerDifferential := by
      apply H.algHom_ext'
      apply Derivation.liftKaehlerDifferential_unique
      apply Derivation.ext
      intro a
      change d.liftKaehlerDifferential (KaehlerDifferential.map k k A B (D k A a)) =
        e.liftKaehlerDifferential (KaehlerDifferential.map k k A B (D k A a))
      simp only [map_D, Derivation.liftKaehlerDifferential_comp_D]
      exact Derivation.congr_fun he a
    exact Derivation.ext fun b ↦ by
      simpa only [Derivation.liftKaehlerDifferential_comp_D] using
        DFunLike.congr_fun h (D k B b)
  · intro d
    use (H.lift d.liftKaehlerDifferential).compDer (D k B)
    apply Derivation.ext
    intro a
    change H.lift d.liftKaehlerDifferential (D k B (algebraMap A B a)) = _
    rw [← map_D k k A B, H.lift_eq, Derivation.liftKaehlerDifferential_comp_D]
end Etale

section Extension
variable {k A : Type*} (B : Type*) [CommRing k] [Field A] [Field B]
  [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [Algebra.IsSeparable A B]

private theorem restriction_field_bijective :
    Function.Bijective (fun d : Derivation k B B ↦ d.compAlgebraMap A) := by
  have := Algebra.FormallyEtale.of_isSeparable A B
  exact restriction_bijective k A B

/-- Extend an actual `k`-derivation through a separable algebraic field extension,
without requiring finite degree. -/
def extendSeparable (d : Derivation k A A) : Derivation k B B :=
  ((restriction_field_bijective (k := k) (A := A) B).2 ((Algebra.linearMap A B).compDer d)).choose

@[simp] theorem extendSeparable_algebraMap (d : Derivation k A A) (a : A) :
    extendSeparable B d (algebraMap A B a) = algebraMap A B (d a) :=
  Derivation.congr_fun (((restriction_field_bijective (k := k) (A := A) B).2
    ((Algebra.linearMap A B).compDer d)).choose_spec) a
end Extension

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Even for an arbitrary separable algebraic extension of `k(t)`, no derivation
on `F` has to be supplied: its value on `t` may be prescribed uniquely. -/
theorem eval_bijective_of_isSeparable {t : F} (ht : Transcendental k t)
    [Algebra.IsSeparable k⟮t⟯ F] : Function.Bijective (fun d : Derivation k F F ↦ d t) := by
  let K := k⟮t⟯
  let : Algebra k[X] K := (aeval (AdjoinSimple.gen k t)).toRingHom.toAlgebra
  let : Algebra k[X] F := (aeval t).toRingHom.toAlgebra
  let e : RatFunc k ≃ₐ[k[X]] K :=
    AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental t ht).toRingEquiv)
      (RatFunc.algEquivOfTranscendental_algebraMap t ht)
  have : IsFractionRing k[X] K := IsFractionRing.of_algEquiv e
  have : IsScalarTower k[X] K F := .of_algebraMap_eq fun p ↦
    aeval_algebraMap_apply F (AdjoinSimple.gen k t) p
  have : IsScalarTower k k[X] F := .of_algebraMap_eq fun c ↦ (aeval_C t c).symm
  have : Algebra.FormallyEtale k[X] K := Algebra.FormallyEtale.of_isLocalization
    (nonZeroDivisors k[X])
  have : Algebra.FormallyEtale K F := Algebra.FormallyEtale.of_isSeparable K F
  have : Algebra.FormallyEtale k[X] F := Algebra.FormallyEtale.comp k[X] K F
  have h := (Polynomial.mkDerivationEquiv (A := F) k).symm.bijective.comp
    (restriction_bijective k k[X] F)
  change Function.Bijective (fun d : Derivation k F F ↦ d (aeval t X)) at h
  simpa only [aeval_X] using h

/-- Change of parameter requires only separable algebraicity over `k(t)` and the
indicated normalizations; in particular the field extension need not be simple. -/
theorem compare_of_isSeparable {x t : F} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]
    (dx dt : Derivation k F F) (hx : dx x = 1) (hd : dt t = 1) :
    dx t ≠ 0 ∧ ∀ f : F, dt f = dx f / dx t := by
  have he : dx = dx t • dt := (eval_bijective_of_isSeparable ht).1 (by simp [hd])
  have h (f : F) : dx f = dx t * dt f := Derivation.congr_fun he f
  have hn : dx t ≠ 0 := fun hz ↦ by simpa [hx, hz] using h x
  exact ⟨hn, fun f ↦ (eq_div_iff hn).mpr (by rw [mul_comm]; exact (h f).symm)⟩

/-- A normalized local parameter, chosen from the actual surjectivity of the place. -/
def uniformizer (P : Place k F) : F := (P.ord_surjective 1).choose

@[simp] theorem ord_uniformizer (P : Place k F) : P.ord (uniformizer P) = 1 :=
  (P.ord_surjective 1).choose_spec

theorem transcendental_of_ord_ne_zero (P : Place k F) {x : F} (hx : P.ord x ≠ 0) :
    Transcendental k x := fun ha ↦ hx (P.ord_eq_zero_of_isAlgebraic ha)

theorem uniformizer_transcendental (P : Place k F) : Transcendental k (uniformizer P) :=
  transcendental_of_ord_ne_zero P (by rw [ord_uniformizer]; decide)

variable (k F) [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

/-- The distinguished base variable as an element of `F`, fixed across all places. -/
def clock : F := algebraMap (RatFunc k) F RatFunc.X

theorem clock_transcendental : Transcendental k (clock k F) :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).2 RatFunc.transcendental_X

variable {F} [CharZero k] [FunctionField k F]

theorem eval_bijective {t : F} (ht : Transcendental k t) :
    Function.Bijective (fun d : Derivation k F F ↦ d t) := by
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  exact eval_bijective_of_isSeparable ht

/-- Differentiation in the indicated (not necessarily unramified) parameter. -/
def paramDeriv {t : F} (ht : Transcendental k t) : Derivation k F F :=
  ((eval_bijective k ht).surjective 1).choose

@[simp] theorem paramDeriv_self {t : F} (ht : Transcendental k t) : paramDeriv k ht t = 1 :=
  ((eval_bijective k ht).surjective 1).choose_spec

/-- The chain rule on the whole function field, not just on rational functions in `t`. -/
theorem eq_smul_paramDeriv (d : Derivation k F F) {t : F} (ht : Transcendental k t) :
    d = d t • paramDeriv k ht := (eval_bijective k ht).injective (by simp)

theorem compare_paramDeriv {x t : F} (hx : Transcendental k x) (ht : Transcendental k t) :
    paramDeriv k hx t ≠ 0 ∧ ∀ f : F, paramDeriv k ht f = paramDeriv k hx f / paramDeriv k hx t := by
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  exact compare_of_isSeparable ht _ _ (paramDeriv_self k hx) (paramDeriv_self k ht)

/-- Differentiation in the chosen order-one uniformizer at `P`. -/
abbrev localDeriv (P : Place k F) : Derivation k F F := paramDeriv k (uniformizer_transcendental P)

@[simp] theorem localDeriv_uniformizer (P : Place k F) : localDeriv k P (uniformizer P) = 1 :=
  paramDeriv_self k _

variable (F) in
/-- Differentiation in the original base clock. It is independent of `P`. -/
abbrev clockDeriv : Derivation k F F := paramDeriv k (clock_transcendental k F)

/-- Compatibility on every base rational function, not only on `X`. -/
theorem clockDeriv_algebraMap (r : RatFunc k) :
    clockDeriv k F (algebraMap (RatFunc k) F r) = algebraMap (RatFunc k) F (clockDeriv k (RatFunc k) r) := by
  let d := clockDeriv k (RatFunc k)
  have hd : d RatFunc.X = 1 := paramDeriv_self k (clock_transcendental k (RatFunc k))
  have he : clockDeriv k F = extendSeparable F d := (eval_bijective k (clock_transcendental k F)).1 (by
    change clockDeriv k F (clock k F) = extendSeparable F d (algebraMap _ F RatFunc.X)
    rw [extendSeparable_algebraMap, hd, map_one, paramDeriv_self])
  rw [he, extendSeparable_algebraMap]

/-- All local computations recover the *same* base derivation by this quotient. -/
theorem clockDeriv_eq_div (P : Place k F) (f : F) :
    clockDeriv k F f = localDeriv k P f / localDeriv k P (clock k F) :=
  (compare_paramDeriv k (uniformizer_transcendental P) (clock_transcendental k F)).2 f

end
end Audit104.LocalDeriv
