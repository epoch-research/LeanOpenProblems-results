import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Submission.TauCeti.FieldTheory.FunctionField.Basic

/-!
# Derivations of one-variable function fields in characteristic zero

The map `k[X] → F` sending `X` to a transcendental element `t` factors through
`k(t)`: the first step is a localization and the second a separable algebraic
extension. Both steps are formally étale, so a `k`-derivation into `F` extends
uniquely from `k[X]` to `F`. In particular its value at `t` can be prescribed.
-/

namespace Erdos104.FFGlobalDeriv

open Polynomial IntermediateField KaehlerDifferential
open scoped nonZeroDivisors

/-- Restriction of derivations across a formally étale map is bijective. -/
theorem bijective_compAlgebraMap_of_formallyEtale (R S T M : Type*)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra.FormallyEtale S T] [AddCommGroup M]
    [Module R M] [Module S M] [Module T M]
    [IsScalarTower R S M] [IsScalarTower S T M] [IsScalarTower R T M] :
    Function.Bijective (fun δ : Derivation R T M => δ.compAlgebraMap S) := by
  let H := isBaseChange_of_formallyEtale R S T
  constructor
  · intro δ₁ δ₂ h
    apply (linearMapEquivDerivation R T).symm.injective
    change δ₁.liftKaehlerDifferential = δ₂.liftKaehlerDifferential
    apply H.algHom_ext'
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro s
    change δ₁.liftKaehlerDifferential (KaehlerDifferential.map R R S T (D R S s)) =
      δ₂.liftKaehlerDifferential (KaehlerDifferential.map R R S T (D R S s))
    rw [map_D, Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
    exact Derivation.congr_fun h s
  · intro d
    refine ⟨(H.lift d.liftKaehlerDifferential).compDer (D R T), Derivation.ext fun s => ?_⟩
    change H.lift d.liftKaehlerDifferential (D R T (algebraMap S T s)) = d s
    rw [← map_D R R S T, H.lift_eq, Derivation.liftKaehlerDifferential_comp_D]

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]

/-- If `F/k` has transcendence degree one, a `k`-derivation on `F` is determined
by its value at any transcendental `t`, and this value can be prescribed freely. -/
theorem bijective_eval_of_trdeg_eq_one (htr : Algebra.trdeg k F = 1) {t : F}
    (ht : Transcendental k t) : Function.Bijective (fun δ : Derivation k F F => δ t) := by
  let j : RatFunc k →ₐ[k] F := k⟮t⟯.val.comp (RatFunc.algEquivOfTranscendental t ht).toAlgHom
  let : Algebra (RatFunc k) F := j.toRingHom.toAlgebra
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algHom j
  let : Algebra k[X] F := ((algebraMap (RatFunc k) F).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  let : IsScalarTower k[X] (RatFunc k) F := .of_algebraMap_eq' rfl
  let : IsScalarTower k k[X] F := IsScalarTower.to₁₂₄ k k[X] (RatFunc k) F
  have hx : algebraMap k[X] F X = t := RatFunc.algEquivOfTranscendental_X t ht
  have : Algebra.IsAlgebraic (RatFunc k) F := by
    apply trdeg_eq_zero_iff.mp
    have h := lift_trdeg_add_eq k (RatFunc k) F
    rw [(TauCeti.IsFunctionField.ratFunc k).trdeg_eq_one, htr] at h
    simp only [Cardinal.lift_one, Cardinal.add_eq_left_iff, max_le_iff,
      not_le.mpr Cardinal.one_lt_aleph0, false_and, false_or, Cardinal.lift_eq_zero] at h
    exact h
  have : Algebra.FormallyEtale (RatFunc k) F := .of_isSeparable _ _
  have : Algebra.FormallyEtale k[X] (RatFunc k) := .of_isLocalization k[X]⁰
  have : Algebra.FormallyEtale k[X] F := .comp _ (RatFunc k) _
  have h := (mkDerivationEquiv (A := F) k).symm.bijective.comp
    (bijective_compAlgebraMap_of_formallyEtale k k[X] F F)
  change Function.Bijective (fun δ : Derivation k F F => δ (algebraMap k[X] F X)) at h
  rwa [hx] at h

/-- Evaluation at `t` gives a linear coordinate on the space of derivations. -/
noncomputable def evalLinearEquiv (htr : Algebra.trdeg k F = 1) {t : F}
    (ht : Transcendental k t) : Derivation k F F ≃ₗ[F] F :=
  LinearEquiv.ofBijective
    { toFun := fun δ => δ t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (bijective_eval_of_trdeg_eq_one htr ht)

@[simp] theorem evalLinearEquiv_apply (htr : Algebra.trdeg k F = 1) {t : F}
    (ht : Transcendental k t) (δ : Derivation k F F) : evalLinearEquiv htr ht δ = δ t := rfl

/-- Prescribe any value, not just one, at the chosen parameter. -/
theorem existsUnique_derivation_apply_eq (hF : TauCeti.IsFunctionField k F) {t : F}
    (ht : Transcendental k t) (a : F) : ∃! δ : Derivation k F F, δ t = a :=
  (bijective_eval_of_trdeg_eq_one hF.trdeg_eq_one ht).existsUnique a

/-- Every transcendental parameter admits a normalized derivative. -/
theorem exists_derivation_apply_eq_one (hF : TauCeti.IsFunctionField k F) {t : F}
    (ht : Transcendental k t) : ∃ δ : Derivation k F F, δ t = 1 :=
  (bijective_eval_of_trdeg_eq_one hF.trdeg_eq_one ht).surjective 1

/-- Every one-variable function field in characteristic zero has a nonzero derivation. -/
theorem exists_nonzero_derivation (hF : TauCeti.IsFunctionField k F) :
    ∃ δ : Derivation k F F, δ ≠ 0 := by
  obtain ⟨t, ht⟩ := hF.exists_transcendental
  obtain ⟨δ, hδ⟩ := exists_derivation_apply_eq_one hF ht
  exact ⟨δ, fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [h] using hδ.symm)⟩

/-- In any characteristic-zero field extension, derivations annihilate algebraic elements:
differentiate the minimal polynomial and use its separability. -/
theorem derivation_apply_eq_zero_of_isAlgebraic (δ : Derivation k F F) {f : F}
    (hf : IsAlgebraic k f) : δ f = 0 := by
  have hn := (minpoly.irreducible hf.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval k f)
  have hz := δ.map_aeval (minpoly k f) f
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left hn

/-- The constants of any nonzero derivation in transcendence degree one are precisely
the elements algebraic over `k`. No finite generation or algebraic closedness is required. -/
theorem derivation_apply_eq_zero_iff_isAlgebraic_of_trdeg_eq_one (htr : Algebra.trdeg k F = 1)
    {δ : Derivation k F F} (hδ : δ ≠ 0) (f : F) : δ f = 0 ↔ IsAlgebraic k f := by
  refine ⟨fun hz => ?_, derivation_apply_eq_zero_of_isAlgebraic δ⟩
  by_contra ht
  exact hδ ((bijective_eval_of_trdeg_eq_one htr ht).injective
    (show δ f = (0 : Derivation k F F) f from hz))

/-- Function-field version of the kernel description. -/
theorem derivation_apply_eq_zero_iff_isAlgebraic (hF : TauCeti.IsFunctionField k F)
    {δ : Derivation k F F} (hδ : δ ≠ 0) (f : F) : δ f = 0 ↔ IsAlgebraic k f :=
  derivation_apply_eq_zero_iff_isAlgebraic_of_trdeg_eq_one hF.trdeg_eq_one hδ f

/-- A single nonzero derivation detects every transcendental element. -/
theorem derivation_apply_ne_zero_iff_transcendental (hF : TauCeti.IsFunctionField k F)
    {δ : Derivation k F F} (hδ : δ ≠ 0) (f : F) : δ f ≠ 0 ↔ Transcendental k f :=
  not_congr (derivation_apply_eq_zero_iff_isAlgebraic hF hδ f)

/-- Over an algebraically closed base, the kernel is just the image of `k` itself. -/
theorem derivation_apply_eq_zero_iff_mem_range [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F)
    {δ : Derivation k F F} (hδ : δ ≠ 0) (f : F) : δ f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  rw [derivation_apply_eq_zero_iff_isAlgebraic hF hδ, ← mem_algebraicClosure_iff,
    (algebraicClosure k F).eq_bot_of_isAlgClosed_of_isAlgebraic, IntermediateField.mem_bot]

end Erdos104.FFGlobalDeriv
