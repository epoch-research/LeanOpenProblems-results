import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# A uniform polynomial relation for a rational parametrization

A family of rational functions in fewer parameters than outputs satisfies a nonzero
polynomial relation. By finding the relation in the localization at the common denominator,
we obtain the same relation for every specialization where that denominator does not vanish.
-/

namespace Erdos571.Lower

open MvPolynomial

universe u v w t

/-- There is one nonzero polynomial over `K` that vanishes on every specialization of
`(A i / B)ᵢ` over every extension field of `K`, provided there are more outputs than inputs. -/
theorem exists_polynomial_relation
    {K : Type u} [Field K] {U : Type v} {W : Type w} [Fintype U] [Fintype W]
    (hcard : Fintype.card U < Fintype.card W) (A : W → MvPolynomial U K) (B : MvPolynomial U K) :
    ∃ P : MvPolynomial W K, P ≠ 0 ∧
      ∀ (L : Type t) [Field L] [Algebra K L] (x : U → L) (y : W → L),
        aeval x B ≠ 0 → (∀ i, y i * aeval x B = aeval x (A i)) → aeval y P = 0 := by
  classical
  by_cases hB : B = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    intro L _ _ x y hx
    simp [hB] at hx
  let S := Localization.Away B
  have : IsDomain S := IsLocalization.Away.isDomain (S := S) hB
  have : FaithfulSMul (MvPolynomial U K) S :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hB))
  have : Algebra.IsAlgebraic (MvPolynomial U K) S :=
    IsLocalization.isAlgebraic S (Submonoid.powers B)
  let f : W → S := fun i ↦
    IsLocalization.mk' S (A i) (⟨B, Submonoid.mem_powers B⟩ : Submonoid.powers B)
  have hmul (i : W) : f i * algebraMap (MvPolynomial U K) S B = algebraMap _ S (A i) :=
    IsLocalization.mk'_spec_mk S (A i) B (Submonoid.mem_powers B)
  -- Localizing preserves the transcendence basis consisting of the input variables.
  have hbasis := (IsTranscendenceBasis.mvPolynomial U K).algebraMap_comp (A := S)
  have hdeg : Algebra.trdeg K S = (Fintype.card U : Cardinal) := by
    simpa using hbasis.lift_cardinalMk_eq_trdeg.symm
  have hdep : ¬ AlgebraicIndependent K f := by
    intro hi
    exact hcard.not_ge (by simpa [hdeg] using hi.lift_cardinalMk_le_trdeg)
  obtain ⟨P, hn⟩ := not_forall.mp (algebraicIndependent_iff.not.mp hdep)
  obtain ⟨hrel, hP⟩ := Classical.not_imp.mp hn
  refine ⟨P, hP, ?_⟩
  intro L _ _ x y hx hy
  have hu : IsUnit (aeval x B) := isUnit_iff_ne_zero.mpr hx
  let φ : S →ₐ[K] L := IsLocalization.Away.liftAlgHom (f := aeval x) B hu
  have hφ (a : MvPolynomial U K) : φ (algebraMap _ S a) = aeval x a :=
    IsLocalization.Away.lift_eq B hu a
  have hfy : (fun i ↦ φ (f i)) = y := by
    funext i
    apply mul_right_cancel₀ hx
    rw [hy i, ← hφ B, ← hφ (A i), ← map_mul, hmul]
  rw [← hfy, ← comp_aeval_apply f φ, hrel, map_zero]

end Erdos571.Lower
