import Submission.FunctionFieldHeightEquiv
import Submission.TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Function-field height on TauCeti places and divisors

The degree of the pole (or zero) divisor is the algebraic height, with residue-degree
weights even over non-algebraically-closed constants. Separately, the *unweighted* pole
sum is invariant by reindexing the places: this fact needs no function-field hypothesis.
-/

namespace FunctionFieldHeight

open TauCeti IntermediateField

variable {C K C' K' : Type*} [Field C] [Field K] [Algebra C K]
  [Field C'] [Field K'] [Algebra C' K']

/-- The weighted pole degree agrees with `height`, including for algebraic functions. -/
theorem degree_poles_eq_height (hK : IsFunctionField C K) (z : Kˣ) :
    Divisor.degree (Divisor.poles hK z) = (height C (z : K) : ℤ) := by
  classical
  by_cases hz : IsAlgebraic C (z : K)
  · simp [height, hz, Divisor.poles, Divisor.principal_eq_zero_of_isAlgebraic hK hz]
  · simpa only [height, if_neg hz] using Divisor.degree_poles hK z hz

/-- By the product formula, the same holds for the weighted zero degree. -/
theorem degree_zeros_eq_height (hK : IsFunctionField C K) (z : Kˣ) :
    Divisor.degree (Divisor.zeros hK z) = (height C (z : K) : ℤ) := by
  have h := Divisor.degree_principal hK z
  rw [← Divisor.zeros_sub_poles hK z, Divisor.degree_sub, sub_eq_zero] at h
  exact h.trans (degree_poles_eq_height hK z)

variable (e : C ≃+* C') (E : K ≃+* K')
  (comm : ∀ c, E (algebraMap C K c) = algebraMap C' K' (e c))

include comm

/-- Transport a one-variable function-field witness; no witness for the target is required. -/
theorem isFunctionField_map (hK : IsFunctionField C K) : IsFunctionField C' K' := by
  obtain ⟨t, ht, hf⟩ := hK
  refine ⟨E t, fun h ↦ ht ((isAlgebraic_map_iff e E comm t).mp h), Module.finite_of_finrank_pos ?_⟩
  rw [finrank_adjoinSimple_map e E comm]
  exact Module.finrank_pos

/-- Invariance of the actual pole-divisor degree. -/
theorem degree_poles_map (hK : IsFunctionField C K) (z : Kˣ) :
    Divisor.degree (Divisor.poles (isFunctionField_map e E comm hK) (Units.mapEquiv E.toMulEquiv z)) =
      Divisor.degree (Divisor.poles hK z) := by
  rw [degree_poles_eq_height, degree_poles_eq_height]
  exact congrArg Int.ofNat (height_map e E comm (z : K))

/-- Invariance of the actual zero-divisor degree. -/
theorem degree_zeros_map (hK : IsFunctionField C K) (z : Kˣ) :
    Divisor.degree (Divisor.zeros (isFunctionField_map e E comm hK) (Units.mapEquiv E.toMulEquiv z)) =
      Divisor.degree (Divisor.zeros hK z) := by
  rw [degree_zeros_eq_height, degree_zeros_eq_height]
  exact congrArg Int.ofNat (height_map e E comm (z : K))

private def pullPlace (Q : Place C' K') : Place C K where
  valuation := Q.valuation.comap E.toRingHom
  valuation_surjective := Q.valuation_surjective.comp E.surjective
  isTrivialOn := ⟨fun c hc ↦ by
    change Q.valuation (E (algebraMap C K c)) = 1
    rw [comm]
    exact Q.isTrivialOn.eq_one _ ((map_ne_zero e).2 hc)⟩

/-- Pullback along `E` permutes the normalized places (contravariantly). -/
def placeComapEquiv : Place C' K' ≃ Place C K where
  toFun := pullPlace e E comm
  invFun := pullPlace e.symm E.symm fun c ↦ E.injective (by simp [comm])
  left_inv Q := Place.ext (Valuation.ext fun x ↦ by
    change Q.valuation (E (E.symm x)) = Q.valuation x
    rw [E.apply_symm_apply])
  right_inv P := Place.ext (Valuation.ext fun x ↦ by
    change P.valuation (E.symm (E x)) = P.valuation x
    rw [E.symm_apply_apply])

@[simp] theorem ord_placeComapEquiv (Q : Place C' K') (s : K) :
    (placeComapEquiv e E comm Q).ord s = Q.ord (E s) := rfl

/-- Equality of the unweighted pole sums, including the totalized input `s = 0`. -/
theorem finsum_poleOrder_map (s : K) :
    (∑ᶠ Q : Place C' K', (-Q.ord (E s)).toNat) = ∑ᶠ P : Place C K, (-P.ord s).toNat :=
  finsum_eq_of_bijective _ (placeComapEquiv e E comm).bijective fun _ ↦ rfl

end FunctionFieldHeight
