import Submission.SMT21.WronskianProximity104
import Submission.FF19.DerivOrd

/-! # Derivative bounds for the function-field Wronskian

We use the same `AtLeast`, `poles0`, and `height0` as `fixed_proximity`.
The support of the derivative divisor includes *all* exceptional places for exact
order drop, not just the places with positive denominator-clearing cost.
-/

open TauCeti
open scoped BigOperators

namespace Erdos104.Wronskian

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [IsAlgClosed K] [CharZero K] [CharZero F]
variable (H : IsFunctionField K F) (D : Derivation K F F)
include H

/-- Before taking degrees, keep the stronger bound `-B P` for integral inputs,
including at exceptional places. -/
private theorem exists_local_deriv_divisor {t : F} (ht : D t = 1) :
    ∃ B : Divisor K F, 0 ≤ B ∧
      (∀ (P : Place K F) l x, AtLeast P.valuation l x →
        AtLeast P.valuation (l - (1 + B P)) (D x)) ∧
      (∀ (P : Place K F) x, AtLeast P.valuation 0 x → AtLeast P.valuation (-B P) (D x)) ∧
      ∀ P ∉ B.support, ∀ f : F, P.ord f ≠ 0 → D f ≠ 0 ∧ P.ord (D f) = P.ord f - 1 := by
  classical
  obtain ⟨c, S, hc, hout, hlow, hint, hexact⟩ := FF19.exists_derivative_estimates H D ht
  let B : Divisor K F := onPlaces S (fun P => max (c P) 1)
  have hcB (P : Place K F) : c P ≤ B P := by
    simp only [B, onPlaces_apply]
    split_ifs with hp
    · exact le_max_left ..
    · exact (hout P hp).le
  have hS : S ⊆ B.support := by
    intro P hp
    apply Finsupp.mem_support_iff.mpr
    simp only [B, onPlaces_apply, if_pos hp]
    omega
  refine ⟨B, fun P => (hc P).trans (hcB P), ?_, ?_, fun P hp => hexact P (fun h => hp (hS h))⟩
  · intro P l x hx
    rw [atLeast_iff_ord] at hx ⊢
    rcases hx with rfl | hx
    · simp
    · exact (hlow P x).mono (by have := hcB P; omega)
  · intro P x hx
    exact (atLeast_iff_ord ..).2 ((hint P x hx).mono (neg_le_neg (hcB P)))

/-- One effective divisor controls the Wronskian derivative losses, the exceptional
set for exact order drop, and the additive error in the derivative height bound. -/
theorem exists_deriv_divisor {t : F} (ht : D t = 1) :
    ∃ B : Divisor K F, 0 ≤ B ∧
      (∀ (P : Place K F) l x, AtLeast P.valuation l x →
        AtLeast P.valuation (l - (1 + B P)) (D x)) ∧
      (∀ P ∉ B.support, ∀ x, AtLeast P.valuation 0 x → AtLeast P.valuation 0 (D x)) ∧
      (∀ P ∉ B.support, ∀ f : F, P.ord f ≠ 0 → D f ≠ 0 ∧ P.ord (D f) = P.ord f - 1) ∧
      ∀ x : F, height0 H (D x) ≤ 2 * height0 H x + Divisor.degree B := by
  obtain ⟨B, hB, hD, hint, hexact⟩ := exists_local_deriv_divisor H D ht
  refine ⟨B, hB, hD, ?_, hexact, ?_⟩
  · intro P hP x hx
    simpa only [Finsupp.notMem_support_iff.mp hP, neg_zero] using hint P x hx
  · intro x
    have hdiv : poles0 H (D x) ≤ poles0 H x + poles0 H x + B := by
      intro P
      simp only [Finsupp.add_apply, poles0_apply]
      have hb : 0 ≤ B P := hB P
      by_cases hz : D x = 0
      · simp only [hz, P.ord_zero, neg_zero, max_self]; omega
      by_cases h : 0 ≤ P.ord x
      · have hi := hint P x ((atLeast_iff_ord ..).2 (.inr h))
        have := ((atLeast_iff_ord ..).1 hi).resolve_left hz
        omega
      · -- At a pole, the extra unit of order loss is paid for by its multiplicity.
        have hl := hD P (P.ord x) x ((atLeast_iff_ord ..).2 (.inr le_rfl))
        have := ((atLeast_iff_ord ..).1 hl).resolve_left hz
        omega
    simpa only [height0, Divisor.degree_add, two_mul] using Divisor.degree_le_of_le hdiv

open scoped IntermediateField

/-- The kernel of a normalized derivation is contained in the base field. A
transcendental element in the kernel would be separating, so its differential
would span all differentials, forcing `D t = 0`. -/
theorem exists_algebraMap_eq_of_deriv_eq_zero {t : F} (ht : D t = 1) (x : F) (hx : D x = 0) :
    ∃ c : K, algebraMap K F c = x := by
  apply IntermediateField.mem_bot.mp
  rw [← IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F),
    mem_algebraicClosure_iff]
  by_contra h
  let : FiniteDimensional K⟮x⟯ F := H.finiteDimensional_adjoin h
  have he := congrArg D.liftKaehlerDifferential (derivativeOfSeparating_smul_D h t)
  simp [Derivation.liftKaehlerDifferential_comp_D, hx, ht] at he

/-- `fixed_proximity` for a given normalized derivation, without any separate
kernel, finite-pole, or local regularity assumptions. -/
theorem fixed_proximity_of_deriv_one {t : F} (ht : D t = 1)
    {q : ℕ} (a : Fin q → F) (S : Finset (Place K F)) :
    ∃ C : ℤ, ∀ f : F, C < height0 H f → ∀ pick : Place K F → Fin q,
      ∑ P ∈ S, max (P.ord (f - a (pick P))) 0 ≤ 3 * height0 H f + C := by
  obtain ⟨B, hB, hD, hreg, _, _⟩ := exists_deriv_divisor H D ht
  exact fixed_proximity H D (exists_algebraMap_eq_of_deriv_eq_zero H D ht) B hB hD hreg a S

/-- The fixed-place estimate with the normalized derivation supplied by a
separating element of the function field. -/
theorem fixed_proximity_of_functionField {q : ℕ} (a : Fin q → F) (S : Finset (Place K F)) :
    ∃ C : ℤ, ∀ f : F, C < height0 H f → ∀ pick : Place K F → Fin q,
      ∑ P ∈ S, max (P.ord (f - a (pick P))) 0 ≤ 3 * height0 H f + C := by
  obtain ⟨t, ht⟩ := H.exists_transcendental
  let : FiniteDimensional K⟮t⟯ F := H.finiteDimensional_adjoin ht
  exact fixed_proximity_of_deriv_one H (derivativeOfSeparating ht)
    (derivativeOfSeparating_self ht) a S

end Erdos104.Wronskian
