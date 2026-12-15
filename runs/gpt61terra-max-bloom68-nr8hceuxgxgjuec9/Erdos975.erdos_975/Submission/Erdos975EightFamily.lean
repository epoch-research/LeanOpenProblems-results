import Submission.Erdos975EightMean

/-!
# Infinite families from the quadratic characters modulo eight

Integer translations induce explicit bijections on each `ZMod q`; hence
`(X+b)²−2` and `(X+b)²+2` have the same strictly positive root means as the
corresponding base polynomial, for every integer `b`.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975EightFamily

open Erdos975SourceAudit Erdos975EightArithmetic Erdos975EightMean

/-- Translate the input of either quadratic by an arbitrary integer. -/
noncomputable def translatedQuadratic (negative : Bool) (b : ℤ) : ℤ[X] :=
  (quadratic negative).comp (X + C b)

lemma translatedQuadratic_eval (negative : Bool) (b : ℤ) (q : ℕ) (x : ZMod q) :
    ((translatedQuadratic negative b).map (Int.castRingHom (ZMod q))).eval x =
      ((quadratic negative).map (Int.castRingHom (ZMod q))).eval (x + (b : ZMod q)) := by
  simp [translatedQuadratic, Polynomial.map_comp, Polynomial.eval_comp]

/-- Translation is a root-set equivalence at every modulus. -/
noncomputable def translatedRootsEquiv (negative : Bool) (b : ℤ) (q : ℕ) :
    {x : ZMod q // ((translatedQuadratic negative b).map
      (Int.castRingHom (ZMod q))).IsRoot x} ≃
    {x : ZMod q // ((quadratic negative).map
      (Int.castRingHom (ZMod q))).IsRoot x} :=
  (Equiv.addRight (b : ZMod q)).subtypeEquiv (fun x ↦ by
    change ((translatedQuadratic negative b).map (Int.castRingHom (ZMod q))).eval x = 0 ↔
      ((quadratic negative).map (Int.castRingHom (ZMod q))).eval (x + (b : ZMod q)) = 0
    rw [translatedQuadratic_eval])

/-- Identical coefficients include the conventional zero term. -/
theorem translated_rootCoeff_eq (negative : Bool) (b : ℤ) :
    polynomialRootCoeff (translatedQuadratic negative b) = polynomialRootCoeff (quadratic negative) := by
  ext q
  by_cases hq : q = 0
  · simp [hq]
  · have hc := Nat.card_congr (translatedRootsEquiv negative b q)
    simpa [polynomialRootCoeff, hq] using congrArg (fun n : ℕ ↦ (n : ℝ)) hc

/-- Exact positive mean for all integer translates of either quadratic. -/
theorem translated_root_mean (negative : Bool) (b : ℤ) :
    Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (translatedQuadratic negative b) q) / (N : ℝ))
      atTop (𝓝 (quadraticMean8 negative)) := by
  simpa only [translated_rootCoeff_eq] using quadraticRoot8_mean negative

/-- Existential version, without any local or irreducibility hypothesis. -/
theorem translated_root_mean_positive (negative : Bool) (b : ℤ) :
    ∃ C > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (translatedQuadratic negative b) q) / (N : ℝ))
      atTop (𝓝 C) :=
  ⟨quadraticMean8 negative, quadraticMean8_pos negative, translated_root_mean negative b⟩

#print axioms translated_rootCoeff_eq
#print axioms translated_root_mean
#print axioms translated_root_mean_positive
end Erdos975EightFamily
