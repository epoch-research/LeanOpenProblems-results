import Submission.Erdos975FiniteCharacterCorrection
import Submission.Erdos975AffineQuadraticFamilies
import Submission.Erdos975QuadraticDiscriminantLocal

/-!
# Positive means in three complete quadratic discriminant classes

Completion of the square proves that the root coefficients of a quadratic
with discriminant `d*t²` coincide with those of `X²-d` away from the prime
divisors of `2*A*t`.  The finite-character-correction theorem handles all
remaining primes.  Mathlib's resultant formula and an elementary root bound
supply absolute convergence at the bad primes.

The final result covers every degree-two integer polynomial with nonzero
discriminant in the square classes `-1`, `-2`, and `2`; no monicity,
primitivity, or irreducibility is required.  It uses the character proofs for
`X²+1`, `X²+2`, and `X²-2`, not the general ideal-counting root-mean theorem
or an admitted specification theorem.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975DiscriminantCharacterMean

open Erdos975SourceAudit Erdos975QuadraticArithmetic Erdos975EightArithmetic Erdos975EightMean
open Erdos975ArithmeticMeanTransfer Erdos975QuadraticCharacterInverse
open Erdos975QuadraticAffineMean Erdos975FiniteCharacterCorrection
open Erdos975DiscriminantRoots Erdos975AffineQuadraticFamilies
open Erdos975QuadraticDiscriminantLocal

/-- Generic square-class transfer.  An independently established positive
quadratic-character model for `X²-d` gives the same conclusion for every
quadratic with discriminant `d*t²`, including at all exceptional primes. -/
theorem quadratic_positive_mean_of_character_model
    (f : ℤ[X]) (hdeg : f.natDegree = 2) (d t : ℤ)
    (hd : d ≠ 0) (ht : t ≠ 0)
    (hdisc : quadraticDiscriminant f = d * t ^ 2)
    (χ : RealQuadraticCoeff)
    (hfactor : polynomialRootCoeff (X ^ 2 - C d : ℤ[X]) = squarefreeCoeff * χ.coeff)
    (M : ℝ) (hM : 0 < M)
    (hmean : Tendsto (fun N : ℕ ↦ arithmeticSum
      (polynomialRootCoeff (X ^ 2 - C d : ℤ[X])) N / (N : ℝ)) atTop (𝓝 M)) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      arithmeticSum (polynomialRootCoeff f) N / (N : ℝ)) atTop (𝓝 c) := by
  have hA : f.coeff 2 ≠ 0 := quadratic_leadingCoeff_ne_zero f hdeg
  have hdisc0 : quadraticDiscriminant f ≠ 0 := by
    rw [hdisc]
    exact mul_ne_zero hd (pow_ne_zero _ ht)
  let m : ℕ := (2 * f.coeff 2 * t).natAbs
  have hm : 0 < m := by
    apply Int.natAbs_pos.mpr
    exact mul_ne_zero (mul_ne_zero (by norm_num) hA) ht
  let S : Finset Nat.Primes := primeDivisors m
  refine finite_prime_positive_mean χ (polynomialRootCoeff f) S
    (polynomialRootCoeff_multiplicative f) (rootCoeff_nonneg f) ?_ ?_ M hM ?_
  · intro p
    exact quadratic_local_root_summable f hdeg hdisc0 p p.property
  · intro p hp k
    have hpndiv : ¬ (p : ℕ) ∣ m := by
      intro hdiv
      exact hp ((mem_primeDivisors m hm p).mpr hdiv)
    have hcop : m.Coprime (p : ℕ) := ((p.property.coprime_iff_not_dvd).mpr hpndiv).symm
    rw [← hfactor]
    exact quadratic_rootCoeff_eq_of_coprime f hdeg d t hdisc ((p : ℕ) ^ k)
      (hcop.pow_right k)
  · rwa [← hfactor]

/-- The three character models have positive means, uniformly formulated
with the radicand of `X²-d`. -/
lemma model_four_mean :
    Tendsto (fun N : ℕ ↦ arithmeticSum
      (polynomialRootCoeff (X ^ 2 - C (-1) : ℤ[X])) N / (N : ℝ))
      atTop (𝓝 quadraticRootMean) := by
  simpa only [arithmeticSum, ioc_eq_icc, map_neg, map_one, sub_neg_eq_add] using
    quadraticRoot_mean

lemma model_eight_mean (negative : Bool) :
    Tendsto (fun N : ℕ ↦ arithmeticSum
      (polynomialRootCoeff (X ^ 2 - C (radicand negative) : ℤ[X])) N / (N : ℝ))
      atTop (𝓝 (quadraticMean8 negative)) := by
  simpa only [arithmeticSum, ioc_eq_icc, quadratic] using quadraticRoot8_mean negative

/-- Every integer quadratic of nonzero discriminant in the three square
classes has a strictly positive root-count mean.  This statement allows
nonprimitive and hence reducible integer polynomials as well. -/
theorem quadratic_square_classes_positive_root_mean (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (d t : ℤ) (hd : d = -1 ∨ d = -2 ∨ d = 2) (ht : t ≠ 0)
    (hdisc : quadraticDiscriminant f = d * t ^ 2) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 c) := by
  have h : ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      arithmeticSum (polynomialRootCoeff f) N / (N : ℝ)) atTop (𝓝 c) := by
    rcases hd with rfl | rfl | rfl
    · apply quadratic_positive_mean_of_character_model f hdeg (-1) t (by norm_num) ht hdisc
        character4Data _ quadraticRootMean quadraticRootMean_pos model_four_mean
      simpa [character4Data, sub_eq_add_neg] using rootCoeff_eq_squarefree_mul_chi4
    · apply quadratic_positive_mean_of_character_model f hdeg (-2) t (by norm_num) ht hdisc
        (character8Data true) _ (quadraticMean8 true) (quadraticMean8_pos true) _
      · simpa [character8Data, quadratic, radicand] using rootCoeff_eq_squarefree_mul_chi8 true
      · simpa [radicand] using model_eight_mean true
    · apply quadratic_positive_mean_of_character_model f hdeg 2 t (by norm_num) ht hdisc
        (character8Data false) _ (quadraticMean8 false) (quadraticMean8_pos false) _
      · simpa [character8Data, quadratic, radicand] using rootCoeff_eq_squarefree_mul_chi8 false
      · simpa [radicand] using model_eight_mean false
  simpa only [arithmeticSum, ioc_eq_icc] using h

/-- The direct cardinality version, without the arithmetic-function wrapper. -/
theorem quadratic_square_classes_positive_root_card_mean (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (d t : ℤ) (hd : d = -1 ∨ d = -2 ∨ d = 2) (ht : t ≠ 0)
    (hdisc : quadraticDiscriminant f = d * t ^ 2) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N,
        (Nat.card {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).IsRoot x} : ℝ)) /
          (N : ℝ)) atTop (𝓝 c) := by
  obtain ⟨c, hc, hlim⟩ := quadratic_square_classes_positive_root_mean f hdeg d t hd ht hdisc
  refine ⟨c, hc, ?_⟩
  convert hlim using 1
  funext N
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
  simp [polynomialRootCoeff, hq0]

/-- The irreducible version needs no separate nonzero-witness hypothesis. -/
theorem irreducible_quadratic_square_class_root_card_mean (f : ℤ[X])
    (hdeg : f.natDegree = 2) (hirr : Irreducible f)
    (hclass : ∃ d t : ℤ, (d = -1 ∨ d = -2 ∨ d = 2) ∧
      quadraticDiscriminant f = d * t ^ 2) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N,
        (Nat.card {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).IsRoot x} : ℝ)) /
          (N : ℝ)) atTop (𝓝 c) := by
  obtain ⟨d, t, hd, hdisc⟩ := hclass
  have ht : t ≠ 0 := by
    intro h0
    apply irreducible_quadratic_discriminant_ne_zero f hdeg hirr
    simpa [h0] using hdisc
  exact quadratic_square_classes_positive_root_card_mean f hdeg d t hd ht hdisc

#print axioms quadratic_derivativeResultant
#print axioms quadratic_local_root_summable
#print axioms quadratic_positive_mean_of_character_model
#print axioms quadratic_square_classes_positive_root_mean
#print axioms quadratic_square_classes_positive_root_card_mean
#print axioms irreducible_quadratic_square_class_root_card_mean
end Erdos975DiscriminantCharacterMean
