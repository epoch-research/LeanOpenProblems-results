import Submission.Erdos975QuadraticAffineMean
import Submission.Erdos975EightMean

/-!
# Arbitrary affine families for the three radicands `-1`, `-2`, and `2`

For every nonzero integer `a` and every integer `b`, the congruence-root
arithmetic function of `(aX+b)²-d` has a strictly positive mean whenever
`d ∈ {-1,-2,2}`.  This includes arbitrary nonmonic slopes and all of their
bad primes; irreducibility or primitivity is not assumed.  The proof uses
only the elementary character identities and explicit finite-prime
corrections, not the general ideal-counting root-mean proof.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975AffineQuadraticFamilies

open Erdos975SourceAudit Erdos975QuadraticArithmetic Erdos975EightArithmetic Erdos975EightMean
open Erdos975ArithmeticMeanTransfer Erdos975QuadraticAffineBound
open Erdos975QuadraticCharacterInverse Erdos975QuadraticAffineMean

/-- The real quadratic character modulo 4 in the abstract coefficient API. -/
noncomputable def character4Data : RealQuadraticCoeff where
  coeff := chi4
  one := chi4_one
  mul := chi4_mul
  prime_cases := by
    intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    by_cases h2 : p = 2
    · right; right; simpa [h2] using chi4_two
    · rcases chi4_prime_odd_cases p h2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- Either primitive real quadratic character modulo 8 in the same API. -/
noncomputable def character8Data (negative : Bool) : RealQuadraticCoeff where
  coeff := chi8 negative
  one := chi8_one negative
  mul := chi8_mul negative
  prime_cases := by
    intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    by_cases h2 : p = 2
    · right; right; simpa [h2] using chi8_two negative
    · rcases chi8_prime_odd_cases negative p h2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- Uniform polynomial form, allowing arbitrary integer slopes and offsets. -/
noncomputable def affineSquare (d a b : ℤ) : ℤ[X] :=
  (C a * X + C b) ^ 2 - C d

lemma affinePrecomp_quadratic8 (negative : Bool) (a : ℕ) (b : ℤ) :
    affinePrecomp (quadratic negative) a b = affineSquare (radicand negative) (a : ℤ) b := by
  simp [affinePrecomp, quadratic, affineSquare]

lemma affinePrecomp_quadratic4 (a : ℕ) (b : ℤ) :
    affinePrecomp (X ^ 2 + 1 : ℤ[X]) a b = affineSquare (-1) (a : ℤ) b := by
  simp [affinePrecomp, affineSquare, sub_eq_add_neg]

lemma ioc_eq_icc (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- Both signs of 2, now with an arbitrary positive slope and arbitrary
integer offset. -/
theorem positive_natural_slope_eight (negative : Bool) (a : ℕ) (ha : 0 < a) (b : ℤ) :
    ∃ C > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N,
        polynomialRootCoeff (affineSquare (radicand negative) (a : ℤ) b) q) / (N : ℝ))
      atTop (𝓝 C) := by
  have hbase : Tendsto (fun N : ℕ ↦
      arithmeticSum (polynomialRootCoeff (quadratic negative)) N / (N : ℝ)) atTop
      (𝓝 (quadraticMean8 negative)) := by
    simpa only [arithmeticSum, ioc_eq_icc] using quadraticRoot8_mean negative
  have h := affine_positive_root_mean (character8Data negative) (quadratic negative) a b ha
    (rootCoeff_eq_squarefree_mul_chi8 negative) (quadraticMean8 negative)
      (quadraticMean8_pos negative) hbase
  simpa only [arithmeticSum, ioc_eq_icc, affinePrecomp_quadratic8] using h

/-- The original `X²+1` character supplies the third radicand. -/
theorem positive_natural_slope_four (a : ℕ) (ha : 0 < a) (b : ℤ) :
    ∃ C > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (affineSquare (-1) (a : ℤ) b) q) /
        (N : ℝ)) atTop (𝓝 C) := by
  have hbase : Tendsto (fun N : ℕ ↦
      arithmeticSum (polynomialRootCoeff (X ^ 2 + 1 : ℤ[X])) N / (N : ℝ)) atTop
      (𝓝 quadraticRootMean) := by
    simpa only [arithmeticSum, ioc_eq_icc] using quadraticRoot_mean
  have h := affine_positive_root_mean character4Data (X ^ 2 + 1 : ℤ[X]) a b ha
    rootCoeff_eq_squarefree_mul_chi4 quadraticRootMean quadraticRootMean_pos hbase
  simpa only [arithmeticSum, ioc_eq_icc, affinePrecomp_quadratic4] using h

/-- Negating both the slope and the offset leaves the polynomial unchanged. -/
lemma affineSquare_neg (d a b : ℤ) : affineSquare d (-a) b = affineSquare d a (-b) := by
  unfold affineSquare
  simp only [map_neg]
  ring

/-- All nonzero integral slopes, in the exact three-radicand range. -/
theorem affineSquare_positive_root_mean (d a b : ℤ) (ha : a ≠ 0)
    (hd : d = -1 ∨ d = -2 ∨ d = 2) :
    ∃ C > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (affineSquare d a b) q) / (N : ℝ))
      atTop (𝓝 C) := by
  have hnat (n : ℕ) (hn : 0 < n) (c : ℤ) :
      ∃ C > (0 : ℝ), Tendsto (fun N : ℕ ↦
        (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (affineSquare d (n : ℤ) c) q) / (N : ℝ))
        atTop (𝓝 C) := by
    rcases hd with rfl | rfl | rfl
    · exact positive_natural_slope_four n hn c
    · simpa [radicand] using positive_natural_slope_eight true n hn c
    · simpa [radicand] using positive_natural_slope_eight false n hn c
  cases a with
  | ofNat n =>
      have hn : 0 < n := Nat.pos_of_ne_zero (by simpa using ha)
      exact hnat n hn b
  | negSucc n =>
      have hn : 0 < n + 1 := by omega
      have h := hnat (n + 1) hn (-b)
      have hpoly : affineSquare d (Int.negSucc n) b = affineSquare d ((n + 1 : ℕ) : ℤ) (-b) := by
        simpa only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one] using
          affineSquare_neg d ((n + 1 : ℕ) : ℤ) b
      simpa only [hpoly] using h

#print axioms positive_natural_slope_eight
#print axioms positive_natural_slope_four
#print axioms affineSquare_positive_root_mean
end Erdos975AffineQuadraticFamilies
