import Submission.Erdos975QuadraticIdealComplete
import Submission.Erdos975DiscriminantCharacterMean

/-!
# Concrete checks of the two quadratic routes

`X²+X+1` has discriminant `-3`, so the complete ideal theorem applies to an
irreducible polynomial outside the three square classes covered by the
independent elementary character route.  The nonmonic polynomial
`2X²+2X+1` has discriminant `-4`, so it is covered by the character route
although its leading coefficient is not an integral square.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975QuadraticVerification

open Erdos975SourceAudit Erdos975DiscriminantRoots Erdos975DiscriminantCharacterMean
open Erdos975QuadraticIdealComplete

noncomputable def cyclotomicThree : ℤ[X] := X ^ 2 + X + 1
noncomputable def nonmonicGaussian : ℤ[X] := C 2 * X ^ 2 + C 2 * X + C 1

lemma cyclotomicThree_degree : cyclotomicThree.natDegree = 2 := by
  rw [cyclotomicThree, ← Polynomial.cyclotomic_three ℤ, Polynomial.natDegree_cyclotomic,
    Nat.totient_prime (by decide : Nat.Prime 3)]

lemma cyclotomicThree_irreducible : Irreducible cyclotomicThree := by
  rw [cyclotomicThree, ← Polynomial.cyclotomic_three ℤ]
  exact Polynomial.cyclotomic.irreducible (by decide)

lemma cyclotomicThree_discriminant : quadraticDiscriminant cyclotomicThree = -3 := by
  norm_num [quadraticDiscriminant, cyclotomicThree, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

/-- This test polynomial is outside the three previously verified
quadratic-character square classes. -/
theorem cyclotomicThree_outside_three_classes :
    ¬ ∃ d t : ℤ, (d = -1 ∨ d = -2 ∨ d = 2) ∧
      quadraticDiscriminant cyclotomicThree = d * t ^ 2 := by
  rintro ⟨d, t, hd, heq⟩
  rw [cyclotomicThree_discriminant] at heq
  rcases hd with rfl | rfl | rfl
  · have ht : t ≤ -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
    rcases ht with ht | ht | ht | ht | ht
    all_goals nlinarith [sq_nonneg (t - 2), sq_nonneg (t + 2)]
  · omega
  · nlinarith [sq_nonneg t]

/-- The full ideal theorem handles discriminant `-3`. -/
theorem cyclotomicThree_positive_root_card_mean :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N,
        (Nat.card {x : ZMod q // (cyclotomicThree.map
          (Int.castRingHom (ZMod q))).IsRoot x} : ℝ)) / (N : ℝ)) atTop (𝓝 c) :=
  irreducible_quadratic_root_card_positive_mean cyclotomicThree
    cyclotomicThree_degree cyclotomicThree_irreducible

lemma nonmonicGaussian_degree : nonmonicGaussian.natDegree = 2 := by
  exact Polynomial.natDegree_quadratic (by norm_num : (2 : ℤ) ≠ 0)

lemma nonmonicGaussian_discriminant : quadraticDiscriminant nonmonicGaussian = -4 := by
  norm_num [quadraticDiscriminant, nonmonicGaussian, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

/-- This example uses the character proof, with no irreducibility premise. -/
theorem nonmonicGaussian_positive_root_card_mean :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N,
        (Nat.card {x : ZMod q // (nonmonicGaussian.map
          (Int.castRingHom (ZMod q))).IsRoot x} : ℝ)) / (N : ℝ)) atTop (𝓝 c) := by
  apply quadratic_square_classes_positive_root_card_mean nonmonicGaussian
    nonmonicGaussian_degree (-1) 2 (by tauto) (by norm_num)
  norm_num [nonmonicGaussian_discriminant]

#print axioms cyclotomicThree_outside_three_classes
#print axioms cyclotomicThree_positive_root_card_mean
#print axioms nonmonicGaussian_positive_root_card_mean
end Erdos975QuadraticVerification
