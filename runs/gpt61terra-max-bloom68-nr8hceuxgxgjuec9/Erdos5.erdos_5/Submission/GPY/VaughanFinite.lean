import Submission.GPY.VaughanTypeI
import Submission.GPY.CharacterFamily
import Submission.GPY.VaughanReduction

/-!
# Finite maximal decomposition of the Vaughan mean

This file defines the maximal primitive-character mean of an arbitrary real
arithmetic function, proves its subadditivity, and applies the exact Vaughan
identity to split the von Mangoldt mean into the five pieces used by the
large-sieve argument.  No analytic bound is assumed.
-/

open Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

set_option maxHeartbeats 1500000

namespace GPY.VaughanFinite

open GPY.CharacterConvolution GPY.CharacterFamily GPY.BilinearLargeSieve
open GPY.VaughanIdentity GPY.VaughanTypeI
open GPY.PrimePowersCharacters GPY.VaughanReduction GPY.PrefixHarmonic
open GPY.HyperbolaIdentity

/-- The maximum of the norms of the character prefixes through `T`. -/
noncomputable def arithmeticMax (T q : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : ℝ :=
  (Finset.Icc 0 T).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    (fun y => ‖characterSum q y f χ‖)

theorem arithmeticMax_nonneg (T q : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : 0 ≤ arithmeticMax T q f χ := by
  have h := Finset.le_sup' (fun y => ‖characterSum q y f χ‖)
    (show 0 ∈ Finset.Icc 0 T by simp)
  exact (norm_nonneg _).trans h

theorem characterSum_le_max (T q y : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) (hy : y ≤ T) :
    ‖characterSum q y f χ‖ ≤ arithmeticMax T q f χ := by
  unfold arithmeticMax
  exact Finset.le_sup' (fun n => ‖characterSum q n f χ‖)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hy⟩)

theorem arithmeticMax_le (T q : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) (B : ℝ)
    (hB : ∀ y ≤ T, ‖characterSum q y f χ‖ ≤ B) :
    arithmeticMax T q f χ ≤ B := by
  unfold arithmeticMax
  exact Finset.sup'_le _ _ (fun y hy => hB y (Finset.mem_Icc.mp hy).2)

theorem characterSum_add (q y : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) :
    characterSum q y (f + g) χ = characterSum q y f χ + characterSum q y g χ := by
  unfold characterSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  simp [ArithmeticFunction.add_apply, add_mul]

theorem characterSum_neg (q y : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : characterSum q y (-f) χ = -characterSum q y f χ := by
  unfold characterSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  simp

theorem arithmeticMax_add_le (T q : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) :
    arithmeticMax T q (f + g) χ ≤ arithmeticMax T q f χ + arithmeticMax T q g χ := by
  apply arithmeticMax_le
  intro y hy
  rw [characterSum_add]
  exact (norm_add_le _ _).trans (add_le_add (characterSum_le_max T q y f χ hy)
    (characterSum_le_max T q y g χ hy))

theorem arithmeticMax_neg (T q : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : arithmeticMax T q (-f) χ = arithmeticMax T q f χ := by
  unfold arithmeticMax
  congr 1
  funext y
  rw [characterSum_neg, norm_neg]

/-- The weighted maximal mean over primitive characters. -/
noncomputable def arithmeticMean (T Q : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ qc ∈ family Q, weight qc * arithmeticMax T qc.1 f qc.2

theorem arithmeticMean_nonneg (T Q : ℕ) (f : ArithmeticFunction ℝ) :
    0 ≤ arithmeticMean T Q f := by
  exact Finset.sum_nonneg (fun qc hqc => mul_nonneg (weight_nonneg qc)
    (arithmeticMax_nonneg T qc.1 f qc.2))

theorem arithmeticMean_add_le (T Q : ℕ) (f g : ArithmeticFunction ℝ) :
    arithmeticMean T Q (f + g) ≤ arithmeticMean T Q f + arithmeticMean T Q g := by
  unfold arithmeticMean
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro qc hqc
  calc
    _ ≤ weight qc * (arithmeticMax T qc.1 f qc.2 + arithmeticMax T qc.1 g qc.2) :=
      mul_le_mul_of_nonneg_left (arithmeticMax_add_le T qc.1 f g qc.2) (weight_nonneg qc)
    _ = _ := by ring

theorem arithmeticMean_neg (T Q : ℕ) (f : ArithmeticFunction ℝ) :
    arithmeticMean T Q (-f) = arithmeticMean T Q f := by
  simp only [arithmeticMean, arithmeticMax_neg]

/-- Mathlib's von Mangoldt character sum is exactly the abstract arithmetic
character sum. -/
theorem psiCharacterSum_eq_characterSum (q y : ℕ) (χ : DirichletCharacter ℂ q) :
    psiCharacterSum q y χ = characterSum q y Λ χ := by
  unfold psiCharacterSum characterSum
  congr 1

theorem psiUncenteredMax_eq_arithmeticMax (T q : ℕ) (χ : DirichletCharacter ℂ q) :
    psiUncenteredMax T q χ = arithmeticMax T q Λ χ := by
  simp only [psiUncenteredMax, arithmeticMax, psiCharacterSum_eq_characterSum]

/-- The Vaughan prefix in the BV reduction is exactly the primitive maximal
mean of `Λ`. -/
theorem vaughan_prefix_eq_arithmeticMean (T Q : ℕ) :
    prefixSum (vaughanTerm T) Q = arithmeticMean T Q Λ := by
  classical
  have hzero : vaughanTerm T 0 = 0 := by simp [vaughanTerm]
  have hprefix : prefixSum (vaughanTerm T) Q = ∑ q ∈ Finset.Icc 1 Q, vaughanTerm T q := by
    unfold prefixSum
    rw [Finset.sum_range_succ', hzero, add_zero, sum_Icc_one_eq_range]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1 <;> omega
  rw [hprefix]
  unfold arithmeticMean family
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro q hq
  unfold vaughanTerm
  simp only [psiUncenteredMax_eq_arithmeticMax, weight, Finset.mul_sum]

/-- Vaughan's exact identity and maximal subadditivity reduce the mean to
five independently estimable pieces. -/
theorem vaughan_prefix_le_five_means (T Q U V : ℕ) :
    prefixSum (vaughanTerm T) Q ≤
      arithmeticMean T Q (term1 U) + arithmeticMean T Q (term2 V) +
      arithmeticMean T Q (shortTypeI U V) + arithmeticMean T Q (longTypeI U V) +
      arithmeticMean T Q (term4 U V) := by
  rw [vaughan_prefix_eq_arithmeticMean, vaughan_identity U V, term3_eq_short_add_long]
  have h1 := arithmeticMean_add_le T Q
    (term1 U + term2 V + -(shortTypeI U V + longTypeI U V)) (term4 U V)
  have h2 := arithmeticMean_add_le T Q (term1 U + term2 V) (-(shortTypeI U V + longTypeI U V))
  have h3 := arithmeticMean_add_le T Q (term1 U) (term2 V)
  have h4 := arithmeticMean_add_le T Q (shortTypeI U V) (longTypeI U V)
  rw [arithmeticMean_neg] at h2
  linarith

#print axioms arithmeticMax_add_le
#print axioms arithmeticMean_add_le
#print axioms psiCharacterSum_eq_characterSum
#print axioms vaughan_prefix_eq_arithmeticMean
#print axioms vaughan_prefix_le_five_means

end GPY.VaughanFinite
