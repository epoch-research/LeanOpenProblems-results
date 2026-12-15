import Submission.Maynard.SeparatedLocal

/-!
# Exact separated Maynard quadratic forms

Once a fixed tuple's shift-difference primes are included in the pre-sieve,
the finite local mass and prime main terms are exactly the standard
multidimensional lcm quadratic forms, with the pairwise coordinate-lcm
restriction retained.  The prime form also imposes `dᵢ=eᵢ=1`.  These
identities do not estimate the forms or discard cross-coordinate collisions.
-/

open Finset
open scoped BigOperators

namespace Maynard.SeparatedForms

open Maynard.MultiSieve Maynard.MultiCRT Maynard.MultiProgressions
open Maynard.Presieve Maynard.PresieveLocal Maynard.SeparatedLocal

/-- The exact restricted unweighted lcm quadratic form. -/
noncomputable def massForm {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) : ℝ := by
  classical
  exact ∑ d ∈ D, ∑ e ∈ D,
    if PairwiseCoordinates d e then
      coeff d * coeff e / ∏ i, (coordLcm d e i : ℝ) else 0

/-- The exact restricted prime-coordinate lcm/totient quadratic form. -/
noncomputable def primeForm {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) : ℝ := by
  classical
  exact ∑ d ∈ D, ∑ e ∈ D,
    if PairwiseCoordinates d e ∧ d i = 1 ∧ e i = 1 then
      coeff d * coeff e / ∏ j, ((coordLcm d e j).totient : ℝ) else 0

/-- Exact separated unweighted local density. -/
theorem massLocal_eq {k W : ℕ} (X : ℕ) (h d e : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hsep : SeparatesDifferences h W)
    (hcop : Nat.Coprime W (commonModulus d e)) :
    massLocal X h d e = if PairwiseCoordinates d e then
      (X : ℝ) / ∏ i, (coordLcm d e i : ℝ) else 0 := by
  classical
  by_cases hp : PairwiseCoordinates d e
  · rw [massLocal, systemRoots_card_eq_indicator h d e hd he hsep hcop]
    simp only [hp, if_true, Nat.cast_one, one_mul]
    rw [commonModulus_eq_prod d e hp, Nat.cast_prod]
  · rw [massLocal, systemRoots_card_eq_indicator h d e hd he hsep hcop]
    simp [hp]

/-- Exact separated reduced-prime local density. -/
theorem primeLocal_eq {k W : ℕ} (X : ℕ) (h d e : Fin k → ℕ) (i : Fin k)
    (hd : ∀ j, 0 < d j) (he : ∀ j, 0 < e j)
    (hsep : SeparatesDifferences h W)
    (hcop : Nat.Coprime W (commonModulus d e)) :
    primeLocal X h d e i =
      if PairwiseCoordinates d e ∧ d i = 1 ∧ e i = 1 then
        (X : ℝ) / ∏ j, ((coordLcm d e j).totient : ℝ) else 0 := by
  classical
  by_cases hp : PairwiseCoordinates d e ∧ d i = 1 ∧ e i = 1
  · have hφ : (commonModulus d e).totient =
        ∏ j, (coordLcm d e j).totient := by
      rw [commonModulus_eq_prod d e hp.1]
      apply totient_prod_pairwise
      intro a ha b hb hab
      exact hp.1 a b hab
    rw [primeLocal, reducedSystemRoots_card_eq_indicator h d e i hd he hsep hcop]
    simp only [hp, true_and, and_self, if_true, Nat.cast_one, one_mul]
    rw [hφ, Nat.cast_prod]
  · rw [primeLocal, reducedSystemRoots_card_eq_indicator h d e i hd he hsep hcop]
    simp [hp]

/-- Exact mass main term in the restricted lcm form. -/
theorem massMain_eq {k W : ℕ} (X : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hcop : ∀ d ∈ D, Nat.Coprime W (∏ i, d i))
    (hsep : SeparatesDifferences h W) :
    massMain X D coeff h = (X : ℝ) * massForm D coeff := by
  classical
  unfold massMain massForm
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  rw [massLocal_eq X h d e (hpos d hd) (hpos e he) hsep
    (coprime_commonModulus W d e (hcop d hd) (hcop e he))]
  by_cases hp : PairwiseCoordinates d e <;> simp [hp] <;> ring

/-- Exact prime-coordinate main term in the restricted lcm/totient form. -/
theorem primeMain_eq {k W : ℕ} (X : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hcop : ∀ d ∈ D, Nat.Coprime W (∏ j, d j))
    (hsep : SeparatesDifferences h W) :
    primeMain X D coeff h i = (X : ℝ) * primeForm D coeff i := by
  classical
  unfold primeMain primeForm
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  rw [primeLocal_eq X h d e i (hpos d hd) (hpos e he) hsep
    (coprime_commonModulus W d e (hcop d hd) (hcop e he))]
  by_cases hp : PairwiseCoordinates d e ∧ d i = 1 ∧ e i = 1 <;> simp [hp] <;> ring

/-- Exact pre-sieved unweighted main term, including the factor `X/W`. -/
theorem preMassMain_eq_form {k W : ℕ} (hW : 0 < W) (X v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hcop : ∀ d ∈ D, Nat.Coprime W (∏ j, d j))
    (hsep : SeparatesDifferences h W) :
    preMassMain X W v D coeff h = ((X : ℝ) / W) * massForm D coeff := by
  rw [preMassMain_eq hW X v D coeff h hpos hcop,
    massMain_eq X D coeff h hpos hcop hsep]
  ring

/-- Exact pre-sieved prime-log main term, including `X/φ(W)`. -/
theorem prePrimeMain_eq_form {k W : ℕ} (hW : 0 < W) (X v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hcop : ∀ d ∈ D, Nat.Coprime W (∏ j, d j))
    (hsep : SeparatesDifferences h W) (hred : Nat.Coprime (v + h i) W) :
    prePrimeMain X W v D coeff h i = ((X : ℝ) / (W.totient : ℝ)) * primeForm D coeff i := by
  rw [prePrimeMain_eq hW X v D coeff h i hpos hcop hred,
    primeMain_eq X D coeff h i hpos hcop hsep]
  ring

#print axioms massLocal_eq
#print axioms primeLocal_eq
#print axioms massMain_eq
#print axioms primeMain_eq
#print axioms preMassMain_eq_form
#print axioms prePrimeMain_eq_form

end Maynard.SeparatedForms
