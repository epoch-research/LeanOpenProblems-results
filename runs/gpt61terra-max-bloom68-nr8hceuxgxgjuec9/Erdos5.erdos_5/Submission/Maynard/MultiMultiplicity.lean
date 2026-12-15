import Submission.Maynard.MultiProgressions
import Submission.GPY.ErrorHarmonic

/-!
# Squarefree multidimensional lcm multiplicities

For product-squarefree divisor vectors, the common modulus is squarefree.
For a fixed squarefree modulus `q`, all coordinates of each vector are
among the `2^ω(q)` divisors of `q`.  Thus an arbitrary pair of vectors has
at most `(2^(2k))^ω(q)` possibilities.  This deliberately coarse uniform
bound suffices, together with the existing squarefree harmonic estimate, for
arbitrary fixed-dimensional Bombieri–Vinogradov error control.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace Maynard.MultiMultiplicity

open Maynard.MultiSieve Maynard.MultiProgressions
open GPY.ErrorMultiplicity GPY.DivisorHarmonic

/-- The common lcm divides the lcm of the two coordinate products. -/
theorem commonModulus_dvd_lcm_products {k : ℕ} (d e : Fin k → ℕ) :
    commonModulus d e ∣ Nat.lcm (∏ i, d i) (∏ i, e i) := by
  unfold commonModulus
  apply Finset.lcm_dvd
  intro i hi
  change Nat.lcm (d i) (e i) ∣ _
  apply Nat.lcm_dvd
  · exact (Finset.dvd_prod_of_mem d hi).trans (Nat.dvd_lcm_left _ _)
  · exact (Finset.dvd_prod_of_mem e hi).trans (Nat.dvd_lcm_right _ _)

/-- Product-squarefree vectors produce squarefree common moduli, without
requiring the two vector products to be coprime. -/
theorem commonModulus_squarefree {k : ℕ} (d e : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (he : Squarefree (∏ i, e i)) :
    Squarefree (commonModulus d e) :=
  Squarefree.squarefree_of_dvd (commonModulus_dvd_lcm_products d e) (squarefree_lcm hd he)

/-- Coordinate box whose entries all divide `q`. -/
noncomputable def divisorBox (k q : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ : Fin k => q.divisors)

theorem divisorBox_card (k q : ℕ) : (divisorBox k q).card = q.divisors.card ^ k := by
  classical
  simp [divisorBox, Fintype.card_piFinset]

/-- The familiar `2^ω(q)` exact count of divisors of a squarefree `q`. -/
theorem card_divisors_squarefree (q : ℕ) (hq : Squarefree q) :
    q.divisors.card = 2 ^ ω q := by
  rw [Nat.card_divisors hq.ne_zero]
  calc
    _ = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpf : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
      rw [Nat.factorization_eq_one_of_squarefree hq hpf hpd]
    _ = _ := by
      rw [Finset.prod_const, ArithmeticFunction.cardDistinctFactors_apply,
        ← List.card_toFinset, Nat.toFinset_factors]

/-- Divisor-vector pairs with specified common modulus. -/
noncomputable def modulusPairs {k : ℕ} (D : Finset (Fin k → ℕ)) (q : ℕ) :
    Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (D ×ˢ D).filter (fun de => commonModulus de.1 de.2 = q)

/-- Coarse but uniform count of vector pairs with common squarefree modulus. -/
theorem card_modulusPairs_le {k : ℕ} (D : Finset (Fin k → ℕ)) (q : ℕ)
    (hq : Squarefree q) :
    (modulusPairs D q).card ≤ (2 ^ (2 * k)) ^ ω q := by
  classical
  have hsub : modulusPairs D q ⊆ (divisorBox k q) ×ˢ (divisorBox k q) := by
    intro de hde
    have hQ := (Finset.mem_filter.mp hde).2
    apply Finset.mem_product.mpr
    constructor <;> apply Fintype.mem_piFinset.mpr <;> intro i <;> apply Nat.mem_divisors.mpr
    · exact ⟨(Nat.dvd_lcm_left (de.1 i) (de.2 i)).trans
        ((Maynard.MultiCRT.coordLcm_dvd_common de.1 de.2 i).trans (dvd_of_eq hQ)), hq.ne_zero⟩
    · exact ⟨(Nat.dvd_lcm_right (de.1 i) (de.2 i)).trans
        ((Maynard.MultiCRT.coordLcm_dvd_common de.1 de.2 i).trans (dvd_of_eq hQ)), hq.ne_zero⟩
  calc
    _ ≤ ((divisorBox k q) ×ˢ (divisorBox k q)).card := Finset.card_le_card hsub
    _ = (q.divisors.card ^ k) * (q.divisors.card ^ k) := by
      rw [Finset.card_product, divisorBox_card]
    _ = (2 ^ (2 * k)) ^ ω q := by
      rw [card_divisors_squarefree q hq]
      simp only [← pow_add, ← pow_mul]
      congr 1
      ring

/-- If every retained product is squarefree, nonsquarefree moduli carry no
coefficient weight. -/
theorem modulusWeight_zero_of_not_squarefree {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (q : ℕ)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) (hq : ¬ Squarefree q) :
    modulusWeight D coeff q = 0 := by
  classical
  unfold modulusWeight
  apply Finset.sum_eq_zero
  intro d hd
  apply Finset.sum_eq_zero
  intro e he
  split_ifs with hde
  · have hs := commonModulus_squarefree d e (hsq d hd) (hsq e he)
    exact False.elim (hq (hde ▸ hs))
  · rfl

/-- A squarefree modulus weight is bounded by `B²` times the vector-pair
multiplicity. -/
theorem modulusWeight_squarefree_le {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (q : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hcoeff : ∀ d ∈ D, |coeff d| ≤ B) (hq : Squarefree q) :
    modulusWeight D coeff q ≤ B ^ 2 * (((2 ^ (2 * k)) ^ ω q : ℕ) : ℝ) := by
  classical
  have hsum : modulusWeight D coeff q ≤
      ∑ d ∈ D, ∑ e ∈ D, if commonModulus d e = q then B ^ 2 else 0 := by
    unfold modulusWeight
    apply Finset.sum_le_sum
    intro d hd
    apply Finset.sum_le_sum
    intro e he
    split_ifs with hde
    · rw [abs_mul, pow_two]
      exact mul_le_mul (hcoeff d hd) (hcoeff e he) (abs_nonneg _) hB
    · exact le_rfl
  have hcount : (∑ d ∈ D, ∑ e ∈ D,
      if commonModulus d e = q then B ^ 2 else 0) =
      ((modulusPairs D q).card : ℝ) * B ^ 2 := by
    calc
      _ = ∑ de ∈ D ×ˢ D, if commonModulus de.1 de.2 = q then B ^ 2 else 0 := by
        rw [Finset.sum_product]
      _ = ∑ _de ∈ modulusPairs D q, B ^ 2 := by
        rw [modulusPairs, Finset.sum_filter]
      _ = _ := by simp
  have hc : ((modulusPairs D q).card : ℝ) ≤ (((2 ^ (2 * k)) ^ ω q : ℕ) : ℝ) := by
    exact_mod_cast card_modulusPairs_le D q hq
  calc
    _ ≤ _ := hsum
    _ = ((modulusPairs D q).card : ℝ) * B ^ 2 := hcount
    _ ≤ (((2 ^ (2 * k)) ^ ω q : ℕ) : ℝ) * B ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg B)
    _ = _ := by ring

/-- Harmonic square of the full multidimensional modulus weight, bounded
by an explicit fixed power of `1+log Y`. -/
theorem modulusWeight_harmonic_le {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (Y : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hcoeff : ∀ d ∈ D, |coeff d| ≤ B)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    (∑ q ∈ Finset.Icc 1 Y, (modulusWeight D coeff q) ^ 2 / (q : ℝ)) ≤
      B ^ 4 * (1 + Real.log (Y : ℝ)) ^ ((2 ^ (2 * k)) ^ 2) := by
  classical
  let Q := Finset.Icc 1 Y
  let Qsf := Q.filter Squarefree
  let a : ℕ := 2 ^ (2 * k)
  have hfilter : (∑ q ∈ Qsf, (modulusWeight D coeff q) ^ 2 / (q : ℝ)) =
      ∑ q ∈ Q, (modulusWeight D coeff q) ^ 2 / (q : ℝ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hn : ¬ Squarefree q := by
      intro hsq'
      exact hnot (Finset.mem_filter.mpr ⟨hq, hsq'⟩)
    rw [modulusWeight_zero_of_not_squarefree D coeff q hsq hn]
    simp
  have hterm : ∀ q ∈ Qsf, (modulusWeight D coeff q) ^ 2 / (q : ℝ) ≤
      B ^ 4 * (((a ^ 2) ^ ω q : ℕ) : ℝ) / (q : ℝ) := by
    intro q hq
    have hsf := (Finset.mem_filter.mp hq).2
    have hb := modulusWeight_squarefree_le D coeff q B hB hcoeff hsf
    have hnonneg := modulusWeight_nonneg D coeff q
    have hsquare : (modulusWeight D coeff q) ^ 2 ≤
        (B ^ 2 * (((a ^ ω q : ℕ) : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hnonneg hb 2
    calc
      _ ≤ (B ^ 2 * (((a ^ ω q : ℕ) : ℝ))) ^ 2 / (q : ℝ) :=
        div_le_div_of_nonneg_right hsquare (Nat.cast_nonneg q)
      _ = _ := by
        push_cast
        rw [mul_pow, show (B ^ 2) ^ 2 = B ^ 4 by ring]
        have hp : ((a : ℝ) ^ ω q) ^ 2 = ((a : ℝ) ^ 2) ^ ω q := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        rw [hp]
  rw [← hfilter]
  calc
    _ ≤ ∑ q ∈ Qsf, B ^ 4 * (((a ^ 2) ^ ω q : ℕ) : ℝ) / (q : ℝ) :=
      Finset.sum_le_sum hterm
    _ = B ^ 4 * ∑ q ∈ Qsf, (((a ^ 2) ^ ω q : ℕ) : ℝ) / (q : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ ≤ B ^ 4 * (1 + Real.log (Y : ℝ)) ^ (a ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_squarefree_factorWeight_le_log (a ^ 2) Y)
        (pow_nonneg hB _)
    _ = _ := rfl

#print axioms commonModulus_dvd_lcm_products
#print axioms commonModulus_squarefree
#print axioms card_divisors_squarefree
#print axioms card_modulusPairs_le
#print axioms modulusWeight_zero_of_not_squarefree
#print axioms modulusWeight_squarefree_le
#print axioms modulusWeight_harmonic_le

end Maynard.MultiMultiplicity
