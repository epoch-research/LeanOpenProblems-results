import Submission.Maynard.CoprimeHarmonic
import Submission.Maynard.CollisionBudget
import Submission.GPY.DivisorSecondMoment
import Submission.GPY.PrimeVariationSums

/-!
# Rough nonsquarefree harmonic tail

If the wheel contains every prime through `D`, any nonsquarefree integer
coprime to it is divisible by the square of a prime larger than `D`.  A
finite union bound and a reciprocal-square tail imply that the total
reciprocal weight of such integers up to `N` is at most `H_N/D`.
-/

open Finset
open scoped BigOperators

namespace Maynard.NonSquarefreeTail

open Maynard.CollisionBudget GPY.DivisorSecondMoment GPY.PrimeVariationSums

/-- Reciprocal weight of nonsquarefree integers coprime to the wheel. -/
noncomputable def badSquarefreeWeight (W n : ℕ) : ℝ := by
  classical
  exact if Nat.Coprime W n ∧ ¬ Squarefree n then 1 / (n : ℝ) else 0

/-- A nonsquarefree wheel-coprime positive integer contains a large prime
square divisor. -/
theorem exists_large_prime_square {W D n : ℕ} (hW : ContainsSmallPrimes W D)
    (hn : 0 < n) (hc : Nat.Coprime W n) (hs : ¬ Squarefree n) :
    ∃ p : ℕ, p.Prime ∧ D < p ∧ p * p ∣ n := by
  classical
  have hex : ∃ p : ℕ, p.Prime ∧ p * p ∣ n := by
    by_contra h
    apply hs
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpd
    exact h ⟨p, hp, hpd⟩
  obtain ⟨p, hp, hp2⟩ := hex
  have hpn : p ∣ n := (dvd_mul_right p p).trans hp2
  have hlarge : D < p := by
    by_contra hnlarge
    have hpW := hW p hp (Nat.le_of_not_gt hnlarge)
    have hp1 := Nat.eq_one_of_dvd_coprimes hc hpW hpn
    exact hp.ne_one hp1
  exact ⟨p, hp, hlarge, hp2⟩

/-- Pointwise union bound over all large square divisors. -/
theorem badSquarefreeWeight_le_sum {W D N n : ℕ}
    (hW : ContainsSmallPrimes W D) (hn : n ∈ Finset.Icc 1 N) :
    badSquarefreeWeight W n ≤
      ∑ p ∈ Finset.Ioc D N, if p * p ∣ n then 1 / (n : ℝ) else 0 := by
  classical
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  have hsum0 : 0 ≤ ∑ p ∈ Finset.Ioc D N, if p * p ∣ n then 1 / (n : ℝ) else 0 := by
    apply Finset.sum_nonneg
    intro p hp
    split_ifs <;> positivity
  by_cases hbad : Nat.Coprime W n ∧ ¬ Squarefree n
  · obtain ⟨p, hp, hlarge, hsq⟩ := exists_large_prime_square hW hn0 hbad.1 hbad.2
    have hpn : p ∣ n := (dvd_mul_right p p).trans hsq
    have hpN : p ≤ N := (Nat.le_of_dvd hn0 hpn).trans (Finset.mem_Icc.mp hn).2
    have hpmem : p ∈ Finset.Ioc D N := Finset.mem_Ioc.mpr ⟨hlarge, hpN⟩
    have hsingle := Finset.single_le_sum
      (s := Finset.Ioc D N) (f := fun q => if q * q ∣ n then 1 / (n : ℝ) else 0)
      (fun q hq => by split_ifs <;> positivity) hpmem
    change (if Nat.Coprime W n ∧ ¬ Squarefree n then 1 / (n : ℝ) else 0) ≤ _
    rw [if_pos hbad]
    simpa [hsq] using hsingle
  · change (if Nat.Coprime W n ∧ ¬ Squarefree n then 1 / (n : ℝ) else 0) ≤ _
    rw [if_neg hbad]
    exact hsum0

/-- Uniform power-saving bound for the nonsquarefree reciprocal sum. -/
theorem sum_badSquarefreeWeight_le {W D N : ℕ} (hD : 0 < D)
    (hW : ContainsSmallPrimes W D) :
    (∑ n ∈ Finset.Icc 1 N, badSquarefreeWeight W n) ≤ (harmonic N : ℝ) / (D : ℝ) := by
  classical
  have hh0 : 0 ≤ (harmonic N : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_nonneg (fun n hn => inv_nonneg.mpr (Nat.cast_nonneg n))
  have htail : (∑ p ∈ Finset.Ioc D N, (1 / (p : ℝ)) ^ 2) ≤ 1 / (D : ℝ) :=
    finite_square_tail_le_reciprocal D hD (Finset.Ioc D N)
      (fun p hp => (Finset.mem_Ioc.mp hp).1)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N,
        ∑ p ∈ Finset.Ioc D N, if p * p ∣ n then 1 / (n : ℝ) else 0 :=
      Finset.sum_le_sum (fun n hn => badSquarefreeWeight_le_sum hW hn)
    _ = ∑ p ∈ Finset.Ioc D N,
        ∑ n ∈ Finset.Icc 1 N, if p * p ∣ n then 1 / (n : ℝ) else 0 := by rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ Finset.Ioc D N, (harmonic N : ℝ) / ((p * p : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Finset.sum_filter]
      exact sum_reciprocal_multiples_le N (p * p)
    _ = (harmonic N : ℝ) * ∑ p ∈ Finset.Ioc D N, (1 / (p : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      push_cast
      ring
    _ ≤ (harmonic N : ℝ) * (1 / (D : ℝ)) := mul_le_mul_of_nonneg_left htail hh0
    _ = _ := by ring

#print axioms exists_large_prime_square
#print axioms badSquarefreeWeight_le_sum
#print axioms sum_badSquarefreeWeight_le

end Maynard.NonSquarefreeTail
