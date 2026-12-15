import Submission.Maynard.MultiMultiplicity
import Submission.GPY.FiniteEuler
import Submission.GPY.CollisionDivisors
import Submission.GPY.DivisorSecondMoment

/-!
# Elementary moments of squarefree divisor counts

A squarefree divisor of a positive integer is a divisor of its radical.
Expanding a finite Euler product and counting multiples gives a uniform
logarithmic-power bound for every fixed moment of the squarefree-divisor
count.  This is an elementary ingredient for converting positive weighted
Maynard-sieve mass to a quantitative unweighted count; it uses no prime
asymptotics.
-/

open Finset Filter Real UniqueFactorizationMonoid
open scoped BigOperators ArithmeticFunction.omega Topology

namespace Maynard.SquarefreeMoment

open GPY.CollisionDivisors GPY.DivisorHarmonic GPY.DivisorSecondMoment
open GPY.ScaleBounds Maynard.MultiMultiplicity

/-- The squarefree divisors of an integer. -/
noncomputable def squarefreeDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter Squarefree

/-- For a positive integer these are exactly the divisors of its radical. -/
theorem squarefreeDivisors_eq_radical_divisors {n : ℕ} (hn : n ≠ 0) :
    squarefreeDivisors n = (radical n).divisors := by
  classical
  ext d
  simp only [squarefreeDivisors, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hsf⟩
    exact ⟨(dvd_radical_iff hsf.isRadical hn).2 hd, radical_ne_zero⟩
  · rintro ⟨hd, _⟩
    exact ⟨⟨hd.trans radical_dvd_self, hn⟩,
      squarefree_radical.squarefree_of_dvd hd⟩

/-- The number of squarefree divisors is `2^ω(n)`. -/
theorem card_squarefreeDivisors {n : ℕ} (hn : n ≠ 0) :
    (squarefreeDivisors n).card = 2 ^ ω n := by
  rw [squarefreeDivisors_eq_radical_divisors hn,
    card_divisors_squarefree _ squarefree_radical]
  rw [omega_eq_card_primeFactors, omega_eq_card_primeFactors, Nat.primeFactors_radical]

/-- The finite Euler product for the distinct-prime-factor weight. -/
theorem sum_squarefreeDivisors_pow {n : ℕ} (hn : n ≠ 0) (B : ℕ) :
    (∑ d ∈ squarefreeDivisors n, (B : ℝ) ^ ω d) =
      (1 + (B : ℝ)) ^ ω n := by
  classical
  rw [squarefreeDivisors_eq_radical_divisors hn]
  have h := GPY.FiniteEuler.sum_pf_divisors (radical n)
    (squarefree_radical : Squarefree (radical n)) (fun _ => (B : ℝ))
  calc
    _ = ∑ d ∈ (radical n).divisors, GPY.FiniteEuler.pf (fun _ => (B : ℝ)) d := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      rw [GPY.FiniteEuler.pf_of_ne_zero _ hd0, Finset.prod_const,
        ← omega_eq_card_primeFactors]
    _ = ∏ p ∈ (radical n).primeFactors, (1 + (B : ℝ)) := h
    _ = _ := by rw [Finset.prod_const, Nat.primeFactors_radical,
      ← omega_eq_card_primeFactors]

/-- A common finite cutoff for squarefree divisors of `n ≤ T`. -/
theorem squarefreeDivisors_eq_cutoff {n T : ℕ} (hn : n ∈ Finset.Icc 1 T) :
    squarefreeDivisors n =
      ((Finset.Icc 1 T).filter Squarefree).filter (fun d => d ∣ n) := by
  classical
  ext d
  simp only [squarefreeDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd, hne⟩, hsf⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Finset.mem_Icc.mp hn).1
    have hdle : d ≤ n := Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hd
    exact ⟨⟨⟨hdpos, hdle.trans (Finset.mem_Icc.mp hn).2⟩, hsf⟩, hd⟩
  · rintro ⟨⟨⟨hdpos, hdle⟩, hsf⟩, hd⟩
    exact ⟨⟨hd, by have := (Finset.mem_Icc.mp hn).1; omega⟩, hsf⟩

/-- Every fixed distinct-prime-factor moment has a uniform elementary
logarithmic-power average.  No asymptotic prime distribution is used. -/
theorem sum_distinctFactorMoment_le (B T : ℕ) :
    (∑ n ∈ Finset.Icc 1 T, (1 + (B : ℝ)) ^ ω n) ≤
      (T : ℝ) * logScale T ^ B := by
  classical
  let Q := (Finset.Icc 1 T).filter Squarefree
  have hrep (n : ℕ) (hn : n ∈ Finset.Icc 1 T) :
      (1 + (B : ℝ)) ^ ω n = ∑ d ∈ Q, if d ∣ n then (B : ℝ) ^ ω d else 0 := by
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [← sum_squarefreeDivisors_pow hn0 B,
      squarefreeDivisors_eq_cutoff hn, Finset.sum_filter]
  have hswap : (∑ n ∈ Finset.Icc 1 T,
      ∑ d ∈ Q, if d ∣ n then (B : ℝ) ^ ω d else 0) =
      ∑ d ∈ Q, (B : ℝ) ^ ω d *
        ∑ n ∈ Finset.Icc 1 T, if d ∣ n then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs <;> simp
  have hterm (d : ℕ) (hd : d ∈ Q) :
      (B : ℝ) ^ ω d * (∑ n ∈ Finset.Icc 1 T, if d ∣ n then (1 : ℝ) else 0) ≤
        (T : ℝ) * (((B ^ ω d : ℕ) : ℝ) / (d : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (sum_multiples_indicator_le T d)
      (pow_nonneg (Nat.cast_nonneg B) (ω d))
    calc
      _ ≤ (B : ℝ) ^ ω d * ((T : ℝ) / (d : ℝ)) := h
      _ = _ := by push_cast; ring
  calc
    _ = ∑ n ∈ Finset.Icc 1 T,
        ∑ d ∈ Q, if d ∣ n then (B : ℝ) ^ ω d else 0 :=
      Finset.sum_congr rfl hrep
    _ = ∑ d ∈ Q, (B : ℝ) ^ ω d *
        ∑ n ∈ Finset.Icc 1 T, if d ∣ n then (1 : ℝ) else 0 := hswap
    _ ≤ ∑ d ∈ Q, (T : ℝ) * (((B ^ ω d : ℕ) : ℝ) / (d : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = (T : ℝ) * ∑ d ∈ Q, (((B ^ ω d : ℕ) : ℝ) / (d : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ (T : ℝ) * logScale T ^ B := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg T)
      simpa only [Q, logScale] using sum_squarefree_factorWeight_le_log B T

#print axioms squarefreeDivisors_eq_radical_divisors
#print axioms card_squarefreeDivisors
#print axioms sum_squarefreeDivisors_pow
#print axioms sum_distinctFactorMoment_le

end Maynard.SquarefreeMoment
