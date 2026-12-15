import Submission.Erdos975DegreeRootUpper975

/-!
# Second moments and sparse exceptional sets

The sharp Erdos bound discards sparse sets using a polynomial-value second
moment.  Here we formalize that step quantitatively, independently of the
as-yet-unproved smooth-divisor sieve.  We also formalize the standard
`2^ω(n) ≤ τ(n)` device and give explicit bounds for inputs whose nonzero
polynomial value has many distinct prime factors.
-/

open Polynomial Filter Finset
open scoped Topology
namespace Erdos975ExceptionalSets975

open Erdos975Landreau975 Erdos975WeightedSieve975

/-- Finite Cauchy--Schwarz followed by enlargement of the square sum. -/
theorem square_sum_le_card_mul_second_moment {ι : Type*} (s t : Finset ι)
    (w : ι → ℝ) (hsub : s ⊆ t) :
    (∑ i ∈ s, w i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ t, (w i) ^ 2 := by
  have hcs : (∑ i ∈ s, w i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (w i) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsq : (∑ i ∈ s, (w i) ^ 2) ≤ ∑ i ∈ t, (w i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro i _ _; positivity)
  exact hcs.trans (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- A general quantitative exceptional-set estimate.  If the second moment is
at most `A*N*L^K` and the set has size at most `N/L^(K+2M)`, its total weight
is at most `A*N/L^M`. -/
theorem weighted_exceptional_mass_of_second_moment {ι : Type*}
    (s t : Finset ι) (w : ι → ℝ) (N L A : ℝ) (K M : ℕ)
    (hsub : s ⊆ t) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hN : 0 ≤ N) (hL : 1 ≤ L) (hA : 1 ≤ A)
    (hsecond : (∑ i ∈ t, (w i) ^ 2) ≤ A * N * L ^ K)
    (hcard : (s.card : ℝ) ≤ N / L ^ (K + 2 * M)) :
    (∑ i ∈ s, w i) ≤ A * N / L ^ M := by
  have hLpos : 0 < L := by linarith
  have hYpos : 0 < L ^ M := pow_pos hLpos M
  have hcard' : (s.card : ℝ) * (L ^ K * (L ^ M) ^ 2) ≤ N := by
    have hc := (le_div_iff₀ (pow_pos hLpos (K + 2 * M))).mp hcard
    have hp : L ^ (K + 2 * M) = L ^ K * (L ^ M) ^ 2 := by
      rw [pow_add, show 2 * M = M * 2 by omega, pow_mul]
    simpa only [hp] using hc
  have hsum : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  have hAN : 0 ≤ A * N := mul_nonneg (by linarith) hN
  have hANge : N ≤ A * N := by
    nlinarith [mul_nonneg (show 0 ≤ A - 1 by linarith) hN]
  have hcs := square_sum_le_card_mul_second_moment s t w hsub
  have hcs' : (∑ i ∈ s, w i) ^ 2 ≤ (s.card : ℝ) * (A * N * L ^ K) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsecond (by positivity))
  have hsq : ((∑ i ∈ s, w i) * L ^ M) ^ 2 ≤ (A * N) ^ 2 := by
    calc
      _ = (∑ i ∈ s, w i) ^ 2 * (L ^ M) ^ 2 := mul_pow _ _ _
      _ ≤ ((s.card : ℝ) * (A * N * L ^ K)) * (L ^ M) ^ 2 :=
        mul_le_mul_of_nonneg_right hcs' (sq_nonneg _)
      _ = (A * N) * ((s.card : ℝ) * (L ^ K * (L ^ M) ^ 2)) := by ring
      _ ≤ (A * N) * N := mul_le_mul_of_nonneg_left hcard' hAN
      _ ≤ (A * N) * (A * N) := mul_le_mul_of_nonneg_left hANge hAN
      _ = (A * N) ^ 2 := by ring
  have hle : (∑ i ∈ s, w i) * L ^ M ≤ A * N :=
    (sq_le_sq₀ (mul_nonneg hsum hYpos.le) hAN).mp hsq
  exact (le_div_iff₀ hYpos).mpr hle

/-- For every nonconstant separable integral polynomial and every prescribed
logarithmic saving `M`, sufficiently sparse exceptional sets carry at most
`O_f,M(N / (1+log N)^M)` of the first divisor moment. -/
theorem discard_sparse_divisor_exceptional_set (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (M : ℕ) :
    ∃ A ≥ (1 : ℝ), ∃ L : ℕ, ∀ N : ℕ, 2 ≤ N → ∀ s : Finset ℕ,
      s ⊆ Ioc 0 N →
      (s.card : ℝ) ≤ (N : ℝ) / (1 + Real.log (N : ℝ)) ^ L →
      (∑ n ∈ s, (tau (value f n) : ℝ)) ≤
        A * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  obtain ⟨B, hB, K, hsecond⟩ := divisorMoment_bound_separable f hfdeg hsep 2 (by omega)
  refine ⟨B + 1, by linarith, K + 2 * M, ?_⟩
  intro N hN s hsub hcard
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsecond' : (∑ n ∈ Ioc 0 N, (tau (value f n) : ℝ) ^ 2) ≤
      (B + 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K := by
    change divisorMoment f 2 N ≤ _
    calc
      _ ≤ B * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K := hsecond N hN
      _ ≤ (B + 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K := by gcongr; linarith
  apply weighted_exceptional_mass_of_second_moment s (Ioc 0 N)
    (fun n ↦ (tau (value f n) : ℝ)) (N : ℝ) (1 + Real.log (N : ℝ)) (B + 1) K M
    hsub (by intro n hn; positivity) (by positivity) (by linarith) (by linarith) hsecond' hcard

/-- The same exceptional-set removal for every nonconstant irreducible `f`. -/
theorem discard_sparse_irreducible_exceptional_set (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (M : ℕ) :
    ∃ A ≥ (1 : ℝ), ∃ L : ℕ, ∀ N : ℕ, 2 ≤ N → ∀ s : Finset ℕ,
      s ⊆ Ioc 0 N →
      (s.card : ℝ) ≤ (N : ℝ) / (1 + Real.log (N : ℝ)) ^ L →
      (∑ n ∈ s, (tau (value f n) : ℝ)) ≤
        A * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  apply discard_sparse_divisor_exceptional_set f hfdeg _ M
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- Every nonzero integer has at least one divisor for each subset of its
set of distinct prime factors. -/
theorem two_pow_distinct_prime_factors_le_tau (n : ℕ) (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ tau n := by
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (2 : ℕ) :=
      (Finset.prod_const (s := n.primeFactors) 2).symm
    _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      apply Finset.prod_le_prod (by intro p hp; omega)
      intro p hp
      have hprime := (Nat.mem_primeFactors.mp hp).1
      have hdvd := (Nat.mem_primeFactors.mp hp).2.1
      have hp_pos := hprime.factorization_pos_of_dvd hn hdvd
      omega
    _ = tau n := by rw [tau, Nat.card_divisors hn]

/-- Inputs in `1..N` whose nonzero polynomial value has at least `J` distinct
prime factors. -/
noncomputable def manyPrimeInputs (f : ℤ[X]) (N J : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter (fun n ↦ value f n ≠ 0 ∧ J ≤ (value f n).primeFactors.card)

/-- A finite-set counting form of Markov's inequality for a second moment. -/
theorem card_mul_threshold_sq_le_second_moment {ι : Type*} (s t : Finset ι)
    (w : ι → ℝ) (T : ℝ) (hsub : s ⊆ t) (hT : 0 ≤ T)
    (hw : ∀ i ∈ s, T ≤ w i) :
    (s.card : ℝ) * T ^ 2 ≤ ∑ i ∈ t, (w i) ^ 2 := by
  calc
    _ = ∑ _i ∈ s, T ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, (w i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_left₀ hT (hw i hi) 2
    _ ≤ ∑ i ∈ t, (w i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro i _ _; positivity)

/-- The many-prime-factor exceptional set has cardinality bounded by the
second moment divided by `4^J`.  This is uniform in both `N` and `J`. -/
theorem many_prime_inputs_second_moment_bound (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ A > (0 : ℝ), ∃ K : ℕ, ∀ N : ℕ, 2 ≤ N → ∀ J : ℕ,
      ((manyPrimeInputs f N J).card : ℝ) * (4 : ℝ) ^ J ≤
        A * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K := by
  obtain ⟨A, hA, K, hsecond⟩ := divisorMoment_bound_separable f hfdeg hsep 2 (by omega)
  refine ⟨A, hA, K, ?_⟩
  intro N hN J
  have hsub : manyPrimeInputs f N J ⊆ Ioc 0 N := by
    intro n hn
    exact (Finset.mem_filter.mp hn).1
  have hw : ∀ n ∈ manyPrimeInputs f N J,
      (2 : ℝ) ^ J ≤ (tau (value f n) : ℝ) := by
    intro n hn
    obtain ⟨hv, hJ⟩ := (Finset.mem_filter.mp hn).2
    have hnat : 2 ^ J ≤ tau (value f n) :=
      (Nat.pow_le_pow_right (by omega : 0 < 2) hJ).trans
        (two_pow_distinct_prime_factors_le_tau (value f n) hv)
    exact_mod_cast hnat
  have hc := card_mul_threshold_sq_le_second_moment (manyPrimeInputs f N J) (Ioc 0 N)
    (fun n ↦ (tau (value f n) : ℝ)) ((2 : ℝ) ^ J) hsub (by positivity) hw
  have hp : ((2 : ℝ) ^ J) ^ 2 = (4 : ℝ) ^ J := by
    calc
      _ = (2 : ℝ) ^ J * (2 : ℝ) ^ J := by ring
      _ = ((2 : ℝ) * 2) ^ J := (mul_pow _ _ _).symm
      _ = (4 : ℝ) ^ J := by norm_num
  rw [hp] at hc
  exact hc.trans (hsecond N hN)

#print axioms square_sum_le_card_mul_second_moment
#print axioms weighted_exceptional_mass_of_second_moment
#print axioms discard_sparse_divisor_exceptional_set
#print axioms discard_sparse_irreducible_exceptional_set
#print axioms two_pow_distinct_prime_factors_le_tau
#print axioms card_mul_threshold_sq_le_second_moment
#print axioms many_prime_inputs_second_moment_bound

end Erdos975ExceptionalSets975
