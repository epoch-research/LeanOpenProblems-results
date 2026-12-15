import Submission.Erdos975WeightedSieve975

/-!
# Root-mean-weighted divisor moments

A convolution majorant lets the positive harmonic root mean be combined with
Landreau without replacing every root count by an independent divisor power.
The resulting logarithmic exponent is `1 + C * 2^E`, where `C` is a uniform
prime-power root bound and `E` is the Landreau moment exponent.  This is still
not the sharp exponent one, but is often much smaller than the completely
crude `2^(E+C)` bound.
-/

open Polynomial Finset Filter ArithmeticFunction
open scoped Topology
namespace Erdos975RootMeanSieve975

open Erdos975SourceAudit Erdos975RootResidues Erdos975RootMajorant975
open Erdos975Landreau975 Erdos975DivisorMoments975 Erdos975WeightedSieve975

/-- At a nontrivial prime power, `C` disjoint blocks of `m` factors give
at least `C` times the `m`-fold divisor coefficient. -/
theorem divisorCoeff_blocks_prime_power (C m p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    C * divisorCoeff m (p ^ e) ≤ divisorCoeff (C * m) (p ^ e) := by
  induction C with
  | zero => simp
  | succ C ih =>
      have hcm : (C + 1) * m = C * m + m := by ring
      let a : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ (C * m)
      let b : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ m
      have ha1 : a 1 = 1 := (ArithmeticFunction.isMultiplicative_zeta.pow).map_one
      have hb1 : b 1 = 1 := (ArithmeticFunction.isMultiplicative_zeta.pow).map_one
      let F : ℕ → ℕ := fun i ↦ a (p ^ i) * b (p ^ (e - i))
      have hsub : ({0, e} : Finset ℕ) ⊆ range (e + 1) := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp
      have hsum := Finset.sum_le_sum_of_subset (f := F) hsub
      have hpair : (∑ i ∈ ({0, e} : Finset ℕ), F i) = a (p ^ e) + b (p ^ e) := by
        rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ e)]
        simp [F, ha1, hb1, add_comm]
      have hconv : divisorCoeff ((C + 1) * m) (p ^ e) = ∑ i ∈ range (e + 1), F i := by
        rw [hcm]
        change ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (C * m + m)) (p ^ e) = _
        rw [pow_add, convolution_prime_power _ _ _ _ hp]
      rw [hpair] at hsum
      rw [hconv]
      change (C + 1) * b (p ^ e) ≤ _
      change C * b (p ^ e) ≤ a (p ^ e) at ih
      nlinarith

/-- A uniform root bound times the `E`th divisor moment is dominated locally
by a suitable generalized divisor coefficient. -/
theorem prime_power_weight_le_divisorCoeff (C E p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    C * (e + 1) ^ E ≤ divisorCoeff (C * 2 ^ E) (p ^ e) := by
  calc
    C * (e + 1) ^ E ≤ C * divisorCoeff (2 ^ E) (p ^ e) :=
      Nat.mul_le_mul_left C (prime_power_moment_le E p e hp)
    _ ≤ divisorCoeff (C * 2 ^ E) (p ^ e) :=
      divisorCoeff_blocks_prime_power C (2 ^ E) p e hp he


/-- The natural-valued root count as an arithmetic function. -/
noncomputable def rootNat (f : ℤ[X]) : ArithmeticFunction ℕ :=
  ⟨congruenceRootCount f, by simp [congruenceRootCount]⟩

@[simp] theorem rootNat_cast (f : ℤ[X]) (n : ℕ) :
    ((rootNat f n : ℕ) : ℝ) = polynomialRootCoeff f n :=
  congruenceRootCount_eq_rootCoeff f n

/-- Chinese-remainder multiplicativity, now in natural values. -/
theorem rootNat_multiplicative (f : ℤ[X]) : (rootNat f).IsMultiplicative := by
  constructor
  · apply (Nat.cast_injective (R := ℝ))
    simpa only [rootNat_cast, Nat.cast_one] using (polynomialRootCoeff_multiplicative f).map_one
  · intro m n hmn
    apply (Nat.cast_injective (R := ℝ))
    simpa only [Nat.cast_mul, rootNat_cast] using
      (polynomialRootCoeff_multiplicative f).map_mul_of_coprime hmn

/-- The term corresponding to `(1,n)` gives a convenient lower bound for
Dirichlet convolution of nonnegative natural arithmetic functions. -/
lemma divisorCoeff_le_root_convolution (f : ℤ[X]) (M n : ℕ) (hn : n ≠ 0) :
    divisorCoeff M n ≤ (rootNat f * divisorCoeff M) n := by
  rw [ArithmeticFunction.mul_apply]
  have hm : (1, n) ∈ n.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hn⟩
  have h := Finset.single_le_sum
    (f := fun t : ℕ × ℕ ↦ rootNat f t.1 * divisorCoeff M t.2)
    (fun _ _ ↦ Nat.zero_le _) hm
  simpa [(rootNat_multiplicative f).map_one] using h

/-- The crucial convolution majorant.  The prime-power root bound is used
only once per prime factor, and the root coefficient is retained as a separate
convolution factor, so its positive mean can subsequently be used. -/
theorem root_weight_le_convolution (f : ℤ[X]) (C E : ℕ)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ (C : ℝ)) :
    ∀ n : ℕ, rootNat f n * (tau n) ^ E ≤
      (rootNat f * divisorCoeff (C * 2 ^ E)) n := by
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · have hR := rootNat_multiplicative f
    have hD : (divisorCoeff (C * 2 ^ E)).IsMultiplicative :=
      ArithmeticFunction.isMultiplicative_zeta.pow
    have hconv := hR.mul hD
    rw [hR.multiplicative_factorization _ hn, hconv.multiplicative_factorization _ hn]
    simp only [Finsupp.prod, Nat.support_factorization]
    rw [tau, Nat.card_divisors hn, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _)
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have he : 0 < n.factorization p := by
      have hp' : p ∈ n.factorization.support := by simpa [Nat.support_factorization] using hp
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp')
    have hnat : rootNat f (p ^ n.factorization p) ≤ C := by
      have hr := hbound p hprime _ he
      rw [← rootNat_cast] at hr
      exact_mod_cast hr
    calc
      rootNat f (p ^ n.factorization p) * (n.factorization p + 1) ^ E ≤
          C * (n.factorization p + 1) ^ E := Nat.mul_le_mul_right _ hnat
      _ ≤ divisorCoeff (C * 2 ^ E) (p ^ n.factorization p) :=
        prime_power_weight_le_divisorCoeff C E p _ hprime he
      _ ≤ (rootNat f * divisorCoeff (C * 2 ^ E)) (p ^ n.factorization p) :=
        divisorCoeff_le_root_convolution f _ _ (pow_ne_zero _ hprime.ne_zero)


/-- The positive all-degree root mean implies a logarithmic upper bound for
the reciprocal root count. -/
theorem rootNat_harmonic_eventual_bound (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      harmonicMass (rootNat f) N ≤ B * (1 + Real.log (N : ℝ)) := by
  obtain ⟨c, hc, _, _, hh⟩ := congruence_positive_mean_and_harmonic_of_irreducible f hfdeg hirr
  have hmean : Tendsto (fun N : ℕ ↦ harmonicMass (rootNat f) N / Real.log (N : ℝ))
      atTop (𝓝 c) := by
    simpa only [harmonicMass, rootNat, ArithmeticFunction.coe_mk] using hh
  refine ⟨c + 1, by linarith, ?_⟩
  have hle := hmean.eventually_le_const (show c < c + 1 by linarith)
  filter_upwards [hle, eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hbound := (div_le_iff₀ hlog).mp hN
  nlinarith

/-- Periodicity plus the convolution majorant leaves the harmonic root
coefficient unexpanded. -/
theorem weightedRoots_le_root_convolution_mass (f : ℤ[X]) (E C N : ℕ) (hN : 1 ≤ N)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ (C : ℝ)) :
    weightedRoots f E N ≤ 2 * (N : ℝ) *
      harmonicMass (rootNat f * divisorCoeff (C * 2 ^ E)) N := by
  classical
  unfold weightedRoots harmonicMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hq0 := (mem_Ioc.mp hq).1
  have hqN := (mem_Ioc.mp hq).2
  have hc := rootCount_le_density f q N hq0 hqN
  have hnat := root_weight_le_convolution f C E hbound q
  have hreal : polynomialRootCoeff f q * (tau q : ℝ) ^ E ≤
      (((rootNat f * divisorCoeff (C * 2 ^ E)) q : ℕ) : ℝ) := by
    have hh : ((rootNat f q * (tau q) ^ E : ℕ) : ℝ) ≤
        (((rootNat f * divisorCoeff (C * 2 ^ E)) q : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, rootNat_cast] using hh
  have hweight : 0 ≤ (tau q : ℝ) ^ E := by positivity
  have hqreal : 0 ≤ (q : ℝ) := by positivity
  have hNreal : 0 ≤ (N : ℝ) := by positivity
  calc
    ((tau q) ^ E : ℝ) * rootCount f q N ≤
        ((tau q) ^ E : ℝ) * (2 * (N : ℝ) * polynomialRootCoeff f q / q) :=
      mul_le_mul_of_nonneg_left hc hweight
    _ = 2 * (N : ℝ) * (polynomialRootCoeff f q * (tau q : ℝ) ^ E / q) := by ring
    _ ≤ 2 * (N : ℝ) *
        ((((rootNat f * divisorCoeff (C * 2 ^ E)) q : ℕ) : ℝ) / q) := by
      gcongr

/-- The weighted congruence count has logarithmic exponent
`1 + C * 2^E`, with the root mean supplying the leading logarithm. -/
theorem weightedRoots_rootMean_bound (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (E : ℕ) :
    ∃ B > (0 : ℝ), ∃ C : ℕ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      weightedRoots f E N ≤ 2 * B * (N : ℝ) *
        (1 + Real.log (N : ℝ)) ^ (C * 2 ^ E + 1) := by
  have hprim : f.IsPrimitive := hirr.isPrimitive hfdeg
  have hsep := Erdos975GoodPrimes.rational_separable_of_primitive_irreducible f hprim hirr
  obtain ⟨C, hC, hroot⟩ := uniform_prime_power_root_bound f hfdeg hsep
  obtain ⟨B, hB, hmean⟩ := rootNat_harmonic_eventual_bound f hfdeg hirr
  refine ⟨B, hB, C, hC, ?_⟩
  filter_upwards [hmean, eventually_ge_atTop (2 : ℕ)] with N hmeanN hN
  let L : ℝ := 1 + Real.log (N : ℝ)
  let M := C * 2 ^ E
  have hL : 0 ≤ L := by
    dsimp [L]
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))
    linarith
  have hrootmass : 0 ≤ harmonicMass (rootNat f) N := by
    unfold harmonicMass
    positivity
  have hdivmass : 0 ≤ harmonicMass (divisorCoeff M) N := by
    unfold harmonicMass
    positivity
  have hH : 0 ≤ (harmonic N : ℝ) := by
    exact_mod_cast (harmonic_pos (by omega : N ≠ 0)).le
  have hHM : harmonicMass (divisorCoeff M) N ≤ L ^ M := by
    calc
      _ ≤ (harmonic N : ℝ) ^ M := divisorCoeff_harmonicMass_le M N (by omega)
      _ ≤ L ^ M := pow_le_pow_left₀ hH (harmonic_le_one_add_log N) M
  have hm : harmonicMass (rootNat f * divisorCoeff M) N ≤ B * L * L ^ M := by
    calc
      _ ≤ harmonicMass (rootNat f) N * harmonicMass (divisorCoeff M) N :=
        harmonicMass_mul_le _ _ _
      _ ≤ (B * L) * L ^ M := by gcongr
  have hw := weightedRoots_le_root_convolution_mass f E C N (by omega) hroot
  change weightedRoots f E N ≤ 2 * B * (N : ℝ) * L ^ (M + 1)
  calc
    weightedRoots f E N ≤ 2 * (N : ℝ) *
        harmonicMass (rootNat f * divisorCoeff M) N := hw
    _ ≤ 2 * (N : ℝ) * (B * L * L ^ M) := by gcongr
    _ = 2 * B * (N : ℝ) * L ^ (M + 1) := by rw [pow_succ]; ring

/-- The all-degree root mean gives an unconditional positive-moment bound
with the more economical convolution exponent. -/
theorem divisorMoment_rootMean_bound (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (r : ℕ) (hr : 0 < r) :
    ∃ A > (0 : ℝ), ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
      divisorMoment f r N ≤ A * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K := by
  let E := 2 * Erdos975PolynomialCutoff975.coefficientPower f * r
  obtain ⟨B, hB, C, hC, hw⟩ := weightedRoots_rootMean_bound f hfdeg hirr E
  refine ⟨(2 ^ E : ℝ) * (2 * B), by positivity, C * 2 ^ E + 1, ?_⟩
  filter_upwards [hw, eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hl := divisorMoment_le_weightedRoots f r N hr hN2
  change divisorMoment f r N ≤ (2 ^ E : ℝ) * weightedRoots f E N at hl
  calc
    divisorMoment f r N ≤ (2 ^ E : ℝ) * weightedRoots f E N := hl
    _ ≤ (2 ^ E : ℝ) * (2 * B * (N : ℝ) *
        (1 + Real.log (N : ℝ)) ^ (C * 2 ^ E + 1)) := by gcongr
    _ = _ := by ring

#print axioms divisorCoeff_blocks_prime_power
#print axioms prime_power_weight_le_divisorCoeff
#print axioms rootNat_multiplicative
#print axioms root_weight_le_convolution
#print axioms rootNat_harmonic_eventual_bound
#print axioms weightedRoots_le_root_convolution_mass
#print axioms weightedRoots_rootMean_bound
#print axioms divisorMoment_rootMean_bound

end Erdos975RootMeanSieve975
