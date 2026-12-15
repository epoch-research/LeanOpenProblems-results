import Submission.Erdos975PrimeBandSieve975
import Submission.Erdos975RootMeanSieve975

/-!
# Prime-band sieve with multiplicative root weights

If each element of a finite set admits a coprime decomposition into a product
of `k` distinct primes in a specified band and a residual factor at most `N`,
then its total reciprocal root weight is bounded by the root harmonic mass at
`N` times the corresponding elementary symmetric prime-band weight.
Combining the explicit band bound with the positive root mean gives
superexponential decay in `k` times `O_f(log N)`.

The required coprime decompositions are assumptions here.  In particular this
file does not yet prove the smooth-divisor decomposition of the sharp Erdos
bound.
-/

open Polynomial Finset Filter ArithmeticFunction
open scoped Topology
namespace Erdos975RootBandSieve975

open Erdos975SourceAudit Erdos975RootResidues Erdos975DivisorMoments975
open Erdos975RootMeanSieve975 Erdos975PrimeIntervals975 Erdos975PrimeBandSieve975

/-- A multiplicative natural-valued arithmetic function, uniformly bounded at
primes, has a product bound on a set of distinct primes. -/
theorem arithmeticFunction_prime_product_le (a : ArithmeticFunction ℕ)
    (ha : a.IsMultiplicative) (T : Finset ℕ) (C : ℕ)
    (hprime : ∀ p ∈ T, p.Prime) (hbound : ∀ p ∈ T, a p ≤ C) :
    ((a (∏ p ∈ T, p) : ℕ) : ℝ) ≤ ∏ _p ∈ T, (C : ℝ) := by
  rw [ha.map_prod_of_prime T hprime, Nat.cast_prod]
  apply Finset.prod_le_prod (by intro p hp; positivity)
  intro p hp
  exact_mod_cast hbound p hp

/-- Pointwise majorant after a coprime factorization. -/
theorem arithmeticFunction_coprime_prime_factor_weight_le (a : ArithmeticFunction ℕ)
    (ha : a.IsMultiplicative) (T : Finset ℕ) (C u : ℕ)
    (hprime : ∀ p ∈ T, p.Prime) (hbound : ∀ p ∈ T, a p ≤ C)
    (hcop : (∏ p ∈ T, p).Coprime u) :
    ((a ((∏ p ∈ T, p) * u) : ℕ) : ℝ) / (((∏ p ∈ T, p) * u : ℕ) : ℝ) ≤
      (∏ p ∈ T, (C : ℝ) / (p : ℝ)) * (((a u : ℕ) : ℝ) / (u : ℝ)) := by
  let Q := ∏ p ∈ T, p
  have hb : ((a Q : ℕ) : ℝ) ≤ ∏ _p ∈ T, (C : ℝ) :=
    arithmeticFunction_prime_product_le a ha T C hprime hbound
  have hc : (∏ p ∈ T, (C : ℝ) / (p : ℝ)) =
      (∏ _p ∈ T, (C : ℝ)) / (Q : ℝ) := by
    rw [Finset.prod_div_distrib]
    dsimp [Q]
    rw [Nat.cast_prod]
  have hmul : a (Q * u) = a Q * a u := ha.map_mul_of_coprime hcop
  change ((a (Q * u) : ℕ) : ℝ) / ((Q * u : ℕ) : ℝ) ≤ _
  calc
    _ = (((a Q : ℕ) : ℝ) / (Q : ℝ)) * (((a u : ℕ) : ℝ) / (u : ℝ)) := by
      rw [hmul]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ ((∏ _p ∈ T, (C : ℝ)) / (Q : ℝ)) * (((a u : ℕ) : ℝ) / (u : ℝ)) := by
      gcongr
    _ = _ := by rw [hc]

/-- Sum over an arbitrary finite family with supplied coprime decompositions.
The choice of decomposition is injected into the set of all pairs
`(k-prime subset, residual factor)`; no uniqueness of factorization is
assumed of the supplied witnesses. -/
theorem coprime_prime_decomposition_mass_le (a : ArithmeticFunction ℕ)
    (ha : a.IsMultiplicative) (band S : Finset ℕ) (N k C : ℕ)
    (hprime : ∀ p ∈ band, p.Prime) (hbound : ∀ p ∈ band, a p ≤ C)
    (hfactor : ∀ m ∈ S, ∃ T ∈ band.powersetCard k, ∃ u ∈ Ioc 0 N,
      (∏ p ∈ T, p).Coprime u ∧ m = (∏ p ∈ T, p) * u) :
    (∑ m ∈ S, ((a m : ℕ) : ℝ) / (m : ℝ)) ≤
      subsetWeightMass band (fun p ↦ (C : ℝ) / (p : ℝ)) k * harmonicMass a N := by
  classical
  have hex (m : ℕ) : ∃ v : Finset ℕ × ℕ,
      m ∈ S → v.1 ∈ band.powersetCard k ∧ v.2 ∈ Ioc 0 N ∧
        (∏ p ∈ v.1, p).Coprime v.2 ∧ m = (∏ p ∈ v.1, p) * v.2 := by
    by_cases hm : m ∈ S
    · obtain ⟨T, hT, u, hu, hc, hmu⟩ := hfactor m hm
      exact ⟨(T, u), fun _ ↦ ⟨hT, hu, hc, hmu⟩⟩
    · exact ⟨(∅, 0), by simp [hm]⟩
  let choosePair : ℕ → Finset ℕ × ℕ := fun m ↦ Classical.choose (hex m)
  have hchoice (m : ℕ) (hm : m ∈ S) :
      (choosePair m).1 ∈ band.powersetCard k ∧ (choosePair m).2 ∈ Ioc 0 N ∧
        (∏ p ∈ (choosePair m).1, p).Coprime (choosePair m).2 ∧
        m = (∏ p ∈ (choosePair m).1, p) * (choosePair m).2 :=
    Classical.choose_spec (hex m) hm
  have hinj : Set.InjOn choosePair (S : Set ℕ) := by
    intro m hm n hn heq
    have hm' := (hchoice m hm).2.2.2
    have hn' := (hchoice n hn).2.2.2
    rw [heq] at hm'
    exact hm'.trans hn'.symm
  let W : Finset ℕ × ℕ → ℝ := fun v ↦
    (∏ p ∈ v.1, (C : ℝ) / (p : ℝ)) * (((a v.2 : ℕ) : ℝ) / (v.2 : ℝ))
  have himage : S.image choosePair ⊆ band.powersetCard k ×ˢ Ioc 0 N := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_product.mpr ⟨(hchoice m hm).1, (hchoice m hm).2.1⟩
  have hpoint (m : ℕ) (hm : m ∈ S) : ((a m : ℕ) : ℝ) / (m : ℝ) ≤ W (choosePair m) := by
    have hc := hchoice m hm
    have hTsub := (Finset.mem_powersetCard.mp hc.1).1
    have hTprime : ∀ p ∈ (choosePair m).1, p.Prime := fun p hp ↦ hprime p (hTsub hp)
    have hTbound : ∀ p ∈ (choosePair m).1, a p ≤ C := fun p hp ↦ hbound p (hTsub hp)
    have hh := arithmeticFunction_coprime_prime_factor_weight_le a ha (choosePair m).1 C
      (choosePair m).2 hTprime hTbound hc.2.2.1
    dsimp [W]
    have hstep := congrArg (fun n : ℕ ↦ ((a n : ℕ) : ℝ) / (n : ℝ)) hc.2.2.2
    exact hstep.le.trans hh
  calc
    _ ≤ ∑ m ∈ S, W (choosePair m) := Finset.sum_le_sum hpoint
    _ = ∑ v ∈ S.image choosePair, W v := (Finset.sum_image hinj).symm
    _ ≤ ∑ v ∈ band.powersetCard k ×ˢ Ioc 0 N, W v := by
      apply Finset.sum_le_sum_of_subset_of_nonneg himage
      intro v hv _
      dsimp [W]
      apply mul_nonneg
      · apply Finset.prod_nonneg
        intro p hp
        positivity
      · positivity
    _ = subsetWeightMass band (fun p ↦ (C : ℝ) / (p : ℝ)) k * harmonicMass a N := by
      dsimp [W, subsetWeightMass, harmonicMass]
      rw [Finset.sum_product]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- For an actual polynomial root count, the prime-band mass has
superexponential decay in the number of distinct selected primes.  The
coprime factorization condition is explicit. -/
theorem root_band_mass_le_of_coprime_factorization (f : ℤ[X]) (C : ℕ) (hC : 0 < C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      polynomialRootCoeff f (p ^ j) ≤ (C : ℝ))
    (y : ℝ) (hy : 1 < y) (N k : ℕ) (S : Finset ℕ)
    (hfactor : ∀ m ∈ S, ∃ T ∈ (primeInterval y (y ^ 2)).powersetCard k,
      ∃ u ∈ Ioc 0 N, (∏ p ∈ T, p).Coprime u ∧ m = (∏ p ∈ T, p) * u) :
    (∑ m ∈ S, polynomialRootCoeff f m / (m : ℝ)) ≤
      (4 * (C : ℝ) * Real.exp 1 / (k : ℝ)) ^ k * harmonicMass (rootNat f) N := by
  have hprime : ∀ p ∈ primeInterval y (y ^ 2), p.Prime := by
    intro p hp
    exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  have hbound : ∀ p ∈ primeInterval y (y ^ 2), rootNat f p ≤ C := by
    intro p hp
    have h := hroot p (hprime p hp) 1 (by omega)
    rw [pow_one, ← rootNat_cast] at h
    exact_mod_cast h
  have hsum := coprime_prime_decomposition_mass_le (rootNat f) (rootNat_multiplicative f)
    (primeInterval y (y ^ 2)) S N k C hprime hbound hfactor
  have hband := weighted_prime_band_subsets_le y (C : ℝ) hy (by exact_mod_cast hC) k
  have hmass : 0 ≤ harmonicMass (rootNat f) N := by
    unfold harmonicMass
    positivity
  calc
    (∑ m ∈ S, polynomialRootCoeff f m / (m : ℝ)) =
        ∑ m ∈ S, ((rootNat f m : ℕ) : ℝ) / (m : ℝ) := by simp only [rootNat_cast]
    _ ≤ subsetWeightMass (primeInterval y (y ^ 2)) (fun p ↦ (C : ℝ) / (p : ℝ)) k *
        harmonicMass (rootNat f) N := hsum
    _ ≤ (4 * (C : ℝ) * Real.exp 1 / (k : ℝ)) ^ k * harmonicMass (rootNat f) N :=
      mul_le_mul_of_nonneg_right hband hmass

/-- The positive all-degree root mean makes the root-band estimate logarithmic,
uniformly over all bands, cardinalities, and finite sets with the supplied
coprime decompositions. -/
theorem root_band_mass_eventually_log (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (C : ℕ) (hC : 0 < C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      polynomialRootCoeff f (p ^ j) ≤ (C : ℝ)) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ y : ℝ, 1 < y → ∀ k : ℕ, ∀ S : Finset ℕ,
      (∀ m ∈ S, ∃ T ∈ (primeInterval y (y ^ 2)).powersetCard k,
        ∃ u ∈ Ioc 0 N, (∏ p ∈ T, p).Coprime u ∧ m = (∏ p ∈ T, p) * u) →
      (∑ m ∈ S, polynomialRootCoeff f m / (m : ℝ)) ≤
        (4 * (C : ℝ) * Real.exp 1 / (k : ℝ)) ^ k *
          (B * (1 + Real.log (N : ℝ))) := by
  obtain ⟨B, hB, hmean⟩ := rootNat_harmonic_eventual_bound f hfdeg hirr
  refine ⟨B, hB, ?_⟩
  filter_upwards [hmean] with N hN
  intro y hy k S hfactor
  have hb := root_band_mass_le_of_coprime_factorization f C hC hroot y hy N k S hfactor
  have hdecay : 0 ≤ (4 * (C : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by positivity
  exact hb.trans (mul_le_mul_of_nonneg_left hN hdecay)

#print axioms arithmeticFunction_prime_product_le
#print axioms arithmeticFunction_coprime_prime_factor_weight_le
#print axioms coprime_prime_decomposition_mass_le
#print axioms root_band_mass_le_of_coprime_factorization
#print axioms root_band_mass_eventually_log

end Erdos975RootBandSieve975
