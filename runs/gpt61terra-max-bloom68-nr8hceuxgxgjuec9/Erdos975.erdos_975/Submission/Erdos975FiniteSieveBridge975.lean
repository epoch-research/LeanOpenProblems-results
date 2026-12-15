import Submission.Erdos975SmoothPrimeBand975
import Submission.Erdos975RootBandSieve975
import Submission.Erdos975PowerDiscard975

/-!
# From the finite divisor alternative to the existing root-band sieve

The band subfamilies are independent of the integer being divided.  This file
proves a finite cover of every smooth-divisor family, supplies the coprime
factorizations required by `root_band_mass_eventually_log`, and connects the
regularity hypotheses to the existing exceptional sets.
-/

open Finset Polynomial Filter
open scoped Topology
namespace Erdos975FiniteSieveBridge975

open Erdos975FiniteDivisor975 Erdos975SmoothPrimeBand975
  Erdos975RootBandSieve975 Erdos975SourceAudit Erdos975RootMeanSieve975
  Erdos975DivisorMoments975 Erdos975Landreau975 Erdos975WeightedSieve975
  Erdos975ExceptionalSets975 Erdos975PowerExceptional975 Erdos975PowerDiscard975
  Erdos975PowerThreshold975 Erdos975PolynomialCutoff975

/-- Divisors of `m` in a specified dyadic-band subfamily. -/
noncomputable def bandedDivisors (N r t m : ℕ) : Finset ℕ := by
  classical
  exact (bandedSmoothFamily N r t).filter (fun d ↦ d ∣ m)

/-- The `t`-index obtained in the band extraction has the simple uniform
finite bound `t ≤ ⌊8L⌋`. -/
theorem band_index_le_floor (r t : ℕ) (L : ℝ) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hbound : (r : ℝ) * (2 : ℝ) ^ (t - 1) ≤ 8 * L) :
    t ≤ ⌊8 * L⌋₊ := by
  have ht_pow : t ≤ (2 : ℕ) ^ (t - 1) := by
    have hh := Nat.lt_two_pow_self (n := t - 1)
    omega
  have htR : (t : ℝ) ≤ (2 : ℝ) ^ (t - 1) := by exact_mod_cast ht_pow
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpow : 0 ≤ (2 : ℝ) ^ (t - 1) := by positivity
  have hscale : (2 : ℝ) ^ (t - 1) ≤ (r : ℝ) * (2 : ℝ) ^ (t - 1) := by
    simpa using mul_le_mul_of_nonneg_right hrR hpow
  exact Nat.le_floor (htR.trans (hscale.trans hbound))

/-- Every divisor in the smooth family belongs to one of finitely many
sieve-compatible band subfamilies. -/
theorem smooth_divisors_subset_banded_union (N r m : ℕ) (L : ℝ)
    (hN : 2 ≤ N) (hr : 2 ≤ r) (hL : 0 < L) (hm : m ≠ 0)
    (hfew : (m.primeFactors.card : ℝ) ≤ L) (hregular : PowerRegular N L m) :
    smoothDivisors N r m ⊆
      (Icc 1 ⌊8 * L⌋₊).biUnion (fun t ↦ bandedDivisors N r t m) := by
  classical
  intro d hd
  obtain ⟨t, ht, hbound, hw⟩ :=
    smooth_divisor_has_prime_band N r m d L hN hr hL hm hfew hregular hd
  have htmax := band_index_le_floor r t L (by omega) ht hbound
  have hd' := Finset.mem_filter.mp hd
  apply Finset.mem_biUnion.mpr
  refine ⟨t, Finset.mem_Icc.mpr ⟨ht, htmax⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨mem_bandedSmoothFamily.mpr ⟨hd'.1, hw⟩, hd'.2⟩

/-- A cardinality form of the preceding cover; overlap only enlarges the sum. -/
theorem card_smooth_divisors_le_sum_bands (N r m : ℕ) (L : ℝ)
    (hN : 2 ≤ N) (hr : 2 ≤ r) (hL : 0 < L) (hm : m ≠ 0)
    (hfew : (m.primeFactors.card : ℝ) ≤ L) (hregular : PowerRegular N L m) :
    (smoothDivisors N r m).card ≤
      ∑ t ∈ Icc 1 ⌊8 * L⌋₊, (bandedDivisors N r t m).card := by
  classical
  exact (Finset.card_le_card
    (smooth_divisors_subset_banded_union N r m L hN hr hL hm hfew hregular)).trans
      Finset.card_biUnion_le

/-- A pointwise alternative expressed entirely in terms of small divisors and
the finite sum of the banded families. -/
theorem regular_divisor_alternative_sum_bands (N D m : ℕ) (L : ℝ)
    (hN : 2 ≤ N) (hL : 0 < L) (hm : m ≠ 0) (hsize : m ≤ N ^ D)
    (hfew : (m.primeFactors.card : ℝ) ≤ L) (hregular : PowerRegular N L m) :
    tau m ≤ divisorConstant D * (smallDivisors N m).card ∨
      ∃ r : ℕ, 2 ≤ r ∧ (r : ℝ) ≤ 8 * L ∧
        tau m ≤ (divisorConstant D) ^ r *
          ∑ t ∈ Icc 1 ⌊8 * L⌋₊, (bandedDivisors N r t m).card := by
  rcases regular_divisor_smooth_alternative N D m L hN hL hm hsize hfew hregular with
    hsmall | ⟨r, hr, hrL, _, hcard, _⟩
  · exact Or.inl hsmall
  · exact Or.inr ⟨r, hr, hrL, hcard.trans (Nat.mul_le_mul_left _
      (card_smooth_divisors_le_sum_bands N r m L hN hr hL hm hfew hregular))⟩


/-- Replace the one unknown rank in the alternative by a nonnegative finite
sum over all ranks.  This is the pointwise form needed before interchanging
the divisor, band and polynomial-input sums. -/
theorem regular_divisor_all_ranks_sum_bound (N D m : ℕ) (L : ℝ)
    (hN : 2 ≤ N) (hL : 0 < L) (hm : m ≠ 0) (hsize : m ≤ N ^ D)
    (hfew : (m.primeFactors.card : ℝ) ≤ L) (hregular : PowerRegular N L m) :
    tau m ≤ divisorConstant D * (smallDivisors N m).card +
      ∑ r ∈ Icc 2 ⌊8 * L⌋₊, (divisorConstant D) ^ r *
        ∑ t ∈ Icc 1 ⌊8 * L⌋₊, (bandedDivisors N r t m).card := by
  classical
  rcases regular_divisor_alternative_sum_bands N D m L hN hL hm hsize hfew hregular with
    hsmall | ⟨r, hr, hrL, hlarge⟩
  · omega
  · have hrmem : r ∈ Icc 2 ⌊8 * L⌋₊ :=
      Finset.mem_Icc.mpr ⟨hr, Nat.le_floor hrL⟩
    have hterm : (divisorConstant D) ^ r *
        (∑ t ∈ Icc 1 ⌊8 * L⌋₊, (bandedDivisors N r t m).card) ≤
      ∑ a ∈ Icc 2 ⌊8 * L⌋₊, (divisorConstant D) ^ a *
        ∑ t ∈ Icc 1 ⌊8 * L⌋₊, (bandedDivisors N a t m).card :=
      Finset.single_le_sum (f := fun a ↦ (divisorConstant D) ^ a *
        ∑ t ∈ Icc 1 ⌊8 * L⌋₊, (bandedDivisors N a t m).card)
        (by intro _ _; exact Nat.zero_le _) hrmem
    omega

/-- The existing prime-band sieve applies to the newly constructed family
without any additional factorization assumption. -/
theorem banded_smooth_root_mass_le (f : ℤ[X]) (C : ℕ) (hC : 0 < C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      polynomialRootCoeff f (p ^ j) ≤ (C : ℝ))
    (N r t : ℕ) (hN : 2 ≤ N) (hr : 0 < r) :
    (∑ m ∈ bandedSmoothFamily N r t, polynomialRootCoeff f m / (m : ℝ)) ≤
      (4 * (C : ℝ) * Real.exp 1 / (((r * t) / 100 : ℕ) : ℝ)) ^ ((r * t) / 100) *
        harmonicMass (rootNat f) N := by
  apply root_band_mass_le_of_coprime_factorization f C hC hroot
    (bandBase N r t) (bandBase_gt_one N r t hN hr) N ((r * t) / 100)
  intro m hm
  obtain ⟨T, hT, _, u, hu, hcop, heq⟩ := (mem_bandedSmoothFamily.mp hm).2
  exact ⟨T, hT, u, hu, hcop, heq⟩

/-- Direct specialization of `root_band_mass_eventually_log` to the banded
smooth families; the bound is uniform in both rank and band. -/
theorem banded_smooth_root_mass_eventually_log (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (C : ℕ) (hC : 0 < C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
      polynomialRootCoeff f (p ^ j) ≤ (C : ℝ)) :
    ∃ B > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ r t : ℕ, 0 < r →
      (∑ m ∈ bandedSmoothFamily N r t, polynomialRootCoeff f m / (m : ℝ)) ≤
        (4 * (C : ℝ) * Real.exp 1 / (((r * t) / 100 : ℕ) : ℝ)) ^ ((r * t) / 100) *
          (B * (1 + Real.log (N : ℝ))) := by
  obtain ⟨B, hB, hb⟩ := root_band_mass_eventually_log f hfdeg hirr C hC hroot
  refine ⟨B, hB, ?_⟩
  filter_upwards [hb, Filter.eventually_ge_atTop (2 : ℕ)] with N hmass hN
  intro r t hr
  apply hmass (bandBase N r t) (bandBase_gt_one N r t hN hr)
    ((r * t) / 100) (bandedSmoothFamily N r t)
  intro m hm
  obtain ⟨T, hT, _, u, hu, hcop, heq⟩ := (mem_bandedSmoothFamily.mp hm).2
  exact ⟨T, hT, u, hu, hcop, heq⟩


/-- The source's (unrounded) upper bound for the number of distinct prime
factors. -/
noncomputable def sourcePrimeCountLimit (N : ℕ) : ℝ :=
  (Real.log (Real.log (N : ℝ))) ^ 2

/-- Outside the existing many-prime exceptional set, the exact real bound on
the number of distinct prime factors follows, using `⌊L⌋+1` as its integer
threshold. -/
theorem few_primes_of_not_manyPrimeInputs (f : ℤ[X]) (N n : ℕ) (L : ℝ)
    (hL : 0 ≤ L) (hn : n ∈ Ioc 0 N) (hv : value f n ≠ 0)
    (hnot : n ∉ manyPrimeInputs f N (⌊L⌋₊ + 1)) :
    ((value f n).primeFactors.card : ℝ) ≤ L := by
  classical
  have hc : (value f n).primeFactors.card ≤ ⌊L⌋₊ := by
    by_contra h
    have hmany : ⌊L⌋₊ + 1 ≤ (value f n).primeFactors.card := by omega
    apply hnot
    exact Finset.mem_filter.mpr ⟨hn, hv, hmany⟩
  have hcR : ((value f n).primeFactors.card : ℝ) ≤ (⌊L⌋₊ : ℝ) := by exact_mod_cast hc
  exact hcR.trans (Nat.floor_le hL)

/-- Outside the source large-power exceptional set, the absolute polynomial
value is power-regular at the exact same real threshold.  This also covers
negative values and does not require nonvanishing. -/
theorem abs_value_regular_of_not_sourceExceptional (f : ℤ[X]) (N n : ℕ)
    (hn : n ∈ Ioc 0 N) (hnot : n ∉ sourceExceptionalInputs f N) :
    PowerRegular N (sourcePrimeCountLimit N) (f.eval (n : ℤ)).natAbs := by
  classical
  intro p k hp hpN hk hdiv
  by_contra hcut
  apply hnot
  change n ∈ largePowerInputs f N (sourcePowerThreshold N)
  apply Finset.mem_filter.mpr
  refine ⟨hn, p, k, hp, hpN, hk, ?_, (Int.natCast_dvd).mpr hdiv⟩
  change primePowerThreshold N (sourcePrimeCountLimit N) ≤ ((p ^ k : ℕ) : ℝ)
  exact le_of_not_gt hcut

/-- The same regularity statement for the truncated nonzero value used by the
Lean specification.  Nonzero truncation forces the integer value positive. -/
theorem value_regular_of_not_sourceExceptional (f : ℤ[X]) (N n : ℕ)
    (hn : n ∈ Ioc 0 N) (hv : value f n ≠ 0)
    (hnot : n ∉ sourceExceptionalInputs f N) :
    PowerRegular N (sourcePrimeCountLimit N) (value f n) := by
  have hpos : 0 ≤ f.eval (n : ℤ) := by
    by_contra hh
    have hnonpos : f.eval (n : ℤ) ≤ 0 := by omega
    exact hv (by simpa [value] using Int.toNat_of_nonpos hnonpos)
  have heq : (f.eval (n : ℤ)).natAbs = value f n := by
    apply Int.natCast_inj.mp
    have heq' := (Int.natAbs_of_nonneg hpos).trans (Int.toNat_of_nonneg hpos).symm
    simpa only [value] using heq'
  rw [← heq]
  exact abs_value_regular_of_not_sourceExceptional f N n hn hnot

/-- The source parameter is positive for all sufficiently large integer
cutoffs. -/
theorem sourcePrimeCountLimit_eventually_pos :
    ∀ᶠ N : ℕ in atTop, 0 < sourcePrimeCountLimit N := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hlog.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with N hN
  exact sq_pos_of_pos hN

/-- On every input outside the two existing exceptional sets, the finite
Erdős alternative applies directly to the polynomial value, with the
polynomial-size exponent supplied by the existing coefficient bound. -/
theorem polynomial_value_alternative_outside_exceptions (f : ℤ[X]) (N n : ℕ)
    (hN : 2 ≤ N) (hn : n ∈ Ioc 0 N) (hv : value f n ≠ 0)
    (hL : 0 < sourcePrimeCountLimit N)
    (hnotMany : n ∉ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1))
    (hnotPower : n ∉ sourceExceptionalInputs f N) :
    tau (value f n) ≤ divisorConstant (coefficientPower f) *
        (smallDivisors N (value f n)).card ∨
      ∃ r : ℕ, 2 ≤ r ∧ (r : ℝ) ≤ 8 * sourcePrimeCountLimit N ∧
        tau (value f n) ≤ (divisorConstant (coefficientPower f)) ^ r *
          ∑ t ∈ Icc 1 ⌊8 * sourcePrimeCountLimit N⌋₊,
            (bandedDivisors N r t (value f n)).card := by
  have hfew := few_primes_of_not_manyPrimeInputs f N n (sourcePrimeCountLimit N)
    hL.le hn hv hnotMany
  have hregular := value_regular_of_not_sourceExceptional f N n hn hv hnotPower
  have hsize : value f n ≤ N ^ coefficientPower f :=
    value_le_cutoff_pow f N n hN (Finset.mem_Ioc.mp hn).2
  exact regular_divisor_alternative_sum_bands N (coefficientPower f) (value f n)
    (sourcePrimeCountLimit N) hN hL hv hsize hfew hregular


/-- A summable-rank, finite combinatorial majorant for every nonexceptional
polynomial input.  Zero or negative polynomial values need no separate
exception: their truncated divisor count is zero. -/
theorem polynomial_value_all_ranks_bound_outside_exceptions (f : ℤ[X]) (N n : ℕ)
    (hN : 2 ≤ N) (hn : n ∈ Ioc 0 N) (hL : 0 < sourcePrimeCountLimit N)
    (hnotMany : n ∉ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1))
    (hnotPower : n ∉ sourceExceptionalInputs f N) :
    tau (value f n) ≤ divisorConstant (coefficientPower f) *
        (smallDivisors N (value f n)).card +
      ∑ r ∈ Icc 2 ⌊8 * sourcePrimeCountLimit N⌋₊,
        (divisorConstant (coefficientPower f)) ^ r *
          ∑ t ∈ Icc 1 ⌊8 * sourcePrimeCountLimit N⌋₊,
            (bandedDivisors N r t (value f n)).card := by
  by_cases hv : value f n = 0
  · simp [hv, tau]
  · have hfew := few_primes_of_not_manyPrimeInputs f N n (sourcePrimeCountLimit N)
      hL.le hn hv hnotMany
    have hregular := value_regular_of_not_sourceExceptional f N n hn hv hnotPower
    have hsize : value f n ≤ N ^ coefficientPower f :=
      value_le_cutoff_pow f N n hN (Finset.mem_Ioc.mp hn).2
    exact regular_divisor_all_ranks_sum_bound N (coefficientPower f) (value f n)
      (sourcePrimeCountLimit N) hN hL hv hsize hfew hregular

#print axioms band_index_le_floor
#print axioms smooth_divisors_subset_banded_union
#print axioms card_smooth_divisors_le_sum_bands
#print axioms regular_divisor_alternative_sum_bands
#print axioms regular_divisor_all_ranks_sum_bound
#print axioms banded_smooth_root_mass_le
#print axioms banded_smooth_root_mass_eventually_log
#print axioms few_primes_of_not_manyPrimeInputs
#print axioms abs_value_regular_of_not_sourceExceptional
#print axioms value_regular_of_not_sourceExceptional
#print axioms sourcePrimeCountLimit_eventually_pos
#print axioms polynomial_value_alternative_outside_exceptions
#print axioms polynomial_value_all_ranks_bound_outside_exceptions

end Erdos975FiniteSieveBridge975
