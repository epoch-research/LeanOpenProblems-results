import Submission.Erdos975PowerExceptional975
import Submission.Erdos975PowerThreshold975

/-!
# Discarding the large-prime-power exceptional inputs

This is the large-prime-power exceptional-set step in the sharp Erdős upper
bound.  The source's real threshold `N^(1/(8 (log log N)^2))` and prime-base
cutoff `p ≤ N^(1/2)` are used literally.  The exceptional power itself can
exceed `N`, and the polynomial value can be negative or zero.

For nonconstant separable integral polynomials we prove arbitrary logarithmic
savings for the cardinality and for the total divisor weight.  In particular,
the total exceptional `τ`-weight is `O_f(N)`.  This is one component of the
sharp upper-bound proof; it does not assert the full sharp upper bound.
-/

open Finset Polynomial Filter
open scoped Topology ArithmeticFunction.sigma
namespace Erdos975PowerDiscard975

open Erdos975PowerExceptional975 Erdos975PowerThreshold975
open Erdos975WeightedSieve975 Erdos975Landreau975 Erdos975SourceAudit

/-- Exactly the set in the large-prime-power step, with the exponent and
prime power itself unbounded. -/
noncomputable def sourceExceptionalInputs (f : ℤ[X]) (N : ℕ) : Finset ℕ :=
  largePowerInputs f N (sourcePowerThreshold N)

/-- Squaring the prime-base cutoff introduces no rounding discrepancy. -/
theorem nat_square_le_iff_real_half_power (p N : ℕ) :
    p ^ 2 ≤ N ↔ (p : ℝ) ≤ (N : ℝ) ^ (1 / (2 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

/-- Membership in the exceptional set expressed exactly with the source's
real cutoffs and with integer divisibility of the polynomial value. -/
theorem mem_sourceExceptionalInputs_iff (f : ℤ[X]) (N n : ℕ) :
    n ∈ sourceExceptionalInputs f N ↔
      1 ≤ n ∧ n ≤ N ∧ ∃ p k : ℕ, p.Prime ∧
        (p : ℝ) ≤ (N : ℝ) ^ (1 / (2 : ℝ)) ∧ 1 < k ∧
        (N : ℝ) ^ (1 / (8 * (Real.log (Real.log (N : ℝ))) ^ 2)) ≤
          ((p ^ k : ℕ) : ℝ) ∧ ((p ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ) := by
  classical
  change n ∈ largePowerInputs f N (sourcePowerThreshold N) ↔ _
  simp only [largePowerInputs, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hn0, hnN⟩, p, k, hp, hpN, hk, hT, hdvd⟩
    exact ⟨by omega, hnN, p, k, hp, (nat_square_le_iff_real_half_power p N).mp hpN,
      by omega, hT, hdvd⟩
  · rintro ⟨hn0, hnN, p, k, hp, hpN, hk, hT, hdvd⟩
    exact ⟨⟨by omega, hnN⟩, p, k, hp,
      (nat_square_le_iff_real_half_power p N).mpr hpN, by omega, hT, hdvd⟩

/-- Explicit source-threshold count from any uniform prime-power root bound.
The constant `4*C` is independent of the desired logarithmic saving `A`; only
the eventual threshold in `N` depends on `A`. -/
theorem source_card_of_uniform_root_bound (f : ℤ[X]) (C : ℝ) (hC : 0 ≤ C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ C) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((sourceExceptionalInputs f N).card : ℝ) ≤
        4 * C * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ A := by
  let B := A + 2
  have hpoly := polylog_pow_eventually_le_nat (4 * B)
  have hsource := source_threshold_dominates_polylog (2 * B)
  filter_upwards [hpoly, hsource, eventually_ge_atTop (2 : ℕ)] with N hpolyN hsourceN hN
  let L : ℝ := 1 + Real.log (N : ℝ)
  let D : ℝ := L ^ B
  let T : ℝ := L ^ (2 * B)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hL : 0 < L := by dsimp [L]; linarith
  have hD : 0 < D := pow_pos hL B
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hDT : D ^ 2 ≤ T := by
    dsimp [D, T]
    rw [← pow_mul]
    have he : B * 2 = 2 * B := by omega
    rw [he]
  have hTN : T ^ 2 ≤ (N : ℝ) := by
    dsimp [T]
    rw [← pow_mul]
    have he : (2 * B) * 2 = 4 * B := by omega
    rw [he]
    exact hpolyN
  have hsub : sourceExceptionalInputs f N ⊆ largePowerInputs f N T := by
    apply largePowerInputs_antitone
    exact hsourceN
  have hcard : ((sourceExceptionalInputs f N).card : ℝ) ≤
      ((largePowerInputs f N T).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hbound := largePowerInputs_card_le_log_sq f N T D C (by omega) hT hTN hD hDT hC hroot
  change ((largePowerInputs f N T).card : ℝ) ≤ 4 * C * (N : ℝ) * L ^ 2 / L ^ B at hbound
  calc
    ((sourceExceptionalInputs f N).card : ℝ) ≤ ((largePowerInputs f N T).card : ℝ) := hcard
    _ ≤ 4 * C * (N : ℝ) * L ^ 2 / L ^ (A + 2) := hbound
    _ = 4 * C * (N : ℝ) / L ^ A := by
      rw [pow_add]
      field_simp

/-- Every nonconstant separable integer polynomial has the claimed exceptional
cardinality bound, with an arbitrary fixed logarithmic saving. -/
theorem source_card_sparse_separable (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (A : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ((sourceExceptionalInputs f N).card : ℝ) ≤
        C * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ A := by
  obtain ⟨C, hC, hroot⟩ := Erdos975RootMajorant975.uniform_prime_power_root_bound f hfdeg hsep
  refine ⟨4 * (C : ℝ), by positivity, ?_⟩
  simpa only [mul_assoc] using source_card_of_uniform_root_bound f C (by positivity) hroot A

/-- Absorbing the constant with one extra logarithm gives the exact sparse-set
hypothesis used by the second-moment discard lemma. -/
theorem source_card_eventually_le_separable (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((sourceExceptionalInputs f N).card : ℝ) ≤
        (N : ℝ) / (1 + Real.log (N : ℝ)) ^ A := by
  obtain ⟨C, hC, hbound⟩ := source_card_sparse_separable f hfdeg hsep (A + 1)
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hbound, hlog.eventually (eventually_ge_atTop C),
    eventually_ge_atTop (2 : ℕ)] with N hb hbig hN
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hCL : C ≤ L := by dsimp [L]; linarith
  have hf : C / L ≤ 1 := (div_le_one₀ hL).mpr hCL
  change ((sourceExceptionalInputs f N).card : ℝ) ≤ C * (N : ℝ) / L ^ (A + 1) at hb
  change ((sourceExceptionalInputs f N).card : ℝ) ≤ (N : ℝ) / L ^ A
  calc
    _ ≤ C * (N : ℝ) / L ^ (A + 1) := hb
    _ = (C / L) * ((N : ℝ) / L ^ A) := by
      rw [pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ 1 * ((N : ℝ) / L ^ A) := by gcongr
    _ = (N : ℝ) / L ^ A := by ring

/-- The original exceptional inputs have arbitrarily small first divisor
moment: an arbitrary fixed logarithmic saving, not merely `O_f(N)`. -/
theorem source_weighted_sparse_separable (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (M : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ sourceExceptionalInputs f N, (tau (value f n) : ℝ)) ≤
        C * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  obtain ⟨C, hC, A, hdiscard⟩ :=
    Erdos975ExceptionalSets975.discard_sparse_divisor_exceptional_set f hfdeg hsep M
  refine ⟨C, hC, ?_⟩
  filter_upwards [source_card_eventually_le_separable f hfdeg hsep A,
    eventually_ge_atTop (2 : ℕ)] with N hcard hN
  exact hdiscard N hN (sourceExceptionalInputs f N)
    (largePowerInputs_subset f N (sourcePowerThreshold N)) hcard

/-- The exceptional-cardinality statement in the specification's irreducible
case, without requiring positivity of polynomial values. -/
theorem source_card_sparse_irreducible (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (A : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ((sourceExceptionalInputs f N).card : ℝ) ≤
        C * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ A := by
  apply source_card_sparse_separable f hfdeg _ A
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- Divisor-weight saving for nonconstant irreducible integer polynomials. -/
theorem source_weighted_sparse_irreducible (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (M : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ sourceExceptionalInputs f N, (tau (value f n) : ℝ)) ≤
        C * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  apply source_weighted_sparse_separable f hfdeg _ M
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- Comparison of an arbitrary real logarithmic power with a sufficiently
large integral polylogarithmic power. -/
theorem log_rpow_le_polylog_natpow_eventually (a : ℝ) (m : ℕ) (ha : a ≤ m) :
    ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ a ≤ (1 + Real.log (N : ℝ)) ^ m := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ))] with N hN
  calc
    (Real.log (N : ℝ)) ^ a ≤ (Real.log (N : ℝ)) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN ha
    _ = (Real.log (N : ℝ)) ^ m := Real.rpow_natCast _ _
    _ ≤ (1 + Real.log (N : ℝ)) ^ m :=
      pow_le_pow_left₀ (by linarith) (by linarith) m

/-- One constant depending only on `f` works for *every real* logarithmic
saving, with the threshold in `N` allowed to depend on the saving. -/
theorem source_card_all_real_savings_separable (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ C > (0 : ℝ), ∀ a : ℝ, ∀ᶠ N : ℕ in atTop,
      ((sourceExceptionalInputs f N).card : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ a := by
  obtain ⟨K, hK, hroot⟩ := Erdos975RootMajorant975.uniform_prime_power_root_bound f hfdeg hsep
  refine ⟨4 * (K : ℝ), by positivity, ?_⟩
  intro a
  obtain ⟨m, hm⟩ := exists_nat_ge a
  have hcard := source_card_of_uniform_root_bound f K (by positivity) hroot m
  have hpow := log_rpow_le_polylog_natpow_eventually a m hm
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcard, hpow, hlog.eventually (eventually_ge_atTop (1 : ℝ))] with N hc hp hn
  have hden : 0 < (Real.log (N : ℝ)) ^ a := Real.rpow_pos_of_pos (by linarith) a
  exact hc.trans (div_le_div_of_nonneg_left (by positivity) hden hp)

/-- Literal `N/(log N)^a` exceptional-cardinality estimate for every real
`a`, uniformly in `a` apart from the starting point. -/
theorem source_card_all_real_savings_irreducible (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ C > (0 : ℝ), ∀ a : ℝ, ∀ᶠ N : ℕ in atTop,
      ((sourceExceptionalInputs f N).card : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ a := by
  apply source_card_all_real_savings_separable f hfdeg
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- The second moment actually gives an arbitrary real logarithmic saving
with eventual coefficient one. -/
theorem source_weighted_eventually_le_real_separable (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hsep : (f.map (Int.castRingHom ℚ)).Separable) (a : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ sourceExceptionalInputs f N, (tau (value f n) : ℝ)) ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ a := by
  obtain ⟨m, hm⟩ := exists_nat_ge a
  obtain ⟨C, hC, hbound⟩ := source_weighted_sparse_separable f hfdeg hsep (m + 1)
  have hpow := log_rpow_le_polylog_natpow_eventually a m hm
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hbound, hpow, hlog.eventually (eventually_ge_atTop C),
    hlog.eventually (eventually_ge_atTop (1 : ℝ))] with N hb hp hCbig hlogN
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hCL : C ≤ L := by dsimp [L]; linarith
  have hf : C / L ≤ 1 := (div_le_one₀ hL).mpr hCL
  have hden : 0 < (Real.log (N : ℝ)) ^ a := Real.rpow_pos_of_pos (by linarith) a
  change (Real.log (N : ℝ)) ^ a ≤ L ^ m at hp
  change (∑ n ∈ sourceExceptionalInputs f N, (tau (value f n) : ℝ)) ≤
    C * (N : ℝ) / L ^ (m + 1) at hb
  calc
    _ ≤ C * (N : ℝ) / L ^ (m + 1) := hb
    _ = (C / L) * ((N : ℝ) / L ^ m) := by
      rw [pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (N : ℝ) / L ^ m := by
      calc
        _ ≤ 1 * ((N : ℝ) / L ^ m) := by gcongr
        _ = _ := one_mul _
    _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ a :=
      div_le_div_of_nonneg_left (by positivity) hden hp

/-- The arbitrary-real-saving bound written in precisely the `σ 0` and
natural-floor notation of the specification. -/
theorem source_spec_weight_eventually_le_real (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (a : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ sourceExceptionalInputs f N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ a := by
  have hsep := Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr
  have h := source_weighted_eventually_le_real_separable f hfdeg hsep a
  filter_upwards [h] with N hN
  simpa [value, tau, Nat.floor_int, ArithmeticFunction.sigma_zero_apply] using hN

/-- The requested `O_f(N)` exceptional `τ`-mass, expressed directly using
`σ 0` and the natural floor of the integer value as in `Submission.Spec`. -/
theorem source_exceptional_spec_weight_O_N (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ sourceExceptionalInputs f N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
        C * (N : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := source_weighted_sparse_irreducible f hfdeg hirr 0
  refine ⟨C, by linarith, ?_⟩
  filter_upwards [hbound] with N hN
  simpa [value, tau, Nat.floor_int, ArithmeticFunction.sigma_zero_apply] using hN

#print axioms nat_square_le_iff_real_half_power
#print axioms mem_sourceExceptionalInputs_iff
#print axioms source_card_of_uniform_root_bound
#print axioms source_card_sparse_separable
#print axioms source_card_eventually_le_separable
#print axioms source_weighted_sparse_separable
#print axioms source_card_sparse_irreducible
#print axioms source_weighted_sparse_irreducible
#print axioms log_rpow_le_polylog_natpow_eventually
#print axioms source_card_all_real_savings_separable
#print axioms source_card_all_real_savings_irreducible
#print axioms source_weighted_eventually_le_real_separable
#print axioms source_spec_weight_eventually_le_real
#print axioms source_exceptional_spec_weight_O_N

end Erdos975PowerDiscard975
