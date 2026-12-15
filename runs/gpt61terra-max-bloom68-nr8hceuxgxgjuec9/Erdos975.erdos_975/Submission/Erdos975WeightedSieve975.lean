import Submission.Erdos975PolynomialCutoff975
import Submission.Erdos975DivisorMoments975
import Submission.Erdos975Periodic

/-!
# Weighted polynomial-congruence sieve and divisor moments

A fixed polynomial-power bound, Landreau's inequality, periodic root counting,
uniform prime-power bounds, and the elementary harmonic moment inequality give
an unconditional `N (1 + log N)^K` bound for every fixed positive moment of
`τ(max(f(n),0))`.  No prime number theorem, Mertens estimate, or conjectural
assertion is used.  The exponent here is large and is not the sharp exponent.
-/

open Polynomial Finset Filter
namespace Erdos975WeightedSieve975

open Erdos975SourceAudit Erdos975RootResidues Erdos975RootMajorant975
open Erdos975PolynomialCutoff975 Erdos975Landreau975 Erdos975DivisorMoments975

/-- The integer congruence predicate, meaningful even at nonpositive values. -/
def rootPredicate (f : ℤ[X]) (q n : ℕ) : Prop := (q : ℤ) ∣ f.eval (n : ℤ)

noncomputable instance (f : ℤ[X]) (q : ℕ) : DecidablePred (rootPredicate f q) :=
  Classical.decPred _

lemma rootPredicate_periodic (f : ℤ[X]) (q : ℕ) :
    Function.Periodic (rootPredicate f q) q := by
  intro n
  apply propext
  change (q : ℤ) ∣ f.eval ((n + q : ℕ) : ℤ) ↔ (q : ℤ) ∣ f.eval (n : ℤ)
  rw [← isRoot_natCast_iff_dvd f q (n + q), ← isRoot_natCast_iff_dvd f q n]
  simp [Nat.cast_add]

/-- Positive representatives in a full period give exactly the root coefficient. -/
theorem root_period_card (f : ℤ[X]) (q : ℕ) :
    (((Ioc 0 q).filter (rootPredicate f q)).card : ℝ) = polynomialRootCoeff f q := by
  classical
  have hset : Ioc 0 q = Ico 1 (1 + q) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  have hcard : ((Ioc 0 q).filter (rootPredicate f q)).card =
      ((range q).filter (rootPredicate f q)).card := by
    rw [hset, Nat.filter_Ico_card_eq_of_periodic 1 q (rootPredicate f q)
      (rootPredicate_periodic f q), Nat.count_eq_card_filter_range]
  rw [hcard]
  have hs : (range q).filter (rootPredicate f q) =
      (range q).filter (fun n : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ)) := by
    ext n
    simp only [mem_filter, rootPredicate]
  rw [hs]
  change (congruenceRootCount f q : ℝ) = _
  exact congruenceRootCount_eq_rootCoeff f q

/-- Count of inputs `1 ≤ n ≤ N` satisfying the polynomial congruence. -/
noncomputable def rootCount (f : ℤ[X]) (q N : ℕ) : ℝ :=
  Erdos975Periodic.count (rootPredicate f q) N

/-- The standard `ρ(q) (N/q + 1)` upper bound. -/
theorem rootCount_le (f : ℤ[X]) (q N : ℕ) (hq : 0 < q) :
    rootCount f q N ≤ polynomialRootCoeff f q * ((N : ℝ) / q + 1) := by
  have h := (Erdos975Periodic.count_error_bounds (rootPredicate f q) q N hq
    (rootPredicate_periodic f q)).2
  rw [root_period_card f q] at h
  exact h

/-- For moduli at most the input cutoff, the periodic error is absorbed. -/
theorem rootCount_le_density (f : ℤ[X]) (q N : ℕ) (hq : 0 < q) (hqN : q ≤ N) :
    rootCount f q N ≤ 2 * (N : ℝ) * polynomialRootCoeff f q / q := by
  have hb := rootCount_le f q N hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hρ : 0 ≤ polynomialRootCoeff f q :=
    Erdos975LocalCorrection.polynomialRootCoeff_nonneg f q
  have hratio : (1 : ℝ) ≤ (N : ℝ) / q := by
    apply (le_div_iff₀ hqR).2
    simpa using (show (q : ℝ) ≤ N by exact_mod_cast hqN)
  have hh : polynomialRootCoeff f q * ((N : ℝ) / q + 1) ≤
      polynomialRootCoeff f q * (2 * ((N : ℝ) / q)) := by
    gcongr
    linarith
  calc
    rootCount f q N ≤ polynomialRootCoeff f q * ((N : ℝ) / q + 1) := hb
    _ ≤ polynomialRootCoeff f q * (2 * ((N : ℝ) / q)) := hh
    _ = 2 * (N : ℝ) * polynomialRootCoeff f q / q := by ring

/-- The nonnegative value actually appearing in the specification. -/
def value (f : ℤ[X]) (n : ℕ) : ℕ := (f.eval (n : ℤ)).toNat

/-- Truncated positive-input divisor moment. -/
noncomputable def divisorMoment (f : ℤ[X]) (r N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, (tau (value f n) : ℝ) ^ r

/-- The weighted sum of congruence counts. -/
noncomputable def weightedRoots (f : ℤ[X]) (E N : ℕ) : ℝ :=
  ∑ q ∈ Ioc 0 N, ((tau q) ^ E : ℝ) * rootCount f q N

/-- Landreau's inequality followed by exact interchange of inputs and moduli.
This holds for arbitrary integer coefficients and does not require positivity. -/
theorem divisorMoment_le_weightedRoots (f : ℤ[X]) (r N : ℕ) (hr : 0 < r)
    (hN : 2 ≤ N) :
    divisorMoment f r N ≤ (2 ^ (2 * coefficientPower f * r) : ℝ) *
      weightedRoots f (2 * coefficientPower f * r) N := by
  classical
  let E := 2 * coefficientPower f * r
  let W : ℕ → ℝ := fun q ↦ ((tau q) ^ E : ℝ)
  have hpoint (n : ℕ) (hn : n ∈ Ioc 0 N) :
      ((tau (value f n)) ^ r : ℝ) ≤ (2 ^ E : ℝ) *
        ∑ q ∈ Ioc 0 N, if rootPredicate f q n then W q else 0 := by
    by_cases hv : value f n = 0
    · have hz : (tau (value f n) : ℝ) ^ r = 0 := by
        simp [hv, tau, hr.ne']
      rw [hz]
      positivity
    · have hvpos : 0 < value f n := Nat.pos_of_ne_zero hv
      have hvalpos : 0 ≤ f.eval (n : ℤ) := by
        by_contra h
        have hh : f.eval (n : ℤ) ≤ 0 := by omega
        have hz : (f.eval (n : ℤ)).toNat = 0 := Int.toNat_of_nonpos hh
        exact hv (by simpa [value] using hz)
      have hvcast : ((value f n : ℕ) : ℤ) = f.eval (n : ℤ) :=
        Int.toNat_of_nonneg hvalpos
      have hsize : value f n ≤ N ^ coefficientPower f :=
        value_le_cutoff_pow f N n hN (mem_Ioc.mp hn).2
      have hland := landreau_of_pow_bound N (coefficientPower f) r (value f n) hN hv hsize
      have hsubset : (value f n).divisors.filter (fun q ↦ q ≤ N) ⊆
          (Ioc 0 N).filter (fun q ↦ rootPredicate f q n) := by
        intro q hq
        have hq' := mem_filter.mp hq
        have hdvd : q ∣ value f n := (Nat.mem_divisors.mp hq'.1).1
        have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hdvd hvpos
        have hi : (q : ℤ) ∣ f.eval (n : ℤ) := by
          rw [← hvcast]
          exact Int.natCast_dvd_natCast.mpr hdvd
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqpos, hq'.2⟩, hi⟩
      have hsum : (∑ q ∈ (value f n).divisors.filter (fun q ↦ q ≤ N), W q) ≤
          ∑ q ∈ Ioc 0 N, if rootPredicate f q n then W q else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro q _ _; dsimp [W]; positivity)
      have hlandR : ((tau (value f n)) ^ r : ℝ) ≤ (2 ^ E : ℝ) *
          ∑ q ∈ (value f n).divisors.filter (fun q ↦ q ≤ N), W q := by
        dsimp [E, W]
        exact_mod_cast hland
      exact hlandR.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  unfold divisorMoment
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (2 ^ E : ℝ) *
        ∑ q ∈ Ioc 0 N, if rootPredicate f q n then W q else 0 :=
      Finset.sum_le_sum hpoint
    _ = (2 ^ E : ℝ) * ∑ q ∈ Ioc 0 N,
        ∑ n ∈ Ioc 0 N, if rootPredicate f q n then W q else 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (2 ^ E : ℝ) * weightedRoots f E N := by
      congr 1
      unfold weightedRoots rootCount Erdos975Periodic.count
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [W]
      split_ifs <;> simp

/-- Bounding each root count by its density and each density by a `τ`-power. -/
theorem weightedRoots_le_harmonic_moment (f : ℤ[X]) (E C N : ℕ) (hN : 1 ≤ N)
    (hroot : ∀ q : ℕ, polynomialRootCoeff f q ≤ ((tau q) ^ C : ℕ)) :
    weightedRoots f E N ≤ 2 * (N : ℝ) *
      (1 + Real.log (N : ℝ)) ^ (2 ^ (E + C)) := by
  have hstep : weightedRoots f E N ≤ 2 * (N : ℝ) *
      ∑ q ∈ Ioc 0 N, ((tau q) ^ (E + C) : ℝ) / q := by
    unfold weightedRoots
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hq0 := (mem_Ioc.mp hq).1
    have hqN := (mem_Ioc.mp hq).2
    have hc := rootCount_le_density f q N hq0 hqN
    have hw : 0 ≤ ((tau q) ^ E : ℝ) := by positivity
    have hρ := hroot q
    have hρ' : polynomialRootCoeff f q ≤ ((tau q : ℝ) ^ C) := by
      simpa only [Nat.cast_pow] using hρ
    have hqR : 0 ≤ (q : ℝ) := by positivity
    have hNreal : 0 ≤ (N : ℝ) := by positivity
    have hwc := mul_le_mul_of_nonneg_left hc hw
    have hfactor : 2 * (N : ℝ) * polynomialRootCoeff f q / q ≤
        2 * (N : ℝ) * ((tau q : ℝ) ^ C) / q := by
      gcongr
    have hwc' := mul_le_mul_of_nonneg_left hfactor hw
    calc
      ((tau q) ^ E : ℝ) * rootCount f q N ≤
          ((tau q) ^ E : ℝ) * (2 * (N : ℝ) * polynomialRootCoeff f q / q) := hwc
      _ ≤ ((tau q) ^ E : ℝ) * (2 * (N : ℝ) * (tau q : ℝ) ^ C / q) := hwc'
      _ = 2 * (N : ℝ) * (((tau q) ^ (E + C) : ℝ) / q) := by
        simp only [pow_add]
        ring
  calc
    _ ≤ 2 * (N : ℝ) * ∑ q ∈ Ioc 0 N, ((tau q) ^ (E + C) : ℝ) / q := hstep
    _ ≤ 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ (E + C)) := by
      gcongr
      exact harmonic_tau_moment_le (E + C) N hN

/-- Completely explicit positive-moment estimate, conditional only on an
already supplied global root majorant. -/
theorem divisorMoment_explicit (f : ℤ[X]) (r C N : ℕ) (hr : 0 < r) (hN : 2 ≤ N)
    (hroot : ∀ q : ℕ, polynomialRootCoeff f q ≤ ((tau q) ^ C : ℕ)) :
    divisorMoment f r N ≤ (2 ^ (2 * coefficientPower f * r + 1) : ℝ) * (N : ℝ) *
      (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * coefficientPower f * r + C)) := by
  have h := divisorMoment_le_weightedRoots f r N hr hN
  have hw := weightedRoots_le_harmonic_moment f (2 * coefficientPower f * r) C N
    (by omega) hroot
  calc
    divisorMoment f r N ≤ (2 ^ (2 * coefficientPower f * r) : ℝ) *
        weightedRoots f (2 * coefficientPower f * r) N := h
    _ ≤ (2 ^ (2 * coefficientPower f * r) : ℝ) *
        (2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^
          (2 ^ (2 * coefficientPower f * r + C))) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- Every positive moment has an unconditional `N (1+log N)^K` bound for a
nonconstant separable integral polynomial, with explicitly displayed powers. -/
theorem divisorMoment_bound_separable (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (r : ℕ) (hr : 0 < r) :
    ∃ A > (0 : ℝ), ∃ K : ℕ, ∀ N : ℕ, 2 ≤ N →
      divisorMoment f r N ≤ A * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K := by
  obtain ⟨C, hC, hroot⟩ := rootCoeff_le_tau_pow_of_separable f hfdeg hsep
  refine ⟨2 ^ (2 * coefficientPower f * r + 1), by positivity,
    2 ^ (2 * coefficientPower f * r + C), ?_⟩
  intro N hN
  exact divisorMoment_explicit f r C N hr hN hroot

/-- The same moment bound for every nonconstant irreducible integer polynomial. -/
theorem divisorMoment_bound_irreducible (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (r : ℕ) (hr : 0 < r) :
    ∃ A > (0 : ℝ), ∃ K : ℕ, ∀ N : ℕ, 2 ≤ N →
      divisorMoment f r N ≤ A * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K := by
  apply divisorMoment_bound_separable f hfdeg _ r hr
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible f (hirr.isPrimitive hfdeg) hirr

#print axioms rootCount_le_density
#print axioms divisorMoment_le_weightedRoots
#print axioms weightedRoots_le_harmonic_moment
#print axioms divisorMoment_explicit
#print axioms divisorMoment_bound_separable
#print axioms divisorMoment_bound_irreducible

end Erdos975WeightedSieve975
