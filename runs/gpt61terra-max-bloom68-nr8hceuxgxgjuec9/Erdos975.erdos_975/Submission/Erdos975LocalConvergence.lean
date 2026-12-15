import Submission.Erdos975EulerBridge
/-!
# Prime-power criterion for the ideal-convolution correction

The reverse direction below is a convergence theorem: a nonnegative
multiplicative function is summable once its positive prime-power tails are
summable.  Its proof bounds finite partial sums using Mathlib's finite smooth
number Euler product.  Applying it to coefficient norms reduces the positive
root-mean result to prime-power estimates and positive local correction
factors.  These hypotheses are not proved here for a general polynomial, and
the polynomial divisor-sum middle range remains a separate obstacle.
-/

open Polynomial Filter Finset Topology
open scoped NumberField nonZeroDivisors
namespace Erdos975SourceAudit

set_option maxHeartbeats 800000 in
/-- Prime-power tail summability implies global summability for a
nonnegative multiplicative arithmetic function. -/
theorem summable_multiplicative_of_prime_power_tails
    (F : ArithmeticFunction ℝ) (hm : F.IsMultiplicative) (hF : ∀ n, 0 ≤ F n)
    (hpair : Summable (fun pk : Nat.Primes × ℕ ↦ F ((pk.1 : ℕ) ^ (pk.2 + 1)))) :
    Summable (fun n ↦ F n) := by
  classical
  let tail : ℕ → ℝ := fun p ↦ ∑' k : ℕ, F (p ^ (k + 1))
  have hparts := (summable_prod_of_nonneg (fun _ ↦ hF _)).mp hpair
  have htails : Summable (fun p : Nat.Primes ↦ tail p) := hparts.2
  have htailnonneg (p : ℕ) : 0 ≤ tail p := tsum_nonneg (fun k ↦ hF _)
  have hfull (p : ℕ) (hp : p.Prime) : Summable (fun k : ℕ ↦ ‖F (p ^ k)‖) := by
    have ht : Summable (fun k : ℕ ↦ F (p ^ (k+1))) := hparts.1 ⟨p,hp⟩
    have ha : Summable (fun k : ℕ ↦ F (p ^ k)) :=
      (summable_nat_add_iff (f := fun k : ℕ ↦ F (p ^ k)) 1).mp ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hF _)] using ha
  have hfac (p : ℕ) (hp : p.Prime) : (∑' k : ℕ, F (p ^ k)) = 1 + tail p := by
    have hsum : Summable (fun k : ℕ ↦ F (p ^ k)) := (hfull p hp).of_norm
    rw [hsum.tsum_eq_zero_add]
    simp [tail, hm.map_one]
  have hprime_sum (N : ℕ) : (∑ p ∈ N.primesBelow, tail p) ≤ ∑' p : Nat.Primes, tail p := by
    rw [← Finset.sum_subtype_of_mem tail (fun p hp ↦ (Nat.mem_primesBelow.mp hp).2)]
    apply htails.sum_le_tsum
    intro p hp
    exact htailnonneg p
  have hprod (N : ℕ) : (∏ p ∈ N.primesBelow, ∑' k : ℕ, F (p ^ k)) ≤
      Real.exp (∑' p : Nat.Primes, tail p) := by
    calc
      (∏ p ∈ N.primesBelow, ∑' k : ℕ, F (p ^ k)) =
          ∏ p ∈ N.primesBelow, (1 + tail p) := by
        apply Finset.prod_congr rfl
        intro p hp
        exact hfac p (Nat.mem_primesBelow.mp hp).2
      _ ≤ ∏ p ∈ N.primesBelow, Real.exp (tail p) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact add_nonneg (by norm_num) (htailnonneg p)
        · intro p hp
          simpa [add_comm] using Real.add_one_le_exp (tail p)
      _ = Real.exp (∑ p ∈ N.primesBelow, tail p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' p : Nat.Primes, tail p) := Real.exp_le_exp.mpr (hprime_sum N)
  apply summable_of_sum_range_le hF
  intro N
  let s : Finset ℕ := (Finset.range N).erase 0
  have hsm (x : ℕ) (hx : x ∈ s) : x ∈ N.smoothNumbers := by
    have hmem : x < N ∧ x ≠ 0 := by simpa [s, and_comm] using hx
    apply Nat.mem_smoothNumbers.mpr
    exact ⟨hmem.2, fun p hp ↦ lt_of_le_of_lt (Nat.le_of_mem_primeFactorsList hp) hmem.1⟩
  have hnum : (∑ x ∈ Finset.range N, F x) = ∑ x ∈ s, F x := by
    exact (Finset.sum_erase (s := Finset.range N) (f := F) F.map_zero).symm
  rw [hnum, ← Finset.sum_subtype_of_mem (F : ℕ → ℝ) hsm]
  have hsmooth := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hm.map_one (fun {m n} h ↦ hm.map_mul_of_coprime h) (fun {p} hp ↦ hfull p hp) N
  have hsmoothF : Summable (fun x : N.smoothNumbers ↦ F x) := hsmooth.1.of_norm
  calc
    (∑ x ∈ s.subtype (· ∈ N.smoothNumbers), F x) ≤ ∑' x : N.smoothNumbers, F x :=
      hsmoothF.sum_le_tsum _ (fun x _ ↦ hF _)
    _ = ∏ p ∈ N.primesBelow, ∑' k : ℕ, F (p ^ k) := hsmooth.2.tsum_eq
    _ ≤ Real.exp (∑' p : Nat.Primes, tail p) := hprod N


/-- Take norms coefficientwise. -/
noncomputable def absoluteCoeffs (F : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ‖F n‖, by simp⟩

theorem absoluteCoeffs_apply (F : ArithmeticFunction ℝ) (n : ℕ) :
    absoluteCoeffs F n = ‖F n‖ := rfl

theorem absoluteCoeffs_multiplicative (F : ArithmeticFunction ℝ) (hm : F.IsMultiplicative) :
    (absoluteCoeffs F).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [absoluteCoeffs, hm.map_one]
  · intro m n h
    simp [absoluteCoeffs, hm.map_mul_of_coprime h]

/-- Exact local-to-global criterion for absolute summability. -/
theorem absolute_summable_iff_prime_power_tails (F : ArithmeticFunction ℝ)
    (hm : F.IsMultiplicative) :
    Summable (fun n ↦ ‖F n‖) ↔
      Summable (fun pk : Nat.Primes × ℕ ↦ ‖F ((pk.1 : ℕ) ^ (pk.2 + 1))‖) := by
  constructor
  · intro habs
    apply habs.comp_injective
    intro ⟨p, k⟩ ⟨q, l⟩ hpq
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj p.property q.property hpq
    have h1' : p = q := Subtype.ext h1
    subst q
    change k = l at h2
    subst l
    rfl
  · intro hpair
    exact summable_multiplicative_of_prime_power_tails (absoluteCoeffs F)
      (absoluteCoeffs_multiplicative F hm) (fun n ↦ by change 0 ≤ ‖F n‖; exact norm_nonneg _) hpair

/-- In the root-mean reduction, global absolute convergence can be checked
purely on prime powers. -/
theorem positive_root_mean_of_prime_power_corrections
    (K : Type*) [Field K] [NumberField K] (f : ℤ[X])
    (hpair : Summable (fun pk : Nat.Primes × ℕ ↦
      ‖idealCorrection K (polynomialRootCoeff f) ((pk.1 : ℕ) ^ (pk.2 + 1)) /
        (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℝ)‖))
    (hlocal : ∀ p : Nat.Primes, 0 < ∑' k : ℕ,
      idealCorrection K (polynomialRootCoeff f) ((p : ℕ) ^ k) / (((p : ℕ) ^ k : ℕ) : ℝ)) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Ioc 0 N, polynomialRootCoeff f n) / (N : ℝ)) atTop (𝓝 c) := by
  apply positive_root_mean_of_local_corrections K f _ hlocal
  have hs := (absolute_summable_iff_prime_power_tails
    (divideByIndex (idealCorrection K (polynomialRootCoeff f)))
    (divideByIndex_multiplicative _ (polynomialRootCorrection_multiplicative K f))).mpr
      (by simpa only [divideByIndex_apply] using hpair)
  simpa only [divideByIndex_apply] using hs

/-- The local criterion is inhabited for the test polynomial `X`. -/
theorem root_X_mean_positive_prime_power :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Ioc 0 N, polynomialRootCoeff (X : ℤ[X]) n) / (N : ℝ))
      atTop (𝓝 c) := by
  apply positive_root_mean_of_prime_power_corrections ℚ _ _ root_X_positive_local
  apply summable_of_ne_finset_zero (s := ∅)
  intro pk _
  have hne : (pk.1 : ℕ) ^ (pk.2 + 1) ≠ 1 :=
    (Nat.one_lt_pow (by omega : pk.2 + 1 ≠ 0) pk.1.property.one_lt).ne'
  simp [rootCorrection_X_eq_one, ArithmeticFunction.one_apply_ne hne]

#print axioms root_X_mean_positive_prime_power
#print axioms positive_root_mean_of_prime_power_corrections
#print axioms summable_multiplicative_of_prime_power_tails
end Erdos975SourceAudit
