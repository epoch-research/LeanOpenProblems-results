import Submission.MertensVonMangoldt
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Mertens' first theorem over primes

Separate the prime terms from the von Mangoldt estimate. Mathlib proves that
higher prime powers contribute a convergent sum; specialising its residue-class
lemma to the unique class modulo 1 gives a bounded difference. Consequently
`primeLogSum n = log n + O(1)` and `primeLogSumReal x ~ log x`.
-/

open scoped ArithmeticFunction BigOperators Topology
open Filter Asymptotics

noncomputable section
namespace Erdos972.PrimeEstimates

/-- The logarithmically weighted sum over primes up to a natural cutoff. -/
def primeLogSum (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ)

/-- The terms of the Mangoldt sum that do not come from primes. -/
def nonprimeMangoldtWeight (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n

lemma nonprimeMangoldtWeight_nonneg (n : ℕ) : 0 ≤ nonprimeMangoldtWeight n := by
  unfold nonprimeMangoldtWeight
  positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]

/-- Contributions of higher prime powers form a convergent series. -/
theorem summable_nonprimeMangoldtWeight : Summable nonprimeMangoldtWeight := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  have hres (n : ℕ) : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n = Λ n := by
    unfold ArithmeticFunction.vonMangoldt.residueClass
    exact Set.indicator_of_mem (by exact Subsingleton.elim _ _ : n ∈ {n : ℕ | (n : ZMod 1) = 0}) _
  change Summable (fun n : ℕ => (if n.Prime then 0 else Λ n) / n)
  simpa only [hres] using h

/-- Split the von Mangoldt sum into its prime and higher prime-power contributions. -/
theorem mertensPartialSum_eq_primeLogSum_add (n : ℕ) :
    mertensPartialSum n = primeLogSum n + ∑ m ∈ Finset.Icc 1 n, nonprimeMangoldtWeight m := by
  unfold mertensPartialSum primeLogSum
  rw [Nat.primesLE_eq_filter_Icc_one, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hp : m.Prime
  · simp [hp, nonprimeMangoldtWeight, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [hp, nonprimeMangoldtWeight]

/-- Mertens' first theorem with a bounded error, using a natural cutoff. -/
theorem primeMertensEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃n : ℕ⦄, 2 ≤ n →
      |primeLogSum n - Real.log (n : ℝ)| ≤ C := by
  obtain ⟨C, hC, hM⟩ := mertensEstimate
  let T : ℝ := ∑' n, nonprimeMangoldtWeight n
  have hT : 0 ≤ T := tsum_nonneg nonprimeMangoldtWeight_nonneg
  refine ⟨C + T + 1, by linarith, ?_⟩
  intro n hn
  have hrem0 : 0 ≤ ∑ m ∈ Finset.Icc 1 n, nonprimeMangoldtWeight m :=
    Finset.sum_nonneg (fun m _ => nonprimeMangoldtWeight_nonneg m)
  have hremT : (∑ m ∈ Finset.Icc 1 n, nonprimeMangoldtWeight m) ≤ T :=
    summable_nonprimeMangoldtWeight.sum_le_tsum _ (fun m _ => nonprimeMangoldtWeight_nonneg m)
  have hbound := abs_le.mp (hM hn)
  rw [mertensPartialSum_eq_primeLogSum_add] at hbound
  rw [abs_le]
  constructor <;> linarith [hbound.1, hbound.2]

/-- `∑_{p≤n} log(p)/p` is asymptotic to `log n`. -/
theorem primeLogSum_isEquivalent : primeLogSum ~[atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
  obtain ⟨C, hC, hM⟩ := primeMertensEstimate
  have hbig : (primeLogSum - (fun n : ℕ => Real.log (n : ℝ))) =O[atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simpa only [Pi.sub_apply, Real.norm_eq_abs, norm_one, mul_one] using hM hn
  have hsmall : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
    exact (Real.isLittleO_const_log_atTop (c := (1 : ℝ))).comp_tendsto
      tendsto_natCast_atTop_atTop
  exact hbig.trans_isLittleO hsmall

/-- Quotient version of the prime Mertens asymptotic. -/
theorem primeLogSum_div_log_tendsto_one :
    Tendsto (fun n : ℕ => primeLogSum n / Real.log (n : ℝ)) atTop (𝓝 1) := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp primeLogSum_isEquivalent
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact (Real.log_pos (by exact_mod_cast hn)).ne'

/-- Sum over the primes `p ≤ x`, with a real cutoff. -/
def primeLogSumReal (x : ℝ) : ℝ := primeLogSum ⌊x⌋₊

/-- For `x ≥ 2`, passing from `x` to its floor changes the logarithm by at most `log 2`.
Adapted from `LeanPool/Erdos1196/Preliminaries.lean` (Math Inc., Apache 2.0). -/
private lemma abs_log_floor_sub_log_le_log_two {x : ℝ} (hx : 2 ≤ x) :
    |Real.log ((⌊x⌋₊ : ℕ) : ℝ) - Real.log x| ≤ Real.log 2 := by
  have hflo : (1 : ℝ) < ((⌊x⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_lt_two (Nat.le_floor hx)
  have hfpos : 0 < ((⌊x⌋₊ : ℕ) : ℝ) := by linarith
  have hxpos : 0 < x := by linarith
  have hfle : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hxpos.le
  have htwo : x ≤ ((⌊x⌋₊ : ℕ) : ℝ) * 2 := by
    have hlt : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have habs : Real.log ((⌊x⌋₊ : ℕ) : ℝ) - Real.log x ≤ 0 := by
    linarith [Real.log_le_log hfpos hfle]
  rw [abs_of_nonpos habs, neg_sub, ← Real.log_div hxpos.ne' hfpos.ne']
  exact Real.log_le_log (by positivity) ((div_le_iff₀' hfpos).mpr htwo)

/-- Mertens' first theorem with a bounded error for every real cutoff `x ≥ 2`. -/
theorem primeMertensEstimate_real :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃x : ℝ⦄, 2 ≤ x →
      |primeLogSumReal x - Real.log x| ≤ C := by
  obtain ⟨C, hC, hM⟩ := primeMertensEstimate
  refine ⟨C + Real.log 2, by positivity, ?_⟩
  intro x hx
  have hfloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  calc
    |primeLogSumReal x - Real.log x| ≤
        |primeLogSum ⌊x⌋₊ - Real.log ((⌊x⌋₊ : ℕ) : ℝ)| +
          |Real.log ((⌊x⌋₊ : ℕ) : ℝ) - Real.log x| := by
      simpa [primeLogSumReal] using abs_sub_le (primeLogSum ⌊x⌋₊)
        (Real.log ((⌊x⌋₊ : ℕ) : ℝ)) (Real.log x)
    _ ≤ C + Real.log 2 := add_le_add (hM hfloor) (abs_log_floor_sub_log_le_log_two hx)

/-- Real-cutoff version of `∑_{p≤x} log(p)/p ∼ log x`. -/
theorem primeLogSumReal_isEquivalent : primeLogSumReal ~[atTop] Real.log := by
  obtain ⟨C, hC, hM⟩ := primeMertensEstimate_real
  have hbig : (primeLogSumReal - Real.log) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    simpa only [Pi.sub_apply, Real.norm_eq_abs, norm_one, mul_one] using hM hx
  exact hbig.trans_isLittleO (Real.isLittleO_const_log_atTop (c := (1 : ℝ)))

/-- Quotient form of the real-cutoff prime Mertens asymptotic. -/
theorem primeLogSumReal_div_log_tendsto_one :
    Tendsto (fun x : ℝ => primeLogSumReal x / Real.log x) atTop (𝓝 1) := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp primeLogSumReal_isEquivalent
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (Real.log_pos hx).ne'

end Erdos972.PrimeEstimates

#print axioms Erdos972.PrimeEstimates.summable_nonprimeMangoldtWeight
#print axioms Erdos972.PrimeEstimates.primeMertensEstimate
#print axioms Erdos972.PrimeEstimates.primeLogSum_isEquivalent
#print axioms Erdos972.PrimeEstimates.primeLogSum_div_log_tendsto_one

#print axioms Erdos972.PrimeEstimates.primeMertensEstimate_real
#print axioms Erdos972.PrimeEstimates.primeLogSumReal_isEquivalent
#print axioms Erdos972.PrimeEstimates.primeLogSumReal_div_log_tendsto_one
