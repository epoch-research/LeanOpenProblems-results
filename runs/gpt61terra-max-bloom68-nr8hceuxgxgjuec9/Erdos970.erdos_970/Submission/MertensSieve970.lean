import Submission.MertensPrime970
import Submission.PrimeCore970

/-!
# Mertens-refined subexponential Jacobsthal bounds

The uniform `O(1/log a)` interval estimate for reciprocal primes replaces the
Chebyshev constant `log 4` by the sharp coefficient `1`.  In the existing
partial sieve, this lowers the admissible fixed exponent from `exp(-1/log 4)`
to `1/e`.  These results are independent of the target conjecture.
-/

open Finset Filter
open scoped BigOperators
open Erdos970 Erdos970Audit Erdos970Kanold Erdos970Subexp Erdos970GeneralSieve
  Erdos970ChebyshevSieve Erdos970PrimeCore Erdos970Mertens

namespace Erdos970MertensSieve

/-- A finite set of at most `k` primes above `a`: use the uniform Mertens
interval estimate up to `b` and the cardinality bound above `b`. -/
theorem arbitrary_tail_mertens (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (k a b : ℕ)
    (hcard : R.card ≤ k) (ha : 2 ≤ a) (hab : a ≤ b)
    (hlarge : ∀ p ∈ R, a < p) (D : ℝ)
    (hD : |(∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)))| ≤
      D / Real.log (a : ℝ)) :
    (∑ p ∈ R, (p : ℝ)⁻¹) ≤
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) +
        D / Real.log (a : ℝ) + (k : ℝ) / b := by
  classical
  let S := R.filter (fun p ↦ p ≤ b)
  let T := R.filter (fun p ↦ ¬ p ≤ b)
  have hsub : S ⊆ (Ioc a b).filter Nat.Prime := by
    intro p hp
    have hpR := (Finset.mem_filter.mp hp).1
    have hpb := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlarge p hpR, hpb⟩, hR p hpR⟩
  have hS : (∑ p ∈ S, (p : ℝ)⁻¹) ≤
      ∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro p hp hnot; positivity)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hpoint (p : ℕ) (hp : p ∈ T) : (p : ℝ)⁻¹ ≤ (b : ℝ)⁻¹ := by
    have hpR : p ∈ R := (Finset.mem_filter.mp hp).1
    have hpb := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hR p hpR).pos
    have hpge : (b : ℝ) ≤ p := by exact_mod_cast (show b ≤ p by omega)
    exact (inv_le_inv₀ hp0 hbpos).mpr hpge
  have hTsum := Finset.sum_le_card_nsmul T (fun p : ℕ ↦ (p : ℝ)⁻¹) (b : ℝ)⁻¹ hpoint
  simp only [nsmul_eq_mul] at hTsum
  have hTcard : (T.card : ℝ) ≤ k := by
    exact_mod_cast ((Finset.card_filter_le R _).trans hcard)
  have hT : (∑ p ∈ T, (p : ℝ)⁻¹) ≤ (k : ℝ) / b := by
    calc
      _ ≤ (T.card : ℝ) * (b : ℝ)⁻¹ := hTsum
      _ ≤ (k : ℝ) * (b : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hTcard (by positivity)
      _ = _ := (div_eq_mul_inv _ _).symm
  have hdecomp := Finset.sum_filter_add_sum_filter_not R (fun p ↦ p ≤ b)
    (fun p : ℕ ↦ (p : ℝ)⁻¹)
  change (∑ p ∈ S, (p : ℝ)⁻¹) + (∑ p ∈ T, (p : ℝ)⁻¹) = _ at hdecomp
  have hD' := (abs_le.mp hD).2
  linarith

set_option maxHeartbeats 2000000 in
/-- Every set of at most `k` primes above the dyadic power cutoff has a fixed
reciprocal-mass gap for large `k`, whenever `log(1/α) < 1`. -/
theorem mertens_eventual_gap (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : Real.log (1 / α) < 1) :
    ∃ B M : ℕ, 0 < B ∧ 2 ≤ M ∧ ∀ k : ℕ, M ≤ Nat.log 2 k →
      ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → R.card ≤ k →
        (∀ p ∈ R, cutoffReal α k < p) →
          (1 : ℚ) ≤ (B : ℚ) * (1 - ∑ p ∈ R, (p : ℚ)⁻¹) := by
  obtain ⟨D, hDpos, hD⟩ := prime_reciprocal_mertens
  have hinvpos : (0 : ℝ) < 1 / α := one_div_pos.mpr hα
  have hinvexp : 1 / α < Real.exp 1 :=
    (Real.log_lt_iff_lt_exp hinvpos).mp hcrit
  let r : ℝ := (1 / α + Real.exp 1) / 2
  have hrlo : 1 / α < r := by dsimp [r]; linarith
  have hrhi : r < Real.exp 1 := by dsimp [r]; linarith
  have hrpos : 0 < r := lt_trans hinvpos hrlo
  have hlogr : Real.log r < 1 := (Real.log_lt_iff_lt_exp hrpos).mpr hrhi
  let η : ℝ := 1 - Real.log r
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨B, hB⟩ := exists_nat_gt (3 / η)
  have hBposR : (0 : ℝ) < B := lt_trans (div_pos (by norm_num) hη) hB
  have hBpos : 0 < B := by exact_mod_cast hBposR
  have hgap : (3 : ℝ) / B < η := by
    have hB' : (3 : ℝ) < B * η := (div_lt_iff₀ hη).mp hB
    exact (div_lt_iff₀ hBposR).mpr (by nlinarith)
  let z : ℝ := r * α - 1
  have hz : 0 < z := by
    have h := (div_lt_iff₀ hα).mp hrlo
    dsimp [z]
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M1, hM1⟩ := exists_nat_gt (((B : ℝ) + 1 + r) / z)
  obtain ⟨M2, hM2⟩ := exists_nat_gt (2 / α)
  obtain ⟨M3, hM3⟩ := exists_nat_gt (((B : ℝ) * D + Real.log 2) / (α * Real.log 2))
  let M := max 2 (max M1 (max M2 M3))
  have hM : 2 ≤ M := le_max_left _ _
  refine ⟨B, M, hBpos, hM, ?_⟩
  intro k hk R hR hcard hlo
  let n := Nat.log 2 k
  let m := ⌊α * (n : ℝ)⌋₊
  let N := n + B + 1
  let a : ℕ := 2 ^ m
  let b : ℕ := 2 ^ N
  have hM1n : M1 ≤ n := by dsimp [M, n] at *; omega
  have hM2n : M2 ≤ n := by dsimp [M, n] at *; omega
  have hM3n : M3 ≤ n := by dsimp [M, n] at *; omega
  have hn1 : (M1 : ℝ) ≤ n := by exact_mod_cast hM1n
  have hn2 : (M2 : ℝ) ≤ n := by exact_mod_cast hM2n
  have hn3 : (M3 : ℝ) ≤ n := by exact_mod_cast hM3n
  have hlarge : (B : ℝ) + 1 + r < z * n := by
    have h := (div_lt_iff₀ hz).mp hM1
    have hh := mul_le_mul_of_nonneg_left hn1 (le_of_lt hz)
    linarith
  have hfloorlarge : (2 : ℝ) < α * n := by
    have h := (div_lt_iff₀ hα).mp hM2
    have hh := mul_le_mul_of_nonneg_left hn2 (le_of_lt hα)
    linarith
  have hendpoint : (B : ℝ) * D + Real.log 2 < α * n * Real.log 2 := by
    have h := (div_lt_iff₀ (mul_pos hα hlog2)).mp hM3
    have hh := mul_le_mul_of_nonneg_left hn3 (mul_nonneg hα.le hlog2.le)
    nlinarith
  have hm : 2 ≤ m := by
    apply (Nat.le_floor_iff (show 0 ≤ α * (n : ℝ) by positivity)).mpr
    norm_num
    linarith
  have hmpos : 0 < m := by omega
  have hmle : m ≤ n := by
    have hfloor : (m : ℝ) ≤ α * n := Nat.floor_le (by positivity)
    have hh := mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hmR : (m : ℝ) ≤ n := by nlinarith
    exact_mod_cast hmR
  have hmN : m ≤ N := by dsimp [N]; omega
  have ha : 2 ≤ a := by
    dsimp [a]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m by omega)
    simpa using this
  have hab : a ≤ b := by exact Nat.pow_le_pow_right (by decide) hmN
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hNR : (0 : ℝ) < N := by
    have : 0 < N := by dsimp [N]; omega
    exact_mod_cast this
  have hfloor : α * n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hscaled := mul_le_mul_of_nonneg_left hfloor.le hrpos.le
  have hNle : (N : ℝ) ≤ r * m := by
    have hNCast : (N : ℝ) = (n : ℝ) + B + 1 := by simp [N]
    rw [hNCast]
    dsimp [z] at hlarge
    nlinarith
  have hratio : (N : ℝ) / m ≤ r := (div_le_iff₀ hmR).mpr hNle
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hlogA : Real.log (a : ℝ) = (m : ℝ) * Real.log 2 := by
    dsimp [a]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogB : Real.log (b : ℝ) = (N : ℝ) * Real.log 2 := by
    dsimp [b]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogratio : Real.log (Real.log b) - Real.log (Real.log a) ≤ Real.log r := by
    rw [← Real.log_div (ne_of_gt (Real.log_pos hbR)) (ne_of_gt (Real.log_pos haR))]
    have hEq : Real.log (b : ℝ) / Real.log a = (N : ℝ) / m := by
      rw [hlogA, hlogB]
      field_simp
    rw [hEq]
    exact Real.log_le_log (div_pos hNR hmR) hratio
  have hBDloga : (B : ℝ) * D ≤ Real.log a := by
    rw [hlogA]
    have hscale := mul_le_mul_of_nonneg_right hfloor.le hlog2.le
    nlinarith
  have hDdiv : D / Real.log a ≤ 1 / (B : ℝ) := by
    apply (div_le_div_iff₀ (Real.log_pos haR) hBposR).mpr
    simpa only [one_mul, mul_comm] using hBDloga
  have hkpow : k ≤ 2 ^ (n + 1) := by
    simpa [n] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hpowEq : b = 2 ^ B * 2 ^ (n + 1) := by
    dsimp [b, N]
    rw [show n + B + 1 = (n + 1) + B by omega, pow_add]
    ring
  have hlargeNat : B * k ≤ b := by
    calc
      B * k ≤ 2 ^ B * k := Nat.mul_le_mul_right k Nat.lt_two_pow_self.le
      _ ≤ 2 ^ B * 2 ^ (n + 1) := Nat.mul_le_mul_left _ hkpow
      _ = b := hpowEq.symm
  have hlargeR : (B : ℝ) * k ≤ b := by exact_mod_cast hlargeNat
  have hbpos : (0 : ℝ) < b := by linarith
  have hbig : (k : ℝ) / b ≤ 1 / (B : ℝ) := by
    apply (div_le_div_iff₀ hbpos hBposR).mpr
    nlinarith
  have htail := arbitrary_tail_mertens R hR k a b hcard ha hab
    (by simpa [a, m, n, cutoffReal] using hlo) D (hD a b ha hab)
  have hq : ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ) = ∑ p ∈ R, (p : ℝ)⁻¹ := by
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hrec : (1 : ℝ) / B ≤ 1 - ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ) := by
    rw [hq]
    dsimp [η] at hgap
    have hgap' : (1 : ℝ) / B + 1 / B + 1 / B < 1 - Real.log r := by
      convert hgap using 1; ring
    linarith
  have hreal : (1 : ℝ) ≤ (B : ℝ) *
      (1 - ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ)) := by
    have h := (div_le_iff₀ hBposR).mp hrec
    nlinarith
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_one, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast] using hreal

/-- Prime-counting core bound from the Mertens reciprocal gap. -/
theorem uniform_prime_core (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : Real.log (1 / α) < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤
        C * (k + 1) * (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ + 1) *
          2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by
  obtain ⟨B, M, hBpos, hM, htail⟩ := mertens_eventual_gap α hα hα1 hcrit
  apply uniformize_prime_sieve_bound B (2 ^ M) (fun k ↦ ⌈(k : ℝ) ^ α⌉₊)
  intro k hk
  have hklog : M ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  have hkpos : 0 < k := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hk
  have hsieve := isBound_of_tail_prime B k (cutoffReal α k) (htail k hklog)
  have hfun : jacobsthalFunction k ≤ primeSieveLength B k (cutoffReal α k) :=
    Nat.sInf_le hsieve
  have ht : cutoffReal α k ≤ ⌈(k : ℝ) ^ α⌉₊ :=
    Nat.cast_le.mp ((cutoffReal_le_rpow α hα.le k hkpos).trans (Nat.le_ceil _))
  have hpi : Nat.primeCounting (cutoffReal α k) ≤
      Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ := Nat.monotone_primeCounting ht
  calc
    jacobsthalFunction k ≤ primeSieveLength B k (cutoffReal α k) := hfun
    _ ≤ B * (k + 1) * (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by
      unfold primeSieveLength
      gcongr
      norm_num

/-- The core bound with its polynomial factor simplified. -/
theorem uniform_prime_bound (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : Real.log (1 / α) < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) ^ 2 *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by
  obtain ⟨C, hC, hbound⟩ := uniform_prime_core α hα hα1 hcrit
  refine ⟨C, hC, ?_⟩
  intro k
  calc
    jacobsthalFunction k ≤ C * (k + 1) * (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := hbound k
    _ ≤ C * (k + 1) * (k + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by
      gcongr
      exact (primeCounting_le_self _).trans (ceil_rpow_le_self α hα hα1 k)
    _ = C * (k + 1) ^ 2 * 2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by ring

/-- The real exponential bound with logarithmic saving, for the Mertens
logarithmic criterion. -/
theorem uniform_exp_log_bound (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : Real.log (1 / α) < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * ((k : ℝ) ^ α / Real.log ((k : ℝ) + 1))) :=
  exp_log_of_uniform_prime α hα hα1 (uniform_prime_bound α hα hα1 hcrit)

/-- `log(1/α) < 1` follows from `α > exp(-1) = 1/e`. -/
lemma log_condition_of_exp_neg_one_lt (α : ℝ) (h : Real.exp (-1 : ℝ) < α) :
    0 < α ∧ Real.log (1 / α) < 1 := by
  have hα : 0 < α := lt_trans (Real.exp_pos _) h
  have hinv : 1 / α < Real.exp 1 := by
    have hh := one_div_lt_one_div_of_lt (Real.exp_pos (-1 : ℝ)) h
    simpa only [one_div, Real.exp_neg, inv_inv] using hh
  exact ⟨hα, (Real.log_lt_iff_lt_exp (one_div_pos.mpr hα)).mpr hinv⟩

/-- Prime-counting core bound for every `1/e < α ≤ 1`, valid for all `k`. -/
theorem uniform_prime_core_above_one_div_e (α : ℝ)
    (hα : Real.exp (-1 : ℝ) < α) (hα1 : α ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) * (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by
  have hc := log_condition_of_exp_neg_one_lt α hα
  exact uniform_prime_core α hc.1 hα1 hc.2

/-- The very same length actually works on every interval. -/
theorem uniform_prime_interval_above_one_div_e (α : ℝ)
    (hα : Real.exp (-1 : ℝ) < α) (hα1 : α ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      IsJacobsthalBound k (C * (k + 1) *
        (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊)) := by
  obtain ⟨C, hC, hbound⟩ := uniform_prime_core_above_one_div_e α hα hα1
  exact ⟨C, hC, fun k ↦ (bound_iff_function_le _ _).mpr (hbound k)⟩

/-- The logarithmically saved exponential bound for every `1/e < α ≤ 1`. -/
theorem uniform_exp_log_above_one_div_e_le_one (α : ℝ)
    (hα : Real.exp (-1 : ℝ) < α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * ((k : ℝ) ^ α / Real.log ((k : ℝ) + 1))) := by
  have hc := log_condition_of_exp_neg_one_lt α hα
  exact uniform_exp_log_bound α hc.1 hα1 hc.2

/-- Full exponent range: for every real `α > 1/e`, including `α > 1`,
`h(k) ≤ exp(A k^α/log(k+1))` for all positive natural `k`. -/
theorem uniform_exp_log_above_one_div_e (α : ℝ)
    (hα : 1 / Real.exp 1 < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * ((k : ℝ) ^ α / Real.log ((k : ℝ) + 1))) := by
  have hthr : Real.exp (-1 : ℝ) < α := by
    simpa only [Real.exp_neg, one_div] using hα
  by_cases hα1 : α ≤ 1
  · exact uniform_exp_log_above_one_div_e_le_one α hthr hα1
  · have hone : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    obtain ⟨A, hA, hbound⟩ := uniform_exp_log_above_one_div_e_le_one 1 hone le_rfl
    refine ⟨A, hA, ?_⟩
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hpow : (k : ℝ) ^ (1 : ℝ) ≤ (k : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hk1 (le_of_not_ge hα1)
    have hlog : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
    exact (hbound k hk).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hlog) hA.le))

/-- In particular, for every `ε > 0`, the uniform Jacobsthal function satisfies
`h(k) ≤ exp(O(k^(1/e+ε) / log(k+1)))`. -/
theorem exp_log_one_div_e_add_epsilon (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * ((k : ℝ) ^ (1 / Real.exp 1 + ε) / Real.log ((k : ℝ) + 1))) :=
  uniform_exp_log_above_one_div_e _ (by linarith)

/-- A concrete exponent within `4 × 10⁻¹¹` of `1/e` from above. -/
lemma threshold_lt_3678794412 :
    Real.exp (-1 : ℝ) < (3678794412 : ℝ) / 10000000000 := by
  convert Real.exp_neg_one_lt_d9 using 1; norm_num

/-- The stated quantitative closeness to the critical exponent is also checked. -/
lemma threshold_distance_lt_four_eleven :
    (3678794412 : ℝ) / 10000000000 - Real.exp (-1 : ℝ) < (4 : ℝ) / 100000000000 := by
  have h := Real.exp_neg_one_gt_d9
  norm_num at h ⊢
  linarith

/-- A concrete unconditional interval bound at exponent `0.3678794412`. -/
theorem uniform_prime_interval_3678794412 :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      IsJacobsthalBound k (C * (k + 1) *
        (Nat.primeCounting ⌈(k : ℝ) ^ ((3678794412 : ℝ) / 10000000000)⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ ((3678794412 : ℝ) / 10000000000)⌉₊)) :=
  uniform_prime_interval_above_one_div_e _ threshold_lt_3678794412 (by norm_num)

/-- The corresponding real-valued exponential bound. -/
theorem exp_log_3678794412 :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ Real.exp
        (A * ((k : ℝ) ^ ((3678794412 : ℝ) / 10000000000) / Real.log ((k : ℝ) + 1))) :=
  uniform_exp_log_above_one_div_e_le_one _ threshold_lt_3678794412 (by norm_num)

#print axioms arbitrary_tail_mertens
#print axioms mertens_eventual_gap
#print axioms uniform_prime_core_above_one_div_e
#print axioms uniform_prime_interval_above_one_div_e
#print axioms uniform_exp_log_above_one_div_e
#print axioms exp_log_one_div_e_add_epsilon
#print axioms uniform_prime_interval_3678794412
#print axioms exp_log_3678794412

end Erdos970MertensSieve
