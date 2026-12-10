import Submission.Erdos975Upper
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# The full known upper bound for polynomial divisor sums

This module completes the good/small-prime split in `Erdos975Upper`.
It concerns the known upper bound, not the conjectural convergence in degree
at least three. No source conjecture is imported.

Main APIs:
* `exists_divisorSum_upper`: the full absolute-value sum is `O_f(N log N)`.
* `divisorSum_isBigO`: the same result in asymptotic notation.
* `exists_sourceSum_upper`: the exact original, truncated, real-cutoff sum
  also satisfies an eventual `K x log x` upper bound.

For every natural outer cutoff we use the *real* lower threshold `X^(1/4)`.
The good bands are `Nat.nthRoot r X` with `r ≥ 3`; the single remaining low
band is absorbed by the short divisors. Bad witnesses have `p < r`, hence
`p ≤ Nat.log 2 X`. Their smooth-divisor set is nonempty unless the polynomial
value is zero, and their weight is bounded independently by `C X^(1/32)`.
The relative Rankin bound at `s = 1/2` saves `X^(-1/16)` in this range.
Thus no exponential loss is charged to the bad witnesses.
-/

set_option autoImplicit false

noncomputable section
open Finset Polynomial Filter
open scoped Topology

namespace Erdos975UpperComplete
open Erdos975Upper

/-- A uniform local bound for the elementary small-power divisor estimate. -/
theorem exists_local_divisor_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p k : ℕ, 2 ≤ p →
      (k : ℝ) + 1 ≤ B * ((p : ℝ) ^ k) ^ ε := by
  let q : ℝ := (2 : ℝ) ^ ε
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hε
  let B : ℝ := 1 + (q - 1)⁻¹
  have hB : 1 ≤ B := by
    have : 0 ≤ (q - 1)⁻¹ := inv_nonneg.mpr (by linarith)
    dsimp [B]
    linarith
  have hBq : B * (q - 1) = q := by
    dsimp [B]
    rw [add_mul, one_mul, inv_mul_cancel₀ (by linarith : q - 1 ≠ 0)]
    ring
  refine ⟨B, hB, fun p k hp => ?_⟩
  have hpow : 1 + (k : ℝ) * (q - 1) ≤ q ^ k :=
    one_add_mul_sub_le_pow (by linarith) k
  have hpq : q ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  calc
    (k : ℝ) + 1 ≤ B * (1 + (k : ℝ) * (q - 1)) := by
      have : 0 ≤ (k : ℝ) * (q - 1) := by positivity
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hq.le)]
    _ ≤ B * q ^ k := mul_le_mul_of_nonneg_left hpow (by linarith)
    _ ≤ B * ((p : ℝ) ^ ε) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpq k) (by linarith)
    _ = _ := by rw [nat_pow_rpow (Nat.cast_nonneg p)]

/-- The elementary divisor bound `τ(m) ≪ε m^ε`, including `m = 0`.
Only finitely many small primes need a local constant. -/
theorem exists_divisor_count_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  obtain ⟨B, hB, hlocal⟩ := exists_local_divisor_bound hε
  have hlarge : ∀ᶠ p : ℕ in atTop, (2 : ℝ) ≤ (p : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  obtain ⟨T, hT⟩ := eventually_atTop.mp hlarge
  refine ⟨B ^ T, by positivity, fun m => ?_⟩
  by_cases hm : m = 0
  · simp [hm, Real.zero_rpow hε.ne']
  have hpoint (p : ℕ) (hp : p ∈ m.primeFactors) :
      (m.factorization p : ℝ) + 1 ≤
        (if p < T then B else 1) * ((p : ℝ) ^ m.factorization p) ^ ε := by
    split_ifs with hpT
    · exact hlocal p _ (Nat.prime_of_mem_primeFactors hp).two_le
    · rw [one_mul, nat_pow_rpow (Nat.cast_nonneg p)]
      calc
        _ ≤ (2 : ℝ) ^ m.factorization p := by
          have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (m.factorization p)
          simpa only [mul_one, add_comm, one_add_one_eq_two] using this
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (hT p (by omega)) _
  have hconst : (∏ p ∈ m.primeFactors, if p < T then B else 1) ≤ B ^ T := by
    rw [← prod_filter]
    have hc : (m.primeFactors.filter (· < T)).card ≤ T := by
      calc
        _ ≤ (range T).card := card_le_card (by intro p hp; exact mem_range.mpr (mem_filter.mp hp).2)
        _ = T := card_range T
    simpa only [prod_const] using pow_le_pow_right₀ hB hc
  have hprod : (∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p) ^ ε) = (m : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    exact_mod_cast Nat.prod_factorization_pow_eq_self hm
  rw [Nat.card_divisors hm, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ m.primeFactors,
        (if p < T then B else 1) * ((p : ℝ) ^ m.factorization p) ^ ε := by
      apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      intro p hp
      simpa only [Nat.cast_add, Nat.cast_one] using hpoint p hp
    _ = (∏ p ∈ m.primeFactors, if p < T then B else 1) * (m : ℝ) ^ ε := by
      rw [prod_mul_distrib, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (Nat.cast_nonneg m) _)

/-- A polynomial size bound uniform over *all* indices `n ≤ X`.
The coefficients are absorbed into one extra power of the outer cutoff,
so the finite initial segment is included as well. -/
theorem eventually_eval_natAbs_le_pow (f : ℤ[X]) :
    ∀ᶠ X : ℕ in atTop, ∀ n ≤ X, (f.eval (n : ℤ)).natAbs ≤ X ^ (f.natDegree + 1) := by
  let C : ℕ := ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1] with X hC hX
  intro n hn
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ range (f.natDegree + 1), (f.coeff i * (n : ℤ) ^ i).natAbs :=
      Int.natAbs_sum_le _ _
    _ = ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs * n ^ i := by
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    _ ≤ ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs * X ^ f.natDegree := by
      apply sum_le_sum
      intro i hi
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hn i).trans
        (Nat.pow_le_pow_right hX (by have := mem_range.mp hi; omega)))
    _ = C * X ^ f.natDegree := by rw [sum_mul]
    _ ≤ X * X ^ f.natDegree := Nat.mul_le_mul_right _ hC
    _ = _ := (pow_succ' X f.natDegree).symm

/-- Common good bands. The upper bound on `r` is deliberately coarse. -/
def goodBands (X : ℕ) : Finset ℕ :=
  (range (X + 1)).filter (fun r => 3 ≤ r ∧ r ≤ Nat.nthRoot r X)

/-- Exact real fourth roots avoid any floor loss at the lower divisor cutoff. -/
theorem fourthRoot_pow (X : ℕ) : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = X := by
  simpa using Real.rpow_inv_natCast_pow (n := 4) (Nat.cast_nonneg X) (by norm_num)

theorem goodBands_admissible {X : ℕ} (hX : 1 ≤ X) :
    ∀ r ∈ goodBands X, r ≤ Nat.nthRoot r X ∧
      1 ≤ Real.log (Nat.nthRoot r X : ℝ) ∧ 0 < (X : ℝ) ^ (1 / 4 : ℝ) ∧
      ((r : ℝ) / 4) * Real.log (Nat.nthRoot r X : ℝ) ≤
        Real.log ((X : ℝ) ^ (1 / 4 : ℝ)) := by
  intro r hr
  obtain ⟨_, hr3, hrY⟩ := mem_filter.mp hr
  have hY3 : (3 : ℝ) ≤ Nat.nthRoot r X := by exact_mod_cast (le_trans hr3 hrY)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hY0 : (0 : ℝ) < Nat.nthRoot r X := by linarith
  have hlog : 1 ≤ Real.log (Nat.nthRoot r X : ℝ) :=
    (Real.le_log_iff_exp_le hY0).mpr (Real.exp_one_lt_three.le.trans hY3)
  refine ⟨hrY, hlog, Real.rpow_pos_of_pos hX0 _, ?_⟩
  have hp : (Nat.nthRoot r X : ℝ) ^ r ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_nthRoot_le (a := X) (Or.inl (by omega : r ≠ 0))
  have hl := Real.log_le_log (pow_pos hY0 r) hp
  rw [Real.log_pow] at hl
  rw [Real.log_rpow hX0]
  linarith

/-- Smooth divisor sets are monotone in the smoothness bound. -/
theorem smoothLargeDivisors_mono {m X Y Y' : ℕ} {Z : ℝ} (hY : Y ≤ Y') :
    smoothLargeDivisors m X Y Z ⊆ smoothLargeDivisors m X Y' Z := by
  intro d hd
  obtain ⟨hd, hdX, hsm, hZd⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd, hdX,
    Nat.factoredNumbers_mono (Nat.primesLE_mono hY) hsm, hZd⟩

theorem smoothLargeDivisors_subset_short (m X Y : ℕ) (Z : ℝ) :
    smoothLargeDivisors m X Y Z ⊆ shortDivisors m X := by
  intro d hd
  exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩

/-- The integer logarithm is an adequate common threshold for every bad witness. -/
theorem bad_prime_le_log {p r X : ℕ} (hp : p.Prime) (hpow : p ^ r ≤ X)
    (hbad : p < r) : p ≤ Nat.log 2 X := by
  have h2 : 2 ^ r ≤ X := (Nat.pow_le_pow_left hp.two_le r).trans hpow
  exact hbad.le.trans (Nat.le_log_of_pow_le (by norm_num) h2)

theorem natLog_two_tendsto : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  exact ⟨2 ^ b, fun a ha => Nat.le_log_of_pow_le (by norm_num) ha⟩

theorem natLog_two_mul_log_le {X : ℕ} (hX : X ≠ 0) :
    (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
  have hp : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hX
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hp

/-- The positive Rankin term for logarithmically smooth numbers is negligible.
This statement is independent of polynomials. -/
theorem eventually_rankin_error_le (C : ℝ) :
    ∀ᶠ Y : ℕ in atTop,
      8 * C * (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) *
        (Real.log 4 * (2 + Real.log (Y : ℝ))) ≤
        (Real.log 2 / 16) * Y := by
  have hinv : Tendsto (fun Y : ℕ => ((Y : ℝ) ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have hlog : Tendsto (fun Y : ℕ => Real.log (Y : ℝ) / (Y : ℝ) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun Y : ℕ => 4 * C * Real.log 4 *
      ((2 + Real.log (Y : ℝ)) / (Y : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have := (hinv.const_mul 2).add hlog
    convert this.const_mul (4 * C * Real.log 4) using 1
    · ext Y
      ring
    · simp
  have hevent := hlim.eventually (Iio_mem_nhds
    (by positivity : (0 : ℝ) < Real.log 2 / 16))
  filter_upwards [hevent, eventually_ge_atTop 1] with Y hY hY1
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hs : (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) = Y := by
    rw [← Real.rpow_add hY0]
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hY.le (Nat.cast_nonneg Y)
  have heq : 4 * C * Real.log 4 * ((2 + Real.log (Y : ℝ)) /
      (Y : ℝ) ^ (1 / 2 : ℝ)) * Y =
      8 * C * (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) *
        (Real.log 4 * (2 + Real.log (Y : ℝ))) := by
    calc
      _ = 4 * C * Real.log 4 * ((2 + Real.log (Y : ℝ)) /
          (Y : ℝ) ^ (1 / 2 : ℝ)) *
          ((Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ)) := by rw [hs]
      _ = _ := by
        field_simp
        ring
  rwa [heq] at hmul

/-- Bad witnesses have a power-saving harmonic mass, without the exponential
loss from the pointwise prefix decomposition. -/
theorem eventually_bad_friableRootSum_le (f : ℤ[X]) (hf : Irreducible f)
    (hd : 1 ≤ f.natDegree) :
    ∀ᶠ X : ℕ in atTop,
      friableRootSum f X (Nat.log 2 X) ((X : ℝ) ^ (1 / 4 : ℝ)) ≤
        Root975Transfer.rootHarmonic f X * (X : ℝ) ^ (-1 / 16 : ℝ) := by
  obtain ⟨C, _, hC⟩ := exists_friableRootSum_bound f hf hd
  filter_upwards [natLog_two_tendsto.eventually (eventually_rankin_error_le C),
    eventually_ge_atTop 1] with X herr hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hmain := hC X (Nat.log 2 X) (1 / 2) ((X : ℝ) ^ (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (Real.rpow_pos_of_pos hX0 _)
  have hlog := natLog_two_mul_log_le (by omega : X ≠ 0)
  rw [Real.log_rpow hX0] at hmain
  calc
    _ ≤ Root975Transfer.rootHarmonic f X *
        Real.exp (8 * C * (1 / 2) * (Nat.log 2 X : ℝ) ^ (1 / 2 : ℝ) *
          (Real.log 4 * (2 + Real.log (Nat.log 2 X : ℝ))) -
          (1 / 2) * ((1 / 4) * Real.log (X : ℝ))) := hmain
    _ ≤ Root975Transfer.rootHarmonic f X * Real.exp (Real.log (X : ℝ) * (-1 / 16)) := by
      apply mul_le_mul_of_nonneg_left _ (Root975Transfer.rootHarmonic_nonneg f X)
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by rw [Real.rpow_def_of_pos hX0]

/-- The divisor bound at a polynomially bounded outer scale. -/
theorem exists_divisor_count_le_outer_pow (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ m X : ℕ, m ≤ X ^ D →
      (m.divisors.card : ℝ) ≤ C * (X : ℝ) ^ (1 / 32 : ℝ) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hε : (0 : ℝ) < 1 / (32 * (D : ℝ)) := by positivity
  obtain ⟨C, hC, hbound⟩ := exists_divisor_count_le_rpow hε
  refine ⟨C, hC, fun m X hm => ?_⟩
  calc
    _ ≤ C * (m : ℝ) ^ (1 / (32 * (D : ℝ))) := hbound m
    _ ≤ C * ((X : ℝ) ^ D) ^ (1 / (32 * (D : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm) hε.le
    _ = _ := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg X)]
      congr 2
      field_simp

/-- A positive divisor count forces an actual witness in a smooth-divisor
majorant; in particular an empty right-hand side is never used. -/
theorem smoothLargeDivisors_nonempty_of_bound {m X Y K : ℕ} {Z : ℝ}
    (hm : m ≠ 0) (h : m.divisors.card ≤ K * (smoothLargeDivisors m X Y Z).card) :
    (smoothLargeDivisors m X Y Z).Nonempty := by
  have hmpos : 0 < m.divisors.card := card_pos.mpr (Nat.nonempty_divisors.mpr hm)
  apply card_pos.mp
  by_contra hn
  have hz : (smoothLargeDivisors m X Y Z).card = 0 := by omega
  rw [hz, mul_zero] at h
  omega

/-- The unconditional bridge from the prefix alternative to common good
bands and *one* logarithmically smooth bad-divisor count. The coefficient
`T` is an independent pointwise bound, not the bad witness's exponential loss. -/
theorem divisor_count_le_common_majorant {m X D : ℕ} {T : ℝ}
    (hX : 1 ≤ X) (hsize : m ≤ X ^ D) (hT : 0 ≤ T)
    (htau : (m.divisors.card : ℝ) ≤ T) :
    (m.divisors.card : ℝ) ≤
      (2 : ℝ) ^ (3 * D + 1) *
        (((shortDivisors m X).card : ℝ) +
          ∑ r ∈ goodBands X, ((2 : ℝ) ^ D) ^ r *
            ((smoothLargeDivisors m X (Nat.nthRoot r X)
              ((X : ℝ) ^ (1 / 4 : ℝ))).card : ℝ)) +
      T * ((smoothLargeDivisors m X (Nat.log 2 X)
        ((X : ℝ) ^ (1 / 4 : ℝ))).card : ℝ) := by
  let Z : ℝ := (X : ℝ) ^ (1 / 4 : ℝ)
  let A : ℝ := (2 : ℝ) ^ D
  let B : ℝ := (2 : ℝ) ^ (3 * D + 1)
  let S : ℝ := ∑ r ∈ goodBands X, A ^ r *
    ((smoothLargeDivisors m X (Nat.nthRoot r X) Z).card : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hshort : 0 ≤ ((shortDivisors m X).card : ℝ) := Nat.cast_nonneg _
  have hS : 0 ≤ S := sum_nonneg (fun r _ => by dsimp [A]; positivity)
  have hbad : 0 ≤ T * ((smoothLargeDivisors m X (Nat.log 2 X) Z).card : ℝ) :=
    mul_nonneg hT (Nat.cast_nonneg _)
  change (m.divisors.card : ℝ) ≤ B * (((shortDivisors m X).card : ℝ) + S) +
    T * ((smoothLargeDivisors m X (Nat.log 2 X) Z).card : ℝ)
  have hshort_finish (h : (m.divisors.card : ℝ) ≤ B * ((shortDivisors m X).card : ℝ)) :
      (m.divisors.card : ℝ) ≤ B * (((shortDivisors m X).card : ℝ) + S) +
        T * ((smoothLargeDivisors m X (Nat.log 2 X) Z).card : ℝ) := by
    nlinarith [mul_nonneg hB hS]
  rcases divisor_count_short_or_smooth hX hsize (fourthRoot_pow X).le with hs |
    ⟨p, r, hp, hr2, hpow, _, hcount⟩
  · apply hshort_finish
    have hs' : (m.divisors.card : ℝ) ≤ (2 : ℝ) ^ (2 * D) *
        ((shortDivisors m X).card : ℝ) := by exact_mod_cast hs
    exact hs'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega : 2 * D ≤ 3 * D + 1)) hshort)
  have hcount' : (m.divisors.card : ℝ) ≤ (2 : ℝ) ^ ((r + 1) * D + 1) *
      ((smoothLargeDivisors m X p Z).card : ℝ) := by exact_mod_cast hcount
  by_cases hgood : r ≤ p
  · by_cases hsmall : r < 3
    · have hr : r = 2 := by omega
      subst r
      apply hshort_finish
      have hsub : ((smoothLargeDivisors m X p Z).card : ℝ) ≤ (shortDivisors m X).card :=
        Nat.cast_le.mpr (card_le_card (smoothLargeDivisors_subset_short m X p Z))
      exact hcount'.trans (mul_le_mul_of_nonneg_left hsub hB)
    · have hpY : p ≤ Nat.nthRoot r X := (Nat.le_nthRoot_iff (by omega)).mpr hpow
      have hrX : r ≤ X := hgood.trans ((Nat.le_self_pow (by omega) p).trans hpow)
      have hrI : r ∈ goodBands X := mem_filter.mpr
        ⟨mem_range.mpr (by omega), by omega, hgood.trans hpY⟩
      have hsub : ((smoothLargeDivisors m X p Z).card : ℝ) ≤
          (smoothLargeDivisors m X (Nat.nthRoot r X) Z).card :=
        Nat.cast_le.mpr (card_le_card (smoothLargeDivisors_mono hpY))
      have hfactor : (2 : ℝ) ^ ((r + 1) * D + 1) ≤ B * A ^ r := by
        dsimp [A, B]
        rw [← pow_mul, ← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith
      have hterm : A ^ r * ((smoothLargeDivisors m X (Nat.nthRoot r X) Z).card : ℝ) ≤ S := by
        dsimp only [S]
        apply single_le_sum _ hrI
        intro j _
        dsimp [A]
        positivity
      calc
        _ ≤ (2 : ℝ) ^ ((r + 1) * D + 1) * ((smoothLargeDivisors m X p Z).card : ℝ) := hcount'
        _ ≤ (B * A ^ r) * ((smoothLargeDivisors m X (Nat.nthRoot r X) Z).card : ℝ) :=
          mul_le_mul hfactor hsub (Nat.cast_nonneg _) (by dsimp [A, B]; positivity)
        _ = B * (A ^ r * ((smoothLargeDivisors m X (Nat.nthRoot r X) Z).card : ℝ)) := by ring
        _ ≤ B * S := mul_le_mul_of_nonneg_left hterm hB
        _ ≤ _ := by nlinarith [mul_nonneg hB hshort]
  · by_cases hm : m = 0
    · have hz : (m.divisors.card : ℝ) = 0 := by simp [hm]
      rw [hz]
      exact add_nonneg (mul_nonneg hB (add_nonneg hshort hS)) hbad
    · have hpbad := bad_prime_le_log hp hpow (by omega : p < r)
      have hnonempty := smoothLargeDivisors_nonempty_of_bound hm hcount
      have hone : 1 ≤ (smoothLargeDivisors m X (Nat.log 2 X) Z).card :=
        (card_pos.mpr hnonempty).trans_le
          (card_le_card (smoothLargeDivisors_mono hpbad))
      calc
        (m.divisors.card : ℝ) ≤ T := htau
        _ ≤ T * ((smoothLargeDivisors m X (Nat.log 2 X) Z).card : ℝ) :=
          le_mul_of_one_le_right hT (by exact_mod_cast hone)
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hB (add_nonneg hshort hS))

/-- Finite summation of the common-band pointwise bridge. -/
theorem divisorSum_le_common_majorant (f : ℤ[X]) {X D : ℕ} {T : ℝ}
    (hX : 1 ≤ X) (hsize : ∀ n ≤ X, (f.eval (n : ℤ)).natAbs ≤ X ^ D)
    (hT : 0 ≤ T) (htau : ∀ n ≤ X, ((f.eval (n : ℤ)).natAbs.divisors.card : ℝ) ≤ T) :
    Balanced975Reduction.divisorSum f X ≤
      (2 : ℝ) ^ (3 * D + 1) * shortSmoothMajorant f ((2 : ℝ) ^ D) X
        (goodBands X) (fun r => Nat.nthRoot r X) (fun _ => (X : ℝ) ^ (1 / 4 : ℝ)) +
      T * smoothDivisorSum f X X (Nat.log 2 X) ((X : ℝ) ^ (1 / 4 : ℝ)) := by
  unfold Balanced975Reduction.divisorSum
  calc
    _ ≤ ∑ n ∈ range (X + 1),
        ((2 : ℝ) ^ (3 * D + 1) *
          (((shortDivisors (f.eval (n : ℤ)).natAbs X).card : ℝ) +
            ∑ r ∈ goodBands X, ((2 : ℝ) ^ D) ^ r *
              ((smoothLargeDivisors (f.eval (n : ℤ)).natAbs X (Nat.nthRoot r X)
                ((X : ℝ) ^ (1 / 4 : ℝ))).card : ℝ)) +
        T * ((smoothLargeDivisors (f.eval (n : ℤ)).natAbs X (Nat.log 2 X)
          ((X : ℝ) ^ (1 / 4 : ℝ))).card : ℝ)) := by
      apply sum_le_sum
      intro n hn
      have hnX : n ≤ X := by have := mem_range.mp hn; omega
      exact divisor_count_le_common_majorant hX (hsize n hnX) hT (htau n hnX)
    _ = _ := by
      unfold shortSmoothMajorant shortDivisorSum smoothDivisorSum
      simp only [sum_add_distrib, ← mul_sum]
      congr 2
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro r _
      rw [mul_sum]

/-- **The full unconditional root-harmonic upper bound.** All polynomial
values, including zero, negative values, and the finite initial segment, are
included. No admissibility or decomposition hypothesis remains. -/
theorem exists_divisorSum_le_rootHarmonic (f : ℤ[X]) (hf : Irreducible f)
    (hd : 1 ≤ f.natDegree) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      Balanced975Reduction.divisorSum f X ≤
        K * ((X : ℝ) + 1) * Root975Transfer.rootHarmonic f X := by
  let D : ℕ := f.natDegree + 1
  let B : ℝ := (2 : ℝ) ^ (3 * D + 1)
  obtain ⟨C, hC, htau⟩ := exists_divisor_count_le_outer_pow D (by dsimp [D]; omega)
  obtain ⟨K, hK, hgood⟩ := exists_shortSmoothMajorant_le_rootHarmonic f hf hd
    ((2 : ℝ) ^ D) (by positivity)
  refine ⟨B * K + 2 * C, by dsimp [B]; positivity, ?_⟩
  filter_upwards [eventually_eval_natAbs_le_pow f,
    eventually_bad_friableRootSum_le f hf hd, eventually_ge_atTop 1] with X hsize hbad hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hH : 0 ≤ Root975Transfer.rootHarmonic f X := Root975Transfer.rootHarmonic_nonneg f X
  have hT : 0 ≤ C * (X : ℝ) ^ (1 / 32 : ℝ) := by positivity
  have hmain := divisorSum_le_common_majorant f hX hsize hT
    (fun n hn => htau _ X (hsize n hn))
  have hgood' := hgood X (goodBands X) (fun r => Nat.nthRoot r X)
    (fun _ => (X : ℝ) ^ (1 / 4 : ℝ)) (goodBands_admissible hX)
  have hbad' : smoothDivisorSum f X X (Nat.log 2 X) ((X : ℝ) ^ (1 / 4 : ℝ)) ≤
      2 * ((X : ℝ) + 1) *
        (Root975Transfer.rootHarmonic f X * (X : ℝ) ^ (-1 / 16 : ℝ)) :=
    (smoothDivisorSum_le f X X _ _ (by omega)).trans
      (mul_le_mul_of_nonneg_left hbad (by positivity))
  have hp : (X : ℝ) ^ (1 / 32 : ℝ) * (X : ℝ) ^ (-1 / 16 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hX0]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hX) (by norm_num)
  have hbadtotal : (C * (X : ℝ) ^ (1 / 32 : ℝ)) *
      smoothDivisorSum f X X (Nat.log 2 X) ((X : ℝ) ^ (1 / 4 : ℝ)) ≤
      2 * C * ((X : ℝ) + 1) * Root975Transfer.rootHarmonic f X := by
    calc
      _ ≤ (C * (X : ℝ) ^ (1 / 32 : ℝ)) *
          (2 * ((X : ℝ) + 1) *
            (Root975Transfer.rootHarmonic f X * (X : ℝ) ^ (-1 / 16 : ℝ))) :=
        mul_le_mul_of_nonneg_left hbad' hT
      _ = (2 * C * ((X : ℝ) + 1) * Root975Transfer.rootHarmonic f X) *
          ((X : ℝ) ^ (1 / 32 : ℝ) * (X : ℝ) ^ (-1 / 16 : ℝ)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hp
  calc
    _ ≤ B * shortSmoothMajorant f ((2 : ℝ) ^ D) X
        (goodBands X) (fun r => Nat.nthRoot r X) (fun _ => (X : ℝ) ^ (1 / 4 : ℝ)) +
        (C * (X : ℝ) ^ (1 / 32 : ℝ)) *
          smoothDivisorSum f X X (Nat.log 2 X) ((X : ℝ) ^ (1 / 4 : ℝ)) := hmain
    _ ≤ B * (K * ((X : ℝ) + 1) * Root975Transfer.rootHarmonic f X) +
        2 * C * ((X : ℝ) + 1) * Root975Transfer.rootHarmonic f X :=
      add_le_add (mul_le_mul_of_nonneg_left hgood' (by dsimp [B]; positivity)) hbadtotal
    _ = _ := by ring

/-- **The full known Erdős 975 upper bound:** for every nonconstant
irreducible integer polynomial, the literal absolute-value divisor sum is
`O_f(N log N)`. This is an upper bound, not a convergence assertion. -/
theorem exists_divisorSum_upper (f : ℤ[X]) (hf : Irreducible f)
    (hd : 1 ≤ f.natDegree) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      Balanced975Reduction.divisorSum f N ≤ K * (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := exists_divisorSum_le_rootHarmonic f hf hd
  obtain ⟨L, hL, hmean⟩ := Root975Complete.exists_positive_meanRootCount f hf hd
  have hlim := Root975Transfer.rootHarmonicAsymptotic_of_meanRootCount f L hmean
  have hlarge : ∀ᶠ N : ℕ in atTop,
      Root975Transfer.rootHarmonic f N / Real.log (N : ℝ) < L + 1 :=
    hlim.eventually (Iio_mem_nhds (by linarith : L < L + 1))
  refine ⟨2 * K * (L + 1), by positivity, ?_⟩
  filter_upwards [hbound, hlarge, eventually_ge_atTop 2] with N hb hN hN2
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hH : Root975Transfer.rootHarmonic f N ≤ (L + 1) * Real.log (N : ℝ) :=
    ((div_lt_iff₀ hlog).mp hN).le
  calc
    _ ≤ K * ((N : ℝ) + 1) * Root975Transfer.rootHarmonic f N := hb
    _ ≤ K * ((N : ℝ) + 1) * ((L + 1) * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ ≤ K * (2 * (N : ℝ)) * ((L + 1) * Real.log (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hK.le
    _ = _ := by ring

theorem divisorSum_nonneg (f : ℤ[X]) (N : ℕ) :
    0 ≤ Balanced975Reduction.divisorSum f N :=
  sum_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- The full known upper bound in standard asymptotic notation. -/
theorem divisorSum_isBigO (f : ℤ[X]) (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    (fun N : ℕ => Balanced975Reduction.divisorSum f N) =O[atTop]
      (fun N : ℕ => (N : ℝ) * Real.log (N : ℝ)) := by
  obtain ⟨K, _, hK⟩ := exists_divisorSum_upper f hf hd
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [hK] with N hN
  rw [Real.norm_of_nonneg (divisorSum_nonneg f N),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (Real.log_natCast_nonneg N))]
  simpa only [mul_assoc] using hN

/-- Truncating negative polynomial values, as in the original source, can
only remove terms from the absolute-value divisor sum. -/
theorem truncatedSum_le_divisorSum (f : ℤ[X]) (N : ℕ) :
    Balanced975Reduction.truncatedSum f N ≤ Balanced975Reduction.divisorSum f N := by
  apply sum_le_sum
  intro n _
  by_cases hn : 0 ≤ f.eval (n : ℤ)
  · have heq : (f.eval (n : ℤ)).toNat = (f.eval (n : ℤ)).natAbs := by
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg hn, Int.natAbs_of_nonneg hn]
    rw [heq]
  · rw [Int.toNat_of_nonpos (by omega : f.eval (n : ℤ) ≤ 0)]
    simp only [Nat.divisors_zero, card_empty, Nat.cast_zero]
    positivity

/-- The exact source sum at real cutoffs satisfies the same known upper
bound. Eventual positivity is not needed for this upper-bound assertion. -/
theorem exists_sourceSum_upper (f : ℤ[X]) (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      Balanced975Reduction.Erdos975Sum f x ≤ K * x * Real.log x := by
  obtain ⟨K, hK, hbound⟩ := exists_divisorSum_upper f hf hd
  refine ⟨K, hK, ?_⟩
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually hbound,
    (tendsto_nat_floor_atTop (α := ℝ)).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (2 : ℝ)] with x hb hf2 hx
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfloor0 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  rw [Balanced975Reduction.source_sum_exact]
  calc
    _ ≤ Balanced975Reduction.divisorSum f ⌊x⌋₊ := truncatedSum_le_divisorSum f _
    _ ≤ K * (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) := hb
    _ ≤ K * x * Real.log x := by
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact mul_le_mul hfloor (Real.log_le_log hfloor0 hfloor)
        (Real.log_natCast_nonneg _) (by linarith)

end Erdos975UpperComplete
