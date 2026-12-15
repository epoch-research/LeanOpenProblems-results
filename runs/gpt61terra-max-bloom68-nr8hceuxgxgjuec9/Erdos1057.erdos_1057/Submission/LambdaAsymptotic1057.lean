import Submission.LambdaFiber1057
import Submission.SharperSubexp1057
import Submission.LambdaLarge1057
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform divisor-sum estimates for Carmichael counting

These unconditional estimates cover both unrestricted Carmichael-function
fibers and the squarefree fibers used in counting Carmichael numbers. They do
not use either admitted conjecture in `Spec`. The cutoff variable `T` below
corresponds to `log X`, not to `X`; the eventual thresholds are not computed.
-/

open Nat Real Filter Set Finset Asymptotics
open scoped Topology BigOperators Asymptotics

namespace Erdos1057LambdaAsymptotic

/-- The variable Rankin deficit, expressed in terms of `T = log X`. -/
noncomputable def deficit (T : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log (Real.log T) / Real.log T

/-- The explicit upper bound for the weighted prime-divisor sum. -/
noncomputable def primeEnvelope (T : ℝ) : ℝ :=
  T ^ deficit T * (18 + 6 * Real.log (Real.log T) + 1 / Real.log T)

/-- If a finite collection of prime factors exceeds `T`, its cardinality is at
most `log L / log T`. This includes the empty collection and `L = 1`. -/
theorem large_primeFactors_card_log (L : ℕ) (T : ℝ)
    (hL : 1 ≤ L) (hT : 1 < T) :
    (((L.primeFactors.filter fun q : ℕ ↦ T < (q : ℝ)).card : ℕ) : ℝ) * Real.log T ≤
      Real.log (L : ℝ) := by
  classical
  let S := L.primeFactors.filter fun q : ℕ ↦ T < (q : ℝ)
  have hS : S ⊆ L.primeFactors := Finset.filter_subset _ _
  have hprd : (∏ q ∈ S, q) ∣ L :=
    (Finset.prod_dvd_prod_of_subset S L.primeFactors id hS).trans
      (Nat.prod_primeFactors_dvd L)
  have hprd_le : (∏ q ∈ S, q) ≤ L := Nat.le_of_dvd (by omega) hprd
  have hqpos : ∀ q ∈ S, (0 : ℝ) < q := by
    intro q hq
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hS hq)).pos
  have hprodpos : 0 < ∏ q ∈ S, (q : ℝ) := Finset.prod_pos hqpos
  have hprodle : (∏ q ∈ S, (q : ℝ)) ≤ (L : ℝ) := by
    have hcast : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hprd_le
    simpa only [Nat.cast_prod] using hcast
  have hlogprod : (∑ q ∈ S, Real.log (q : ℝ)) ≤ Real.log (L : ℝ) := by
    rw [← Real.log_prod (fun q hq ↦ (hqpos q hq).ne')]
    exact Real.log_le_log hprodpos hprodle
  calc
    (((L.primeFactors.filter fun q : ℕ ↦ T < (q : ℝ)).card : ℕ) : ℝ) * Real.log T =
        ∑ _q ∈ S, Real.log T := by simp [S]
    _ ≤ ∑ q ∈ S, Real.log (q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hTq : T < (q : ℝ) := (Finset.mem_filter.mp hq).2
      exact Real.log_le_log (by linarith) hTq.le
    _ ≤ Real.log (L : ℝ) := hlogprod

/-- The contribution of prime factors strictly above a real cutoff. -/
theorem large_primeFactors_weight_le (L : ℕ) (T s : ℝ)
    (hL : 1 ≤ L) (hT : 1 < T) (hs : 0 ≤ s) :
    (∑ q ∈ L.primeFactors.filter (fun q : ℕ ↦ T < (q : ℝ)), (q : ℝ) ^ (-s)) ≤
      (Real.log (L : ℝ) / Real.log T) * T ^ (-s) := by
  classical
  let S := L.primeFactors.filter fun q : ℕ ↦ T < (q : ℝ)
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hcard := large_primeFactors_card_log L T hL hT
  have hcard' : (S.card : ℝ) ≤ Real.log (L : ℝ) / Real.log T := by
    apply (le_div_iff₀ hlogT).mpr
    simpa [S] using hcard
  calc
    (∑ q ∈ L.primeFactors.filter (fun q : ℕ ↦ T < (q : ℝ)), (q : ℝ) ^ (-s)) ≤
        ∑ _q ∈ S, T ^ (-s) := by
      apply Finset.sum_le_sum
      intro q hq
      have hTq : T < (q : ℝ) := (Finset.mem_filter.mp hq).2
      exact Real.rpow_le_rpow_of_nonpos hTpos hTq.le (by linarith)
    _ = (S.card : ℝ) * T ^ (-s) := by simp
    _ ≤ (Real.log (L : ℝ) / Real.log T) * T ^ (-s) :=
      mul_le_mul_of_nonneg_right hcard' (Real.rpow_nonneg hTpos.le _)

/-- The small-prime part uses the real cutoff and the inclusive prime sum up to
`floor T`; no prime at the endpoint is dropped. -/
theorem small_primeFactors_weight_le (L : ℕ) (T a : ℝ)
    (hT : 2 ≤ T) (ha : 0 ≤ a) :
    (∑ q ∈ L.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ T),
      (q : ℝ) ^ (-(1 - a))) ≤
      T ^ a * (18 + 6 * Real.log (Real.log T)) := by
  classical
  let S := L.primeFactors.filter fun q : ℕ ↦ (q : ℝ) ≤ T
  have hsub : S ⊆ Nat.primesLE ⌊T⌋₊ := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hq'.2, Nat.prime_of_mem_primeFactors hq'.1⟩
  have hTpos : 0 ≤ T := by linarith
  calc
    (∑ q ∈ L.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ T),
        (q : ℝ) ^ (-(1 - a))) ≤
        ∑ q ∈ S, T ^ a * (q : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqpos : (0 : ℝ) < q := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq'.1).pos
      have hpow : (q : ℝ) ^ a ≤ T ^ a := Real.rpow_le_rpow hqpos.le hq'.2 ha
      calc
        (q : ℝ) ^ (-(1 - a)) = (q : ℝ) ^ a * (q : ℝ)⁻¹ := by
          rw [show -(1 - a) = a - 1 by ring, Real.rpow_sub hqpos,
            Real.rpow_one, div_eq_mul_inv]
        _ ≤ T ^ a * (q : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hqpos.le)
    _ = T ^ a * ∑ q ∈ S, (q : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ T ^ a * ∑ q ∈ Nat.primesLE ⌊T⌋₊, (q : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hTpos _)
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro q hq hnot
      positivity
    _ ≤ T ^ a * (18 + 6 * Real.log (Real.log T)) :=
      mul_le_mul_of_nonneg_left (Erdos1057SharperSubexp.reciprocal_primes_le T hT)
        (Real.rpow_nonneg hTpos _)

/-- Uniform weighted prime-factor bound for any `L` with `log L ≤ T`.
The tail does not assume that all prime factors of `L` are at most `T`. -/
theorem primeFactors_weight_le (L : ℕ) (T a : ℝ)
    (hL : 1 ≤ L) (hT : 2 ≤ T) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hlogL : Real.log (L : ℝ) ≤ T) :
    (∑ q ∈ L.primeFactors, (q : ℝ) ^ (-(1 - a))) ≤
      T ^ a * (18 + 6 * Real.log (Real.log T) + 1 / Real.log T) := by
  classical
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hsmall := small_primeFactors_weight_le L T a hT ha0
  have htail := large_primeFactors_weight_le L T (1 - a) hL (by linarith) (by linarith)
  have htail' :
      (∑ q ∈ L.primeFactors.filter (fun q : ℕ ↦ T < (q : ℝ)),
        (q : ℝ) ^ (-(1 - a))) ≤ T ^ a / Real.log T := by
    calc
      _ ≤ (Real.log (L : ℝ) / Real.log T) * T ^ (-(1 - a)) := htail
      _ ≤ (T / Real.log T) * T ^ (-(1 - a)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hTpos.le _)
        exact div_le_div_of_nonneg_right hlogL hlogT.le
      _ = T ^ a / Real.log T := by
        rw [show -(1 - a) = a - 1 by ring, Real.rpow_sub hTpos, Real.rpow_one]
        field_simp [ne_of_gt hTpos, ne_of_gt hlogT]
  have hsplit := Finset.sum_filter_add_sum_filter_not L.primeFactors
    (fun q : ℕ ↦ (q : ℝ) ≤ T) (fun q ↦ (q : ℝ) ^ (-(1 - a)))
  simp only [not_le] at hsplit
  rw [← hsplit]
  calc
    _ ≤ T ^ a * (18 + 6 * Real.log (Real.log T)) + T ^ a / Real.log T :=
      add_le_add hsmall htail'
    _ = T ^ a * (18 + 6 * Real.log (Real.log T) + 1 / Real.log T) := by ring

/-- The divisor sum is at least one for every positive integer `L`. -/
theorem one_le_divisor_sum (L : ℕ) (s : ℝ) (hL : 1 ≤ L) :
    1 ≤ ∑ d ∈ L.divisors, (d : ℝ) ^ (-s) := by
  have hone : 1 ∈ L.divisors := Nat.mem_divisors.mpr ⟨one_dvd L, by omega⟩
  have h := Finset.single_le_sum
    (s := L.divisors) (f := fun d : ℕ ↦ (d : ℝ) ^ (-s))
    (fun d hd ↦ Real.rpow_nonneg (Nat.cast_nonneg d) _) hone
  simpa using h

/-- The logarithm of the divisor Dirichlet polynomial is controlled by the
weighted sum over distinct prime divisors, with the explicit constant four. -/
theorem log_divisor_sum_le_four_primeFactors (L : ℕ) (s : ℝ)
    (hL : 1 ≤ L) (hs : (1 / 2 : ℝ) ≤ s) :
    Real.log (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) ≤
      4 * ∑ q ∈ L.primeFactors, (q : ℝ) ^ (-s) := by
  have hsumpos : 0 < ∑ d ∈ L.divisors, (d : ℝ) ^ (-s) :=
    lt_of_lt_of_le (by norm_num) (one_le_divisor_sum L s hL)
  have heuler := Erdos1057LambdaFiber.divisor_sum_le_exp_primeFactors L s hL hs
  have hlog := Real.log_le_log hsumpos heuler
  simpa only [Real.log_exp] using hlog

/-- Explicit logarithmic Euler estimate with no smoothness assumption on `L`. -/
theorem log_divisor_sum_le (L : ℕ) (T a : ℝ)
    (hL : 1 ≤ L) (hT : 2 ≤ T) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hlogL : Real.log (L : ℝ) ≤ T) :
    Real.log (∑ d ∈ L.divisors, (d : ℝ) ^ (-(1 - a))) ≤
      4 * (T ^ a * (18 + 6 * Real.log (Real.log T) + 1 / Real.log T)) := by
  have hsumpos : 0 < ∑ d ∈ L.divisors, (d : ℝ) ^ (-(1 - a)) :=
    lt_of_lt_of_le (by norm_num) (one_le_divisor_sum L (1 - a) hL)
  have heuler := Erdos1057LambdaFiber.divisor_sum_le_exp_primeFactors L (1 - a) hL
    (by linarith)
  have hlog := Real.log_le_log hsumpos heuler
  rw [Real.log_exp] at hlog
  exact hlog.trans (mul_le_mul_of_nonneg_left
    (primeFactors_weight_le L T a hL hT ha0 (by linarith) hlogL) (by norm_num))

/-- For `T ≥ e`, the deficit is between zero and one quarter. -/
theorem deficit_bounds (T : ℝ) (hT : Real.exp 1 ≤ T) :
    0 ≤ deficit T ∧ deficit T ≤ 1 / 4 := by
  have hlogT : 1 ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos 1) hT
    simpa only [Real.log_exp] using h
  have hloglog : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlogT
  have hloglog_le : Real.log (Real.log T) ≤ Real.log T := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log T)
    linarith
  unfold deficit
  constructor
  · positivity
  · apply (div_le_iff₀ (by linarith : 0 < Real.log T)).mpr
    nlinarith

/-- The choice of exponent turns `T^a` exactly into a quarter power of `log T`. -/
theorem rpow_deficit (T : ℝ) (hT : 1 < T) :
    T ^ deficit T = (Real.log T) ^ (1 / 4 : ℝ) := by
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT
  rw [Real.rpow_def_of_pos hTpos, Real.rpow_def_of_pos hlogT]
  congr 1
  unfold deficit
  field_simp [ne_of_gt hlogT]

/-- The prime-factor envelope is `o(log T)`. This is a genuine Mathlib
little-o statement, not merely a pointwise bound with an unspecified constant. -/
theorem primeEnvelope_isLittleO_log : primeEnvelope =o[atTop] Real.log := by
  have hconst (c : ℝ) : (fun _v : ℝ ↦ c) =o[atTop] (fun v : ℝ ↦ v ^ (3 / 4 : ℝ)) := by
    apply isLittleO_const_left.mpr
    right
    exact tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4))
  have hinv : (fun v : ℝ ↦ v⁻¹) =O[atTop] (fun _v : ℝ ↦ (1 : ℝ)) := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    have hvpos : 0 < v := by linarith
    have hi : v⁻¹ ≤ 1 := (inv_le_one₀ hvpos).mpr hv
    simpa [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvpos.le), abs_of_nonneg hvpos.le] using hi
  have hlog : Real.log =o[atTop] (fun v : ℝ ↦ v ^ (3 / 4 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hsum : (fun v : ℝ ↦ 18 + 6 * Real.log v + 1 / v) =o[atTop]
      (fun v : ℝ ↦ v ^ (3 / 4 : ℝ)) := by
    simpa only [one_div] using
      ((hconst 18).add (hlog.const_mul_left 6)).add (hinv.trans_isLittleO (hconst 1))
  have hv : (fun v : ℝ ↦ v ^ (1 / 4 : ℝ) * (18 + 6 * Real.log v + 1 / v)) =o[atTop]
      (fun v : ℝ ↦ v) := by
    have h := (isBigO_refl (fun v : ℝ ↦ v ^ (1 / 4 : ℝ)) atTop).mul_isLittleO hsum
    apply h.congr' (Filter.Eventually.of_forall fun v ↦ rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hvpos
    rw [← Real.rpow_add hvpos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num,
      Real.rpow_one]
  have ht := hv.comp_tendsto Real.tendsto_log_atTop
  apply ht.congr' _ (Filter.Eventually.of_forall fun T ↦ rfl)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  change (Real.log T) ^ (1 / 4 : ℝ) *
    (18 + 6 * Real.log (Real.log T) + 1 / Real.log T) = primeEnvelope T
  rw [primeEnvelope, rpow_deficit T hT]

/-- For any positive epsilon, the envelope is eventually at most
`epsilon * log T`. -/
theorem eventually_primeEnvelope_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, primeEnvelope T ≤ ε * Real.log T := by
  filter_upwards [primeEnvelope_isLittleO_log.def hε,
    Real.tendsto_log_atTop.eventually_ge_atTop 0] with T hT hlog
  have habs := (le_abs_self (primeEnvelope T)).trans hT
  simpa [Real.norm_eq_abs, abs_of_nonneg hlog] using habs

/-- Once `T` is large, the divisor sum is at most `sqrt T`, uniformly for
all positive `L ≤ exp T`. The threshold is independent of `L`. -/
theorem eventually_divisor_sum_le_sqrt :
    ∀ᶠ T : ℝ in atTop, ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ Real.exp T →
      (∑ d ∈ L.divisors, (d : ℝ) ^ (-(1 - deficit T))) ≤ Real.sqrt T := by
  filter_upwards [eventually_ge_atTop (max (2 : ℝ) (Real.exp 1)),
    eventually_primeEnvelope_le (1 / 8) (by norm_num)] with T hT henv
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTe : Real.exp 1 ≤ T := (le_max_right _ _).trans hT
  have hT1 : 1 < T := by linarith
  have hbounds := deficit_bounds T hTe
  intro L hL hLX
  have hlogL : Real.log (L : ℝ) ≤ T := by
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have h := Real.log_le_log hLpos hLX
    simpa only [Real.log_exp] using h
  have hlog := log_divisor_sum_le L T (deficit T) hL hT2 hbounds.1
    (by linarith [hbounds.2]) hlogL
  have hsumpos : 0 < ∑ d ∈ L.divisors, (d : ℝ) ^ (-(1 - deficit T)) :=
    lt_of_lt_of_le (by norm_num) (one_le_divisor_sum L (1 - deficit T) hL)
  have hlog' : Real.log (∑ d ∈ L.divisors, (d : ℝ) ^ (-(1 - deficit T))) ≤
      (1 / 2 : ℝ) * Real.log T := by
    dsimp [primeEnvelope] at henv
    linarith
  have hsqrt : Real.sqrt T = Real.exp ((1 / 2 : ℝ) * Real.log T) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < T)]
    congr 1
    ring
  rw [hsqrt]
  exact (Real.log_le_iff_le_exp hsumpos).mp hlog'

/-- The saving scale `T log(log T) / log T`, i.e.
`log X log₃ X / log₂ X` when `T = log X`. -/
noncomputable def savingScale (T : ℝ) : ℝ :=
  T * Real.log (Real.log T) / Real.log T

/-- Exact relation between the deficit and the saving scale. -/
theorem deficit_mul (T : ℝ) : deficit T * T = savingScale T / 4 := by
  unfold deficit savingScale
  ring

/-- The square-root error times `log T` is `o(T)`. -/
theorem sqrt_mul_log_isLittleO_id :
    (fun T : ℝ ↦ Real.sqrt T * Real.log T) =o[atTop] (fun T ↦ T) := by
  have hlog : Real.log =o[atTop] (fun T : ℝ ↦ T ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have h := (isBigO_refl (fun T : ℝ ↦ Real.sqrt T) atTop).mul_isLittleO hlog
  apply h.congr' (Filter.Eventually.of_forall fun T ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

/-- The square-root error is negligible relative to the claimed saving scale. -/
theorem eventually_sqrt_le_savingScale (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, Real.sqrt T ≤ ε * savingScale T := by
  filter_upwards [sqrt_mul_log_isLittleO_id.def hε,
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with
    T hlit hT hlogT hloglogT
  have hprod : Real.sqrt T * Real.log T ≤ ε * T := by
    have h := (le_abs_self (Real.sqrt T * Real.log T)).trans hlit
    simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ T)] using h
  have hmul : ε * T ≤ ε * T * Real.log (Real.log T) := by
    have h := mul_le_mul_of_nonneg_left hloglogT
      (mul_nonneg (le_of_lt hε) (by linarith : 0 ≤ T))
    simpa [Function.comp_apply] using h
  unfold savingScale
  have heq : ε * (T * Real.log (Real.log T) / Real.log T) =
      (ε * T * Real.log (Real.log T)) / Real.log T := by ring
  rw [heq]
  exact (le_div_iff₀ hlogT).mpr (hprod.trans hmul)

/-- A logarithm is negligible relative to the same saving scale; this absorbs
fixed polylogarithmic factors after exponentiation. -/
theorem eventually_log_le_savingScale (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, Real.log T ≤ ε * savingScale T := by
  have hlog2 : (fun T : ℝ ↦ Real.log T ^ 2) =o[atTop] (fun T ↦ T) :=
    Real.isLittleO_pow_log_id_atTop
  filter_upwards [hlog2.def hε, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with
    T hlit hT hlogT hloglogT
  have hsq : Real.log T * Real.log T ≤ ε * T := by
    have h := (le_abs_self (Real.log T ^ 2)).trans hlit
    simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ T), pow_two] using h
  have hmul : ε * T ≤ ε * T * Real.log (Real.log T) := by
    have h := mul_le_mul_of_nonneg_left hloglogT
      (mul_nonneg (le_of_lt hε) (by linarith : 0 ≤ T))
    simpa [Function.comp_apply] using h
  unfold savingScale
  have heq : ε * (T * Real.log (Real.log T) / Real.log T) =
      (ε * T * Real.log (Real.log T)) / Real.log T := by ring
  rw [heq]
  exact (le_div_iff₀ hlogT).mpr (hsq.trans hmul)

/-- The saving scale tends to infinity, so the cutoff and its square root do
likewise. -/
theorem savingScale_tendsto_atTop : Tendsto savingScale atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_log_le_savingScale 1 (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop b] with T hsmall hbig
  simpa using hbig.trans hsmall

/-- Pointwise numerical absorption in the low-λ estimate. -/
theorem low_power_absorption (X a : ℝ) (hX : 1 ≤ X)
    (herr : Real.sqrt (Real.log X) ≤ a * Real.log X / 4) :
    X ^ (a / 4) * (X ^ (1 - a) * Real.exp (Real.sqrt (Real.log X))) ≤
      X ^ (1 - a / 2) := by
  have hXpos : 0 < X := by linarith
  rw [Real.rpow_def_of_pos hXpos, Real.rpow_def_of_pos hXpos,
    Real.rpow_def_of_pos hXpos, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The preceding absorption hypothesis holds for the proposed variable
exponent, uniformly eventually in the real variable `X`. -/
theorem eventually_low_power_absorption :
    ∀ᶠ X : ℝ in atTop,
      X ^ (deficit (Real.log X) / 4) *
        (X ^ (1 - deficit (Real.log X)) * Real.exp (Real.sqrt (Real.log X))) ≤
      X ^ (1 - deficit (Real.log X) / 2) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually
      (eventually_sqrt_le_savingScale (1 / 16) (by norm_num))] with X hX herr
  apply low_power_absorption X (deficit (Real.log X)) hX
  rw [deficit_mul]
  linarith

/-- Carmichael numbers up to a real cutoff with small Carmichael exponent. -/
def lowLambdaSet (X Y : ℝ) : Set ℕ :=
  {n | IsCarmichael n ∧ (n : ℝ) ≤ X ∧ (ArithmeticFunction.carmichael n : ℝ) ≤ Y}

/-- Sum the squarefree λ-fibers over the *integer* range `1 ≤ L ≤ floor Y`.
The hypothesis is stated uniformly in that range, not pointwise in a fixed `L`. -/
theorem lowLambdaSet_ncard_le_of_divisor_bound (X Y a B : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : a ≤ 1)
    (hSigma : ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ Y →
      (∑ d ∈ L.divisors, (d : ℝ) ^ (-(1 - a))) ≤ B) :
    ((lowLambdaSet X Y).ncard : ℝ) ≤ Y * (X ^ (1 - a) * Real.exp B) := by
  classical
  let I : Finset ℕ := Finset.Icc 1 ⌊Y⌋₊
  let U : Finset ℕ := I.biUnion (fun L ↦ Erdos1057LambdaFiber.lambdaFiberFinset L X)
  have hsub : lowLambdaSet X Y ⊆ (U : Set ℕ) := by
    intro n hn
    rcases hn with ⟨hc, hnX, hnY⟩
    have hnlarge : 1 < n := (Erdos1057Audit.carmichael_composite hc).1
    have hdvd : ArithmeticFunction.carmichael n ∣ n - 1 :=
      (Erdos1057Audit.carmichael_iff_lambda n).mp hc |>.2.2
    have hlampos : 0 < ArithmeticFunction.carmichael n :=
      Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hL : ArithmeticFunction.carmichael n ∈ I := by
      change ArithmeticFunction.carmichael n ∈ Finset.Icc 1 ⌊Y⌋₊
      exact Finset.mem_Icc.mpr ⟨hlampos, Nat.le_floor hnY⟩
    have hSq : Squarefree n :=
      ((Erdos1057Audit.carmichael_iff_korselt n).mp hc).2.2.1
    have hfib : n ∈ Erdos1057LambdaFiber.lambdaFiberFinset
        (ArithmeticFunction.carmichael n) X := by
      apply Erdos1057LambdaFiber.mem_lambdaFiberFinset.mpr
      exact ⟨hSq, hnX, dvd_refl _⟩
    change n ∈ U
    exact Finset.mem_biUnion.mpr ⟨ArithmeticFunction.carmichael n, hL, hfib⟩
  have hcard : (lowLambdaSet X Y).ncard ≤
      ∑ L ∈ I, (Erdos1057LambdaFiber.lambdaFiberFinset L X).card := by
    calc
      _ ≤ (U : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet U)
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ ∑ L ∈ I, (Erdos1057LambdaFiber.lambdaFiberFinset L X).card :=
        Finset.card_biUnion_le
  have hcardR : ((lowLambdaSet X Y).ncard : ℝ) ≤
      ∑ L ∈ I, ((Erdos1057LambdaFiber.lambdaFiberFinset L X).card : ℝ) := by
    have h : ((lowLambdaSet X Y).ncard : ℝ) ≤
        ((∑ L ∈ I, (Erdos1057LambdaFiber.lambdaFiberFinset L X).card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    simpa only [Nat.cast_sum] using h
  have hpoint : ∀ L ∈ I,
      ((Erdos1057LambdaFiber.lambdaFiberFinset L X).card : ℝ) ≤
        X ^ (1 - a) * Real.exp B := by
    intro L hLI
    have hLI' : 1 ≤ L ∧ L ≤ ⌊Y⌋₊ := Finset.mem_Icc.mp hLI
    have hLY : (L : ℝ) ≤ Y :=
      (Nat.cast_le.mpr hLI'.2).trans (Nat.floor_le hY)
    calc
      _ ≤ X ^ (1 - a) * Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-(1 - a))) :=
        Erdos1057LambdaFiber.lambdaFiberFinset_rankin L X (1 - a) hLI'.1 hX (by linarith)
      _ ≤ X ^ (1 - a) * Real.exp B := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX _)
        exact Real.exp_le_exp.mpr (hSigma L hLI'.1 hLY)
  calc
    ((lowLambdaSet X Y).ncard : ℝ) ≤
        ∑ L ∈ I, ((Erdos1057LambdaFiber.lambdaFiberFinset L X).card : ℝ) := hcardR
    _ ≤ (I.card : ℝ) * (X ^ (1 - a) * Real.exp B) := by
      simpa using Finset.sum_le_card_nsmul I
        (fun L ↦ ((Erdos1057LambdaFiber.lambdaFiberFinset L X).card : ℝ))
        (X ^ (1 - a) * Real.exp B) hpoint
    _ = (⌊Y⌋₊ : ℝ) * (X ^ (1 - a) * Real.exp B) := by simp [I, Nat.card_Icc]
    _ ≤ Y * (X ^ (1 - a) * Real.exp B) := by
      apply mul_le_mul_of_nonneg_right (Nat.floor_le hY)
      positivity

/-- The proposed low-λ bound, for real `X` and the exact real cutoff
`Y = X^(a/4)`. The summation over integer λ-values is handled internally. -/
theorem eventually_lowLambdaSet_ncard_le :
    ∀ᶠ X : ℝ in atTop,
      ((lowLambdaSet X (X ^ (deficit (Real.log X) / 4))).ncard : ℝ) ≤
        X ^ (1 - deficit (Real.log X) / 2) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually eventually_divisor_sum_le_sqrt,
    eventually_low_power_absorption] with X hX hlogX hdiv habsorb
  have hXpos : 0 < X := by linarith
  have ha := deficit_bounds (Real.log X) hlogX
  have hY0 : 0 ≤ X ^ (deficit (Real.log X) / 4) :=
    Real.rpow_nonneg (by linarith) _
  have hYX : X ^ (deficit (Real.log X) / 4) ≤ X := by
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith [ha.2])
      _ = X := Real.rpow_one X
  have hSigma : ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ X ^ (deficit (Real.log X) / 4) →
      (∑ d ∈ L.divisors, (d : ℝ) ^ (-(1 - deficit (Real.log X)))) ≤
        Real.sqrt (Real.log X) := by
    intro L hL hLY
    apply hdiv L hL
    simpa [Real.exp_log hXpos] using hLY.trans hYX
  exact (lowLambdaSet_ncard_le_of_divisor_bound X _ _ _ (by linarith) hY0
    (by linarith [ha.2]) hSigma).trans habsorb

/-- Carmichael numbers up to `X` whose exponent is at least the real cutoff `Y`. -/
def highLambdaSet (X Y : ℝ) : Set ℕ :=
  {n | IsCarmichael n ∧ (n : ℝ) ≤ X ∧ Y ≤ (ArithmeticFunction.carmichael n : ℝ)}

/-- The existing integer CRT bound, transferred to arbitrary real `X` and `Y`.
The choice `m² ≤ Y` ensures the integer theorem covers the entire high set. -/
theorem highLambdaSet_ncard_le (X Y : ℝ) (k m : ℕ) (hX : 0 ≤ X)
    (hk : 2 ≤ k) (hm : 0 < m) (hXk : ⌊X⌋₊ ≤ k ^ 3)
    (hmY : (m : ℝ) ^ 2 ≤ Y) :
    ((highLambdaSet X Y).ncard : ℝ) ≤
      2 * (k : ℝ) ^ 2 + X / (m : ℝ) * (1 + Real.log ((k : ℝ) ^ 2)) := by
  classical
  let S : Set ℕ := {n | IsCarmichael n ∧ n ≤ ⌊X⌋₊ ∧
    m ^ 2 ≤ ArithmeticFunction.carmichael n}
  have hsub : highLambdaSet X Y ⊆ S := by
    intro n hn
    rcases hn with ⟨hc, hnX, hnY⟩
    refine ⟨hc, Nat.le_floor hnX, ?_⟩
    have hh : (m : ℝ) ^ 2 ≤ (ArithmeticFunction.carmichael n : ℝ) := hmY.trans hnY
    exact_mod_cast hh
  have hfin : S.Finite := by
    apply (Finset.finite_toSet (Finset.Icc 0 ⌊X⌋₊)).subset
    intro n hn
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le n, hn.2.1⟩)
  have hcard : ((highLambdaSet X Y).ncard : ℝ) ≤ (S.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hsub hfin)
  have hCRT := Erdos1057LambdaLarge.large_lambda_ncard_le ⌊X⌋₊ k m hk hm hXk
  change (S.ncard : ℝ) ≤ _ at hCRT
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 ≤ 1 + Real.log ((k : ℝ) ^ 2) := by
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hh := Real.log_nonneg hk2
    linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  calc
    ((highLambdaSet X Y).ncard : ℝ) ≤ (S.ncard : ℝ) := hcard
    _ ≤ 2 * (k : ℝ) ^ 2 + (⌊X⌋₊ : ℝ) / (m : ℝ) *
        (1 + Real.log ((k : ℝ) ^ 2)) := hCRT
    _ ≤ 2 * (k : ℝ) ^ 2 + X / (m : ℝ) *
        (1 + Real.log ((k : ℝ) ^ 2)) := by
      have hh := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.floor_le hX) hmR.le) hlog
      linarith

/-- A natural cubic cutoff with an explicit two-fold overhead. -/
theorem exists_cube_cutoff (X : ℝ) (hX : 1 ≤ X) :
    ∃ k : ℕ, 2 ≤ k ∧ ⌊X⌋₊ ≤ k ^ 3 ∧ (k : ℝ) ≤ 2 * X ^ (1 / 3 : ℝ) := by
  let R : ℝ := X ^ (1 / 3 : ℝ)
  let k : ℕ := ⌊R⌋₊ + 1
  have hR1 : 1 ≤ R := by
    dsimp [R]
    exact Real.one_le_rpow hX (by norm_num)
  have hfloor : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR1)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hRle : R ≤ (k : ℝ) := by
    have h := Nat.lt_floor_add_one R
    dsimp [k]
    simpa only [Nat.cast_add, Nat.cast_one] using h.le
  have hkR : (k : ℝ) ≤ 2 * R := by
    have h := Nat.floor_le (by linarith : 0 ≤ R)
    dsimp [k]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  have hRpow : R ^ (3 : ℕ) = X := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ X)]
    norm_num
  have hXkR : X ≤ (k : ℝ) ^ 3 := by
    rw [← hRpow]
    exact pow_le_pow_left₀ (by linarith) hRle 3
  have hXk : ⌊X⌋₊ ≤ k ^ 3 := by
    have h : (⌊X⌋₊ : ℝ) ≤ (k : ℝ) ^ 3 := (Nat.floor_le (by linarith)).trans hXkR
    exact_mod_cast h
  exact ⟨k, hk, hXk, hkR⟩

/-- Flooring the square root costs at most a factor of two when `Y ≥ 4`.
The square is bounded in the correct direction for the CRT theorem. -/
theorem exists_sqrt_cutoff (Y : ℝ) (hY : 4 ≤ Y) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ^ 2 ≤ Y ∧ Real.sqrt Y / 2 ≤ (m : ℝ) := by
  let m : ℕ := ⌊Real.sqrt Y⌋₊
  have hY0 : 0 ≤ Y := by linarith
  have hsqrt : 2 ≤ Real.sqrt Y := by
    apply (Real.le_sqrt (by norm_num) hY0).mpr
    linarith
  have hmupper : (m : ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg Y)
  have hmlower : Real.sqrt Y / 2 ≤ (m : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.sqrt Y)
    dsimp [m]
    linarith
  have hmpos : 0 < m := by
    have hmR : (0 : ℝ) < m := by linarith
    exact_mod_cast hmR
  have hmsq : (m : ℝ) ^ 2 ≤ Y := by
    calc
      _ ≤ (Real.sqrt Y) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmupper 2
      _ = Y := Real.sq_sqrt hY0
  exact ⟨m, hmpos, hmsq, hmlower⟩

/-- Closed form for the threshold `Y = X^(a/4)`. -/
theorem cutoff_eq_exp (X : ℝ) (hX : 0 < X) :
    X ^ (deficit (Real.log X) / 4) = Real.exp (savingScale (Real.log X) / 16) := by
  rw [Real.rpow_def_of_pos hX]
  congr 1
  have h := deficit_mul (Real.log X)
  nlinarith

/-- Closed form for the square root of the threshold. -/
theorem sqrt_cutoff_eq_exp (X : ℝ) (hX : 0 < X) :
    Real.sqrt (X ^ (deficit (Real.log X) / 4)) =
      Real.exp (savingScale (Real.log X) / 32) := by
  rw [cutoff_eq_exp X hX, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

/-- The saving scale lies between `0` and `T` once `T ≥ e`. -/
theorem savingScale_bounds (T : ℝ) (hT : Real.exp 1 ≤ T) :
    0 ≤ savingScale T ∧ savingScale T ≤ T := by
  have ha := deficit_bounds T hT
  have hT0 : 0 ≤ T := (Real.exp_pos 1).le.trans hT
  have hid := deficit_mul T
  constructor
  · nlinarith [mul_nonneg ha.1 hT0]
  · nlinarith [mul_nonneg (show 0 ≤ (1 / 4 : ℝ) - deficit T by linarith [ha.2]) hT0]

/-- The square of the cubic cutoff is at most `4 X^(2/3)`. -/
theorem cube_cutoff_square_le (X : ℝ) (k : ℕ) (hX : 1 ≤ X)
    (hk : (k : ℝ) ≤ 2 * X ^ (1 / 3 : ℝ)) :
    (k : ℝ) ^ 2 ≤ 4 * X ^ (2 / 3 : ℝ) := by
  have hp : (X ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = X ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ X)]
    norm_num
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2
  nlinarith

/-- The harmonic factor in the CRT bound is `≤ 4 log X` under the same
cubic-cutoff conditions, once `log X ≥ 1`. -/
theorem cube_cutoff_log_le (X : ℝ) (k : ℕ) (hX : 1 ≤ X) (hk : 2 ≤ k)
    (hlogX : 1 ≤ Real.log X)
    (hkupper : (k : ℝ) ≤ 2 * X ^ (1 / 3 : ℝ)) :
    1 + Real.log ((k : ℝ) ^ 2) ≤ 4 * Real.log X := by
  have hXpos : 0 < X := by linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2pos : 0 < (k : ℝ) ^ 2 := by positivity
  have hpow : X ^ (2 / 3 : ℝ) ≤ X := by
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
      _ = X := Real.rpow_one X
  have hsq : (k : ℝ) ^ 2 ≤ 4 * X :=
    (cube_cutoff_square_le X k hX hkupper).trans
      (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hlog := Real.log_le_log hk2pos hsq
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hXpos.ne'] at hlog
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  linarith

/-- The exact threshold is eventually at least four; this licenses flooring its
square root without losing more than a factor two. -/
theorem eventually_cutoff_ge_four :
    ∀ᶠ X : ℝ in atTop, 4 ≤ X ^ (deficit (Real.log X) / 4) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (savingScale_tendsto_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 64] with
    X hX hscale
  change 64 ≤ savingScale (Real.log X) at hscale
  rw [cutoff_eq_exp X hX]
  have h := Real.add_one_le_exp (savingScale (Real.log X) / 16)
  linarith

/-- A fixed logarithmic factor and the factor introduced by flooring the
square root are absorbed with room to spare between `1/32` and `1/100`. -/
theorem eventually_polylog_absorption :
    ∀ᶠ T : ℝ in atTop,
      8 * T * Real.exp (-(savingScale T) / 32) ≤
        Real.exp (-(savingScale T) / 100) := by
  filter_upwards [eventually_ge_atTop (8 : ℝ),
    eventually_log_le_savingScale (1 / 200) (by norm_num)] with T hT hsmall
  have hTpos : 0 < T := by linarith
  have hscale0 : 0 ≤ savingScale T := by
    have hlog : 0 < Real.log T := Real.log_pos (by linarith)
    nlinarith
  have h8T : 8 * T ≤ Real.exp (savingScale T / 100) := by
    calc
      _ ≤ T ^ 2 := by nlinarith
      _ = Real.exp (2 * Real.log T) := by
        rw [show (2 : ℝ) * Real.log T = Real.log T + Real.log T by ring,
          Real.exp_add, Real.exp_log hTpos]
        ring
      _ ≤ Real.exp (savingScale T / 100) := by
        apply Real.exp_le_exp.mpr
        linarith
  calc
    8 * T * Real.exp (-(savingScale T) / 32) ≤
        Real.exp (savingScale T / 100) * Real.exp (-(savingScale T) / 32) :=
      mul_le_mul_of_nonneg_right h8T (Real.exp_pos _).le
    _ = Real.exp (savingScale T / 100 - savingScale T / 32) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(savingScale T) / 100) := by
      apply Real.exp_le_exp.mpr
      nlinarith

/-- The `O(X^(2/3))` term from the balanced-divisor decomposition fits under
one copy of the claimed final bound. -/
theorem cube_error_absorption (X : ℝ) (hX : 1 ≤ X)
    (hlog : 28 ≤ Real.log X) (hscale : savingScale (Real.log X) ≤ Real.log X) :
    8 * X ^ (2 / 3 : ℝ) ≤ X * Real.exp (-(savingScale (Real.log X)) / 100) := by
  have hXpos : 0 < X := by linarith
  have he : 8 ≤ Real.exp (Real.log X / 4) := by
    have h := Real.add_one_le_exp (Real.log X / 4)
    linarith
  calc
    8 * X ^ (2 / 3 : ℝ) ≤ Real.exp (Real.log X / 4) * X ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (by linarith) _)
    _ = Real.exp (Real.log X / 4 + Real.log X * (2 / 3 : ℝ)) := by
      rw [Real.rpow_def_of_pos hXpos, ← Real.exp_add]
    _ ≤ Real.exp (Real.log X - savingScale (Real.log X) / 100) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = X * Real.exp (-(savingScale (Real.log X)) / 100) := by
      rw [show Real.log X - savingScale (Real.log X) / 100 =
        Real.log X + (-(savingScale (Real.log X)) / 100) by ring,
        Real.exp_add, Real.exp_log hXpos]

/-- Bounding the harmonic/CRT term after both integer cutoffs have been
chosen. -/
theorem crt_harmonic_term_le (X Y : ℝ) (k m : ℕ)
    (hX : 1 ≤ X) (hlogX : 1 ≤ Real.log X) (hY : 4 ≤ Y)
    (hk : 2 ≤ k) (hkupper : (k : ℝ) ≤ 2 * X ^ (1 / 3 : ℝ))
    (hm : 0 < m) (hmlower : Real.sqrt Y / 2 ≤ (m : ℝ)) :
    X / (m : ℝ) * (1 + Real.log ((k : ℝ) ^ 2)) ≤
      8 * X * Real.log X / Real.sqrt Y := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hrootpos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by linarith)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hHnonneg : 0 ≤ 1 + Real.log ((k : ℝ) ^ 2) := by
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    linarith [Real.log_nonneg hk2]
  have hdiv : X / (m : ℝ) ≤ 2 * X / Real.sqrt Y := by
    calc
      _ ≤ X / (Real.sqrt Y / 2) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hmlower
      _ = 2 * X / Real.sqrt Y := by ring
  calc
    X / (m : ℝ) * (1 + Real.log ((k : ℝ) ^ 2)) ≤
        (2 * X / Real.sqrt Y) * (1 + Real.log ((k : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right hdiv hHnonneg
    _ ≤ (2 * X / Real.sqrt Y) * (4 * Real.log X) :=
      mul_le_mul_of_nonneg_left (cube_cutoff_log_le X k hX hk hlogX hkupper) (by positivity)
    _ = 8 * X * Real.log X / Real.sqrt Y := by ring

/-- The high-λ set contributes at most two copies of the final exponential
bound; both floors and the `O(X^(2/3))` contribution are explicit. -/
theorem eventually_highLambdaSet_ncard_le :
    ∀ᶠ X : ℝ in atTop,
      ((highLambdaSet X (X ^ (deficit (Real.log X) / 4))).ncard : ℝ) ≤
        2 * (X * Real.exp (-(savingScale (Real.log X)) / 100)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (28 : ℝ) (Real.exp 1)),
    eventually_cutoff_ge_four,
    Real.tendsto_log_atTop.eventually eventually_polylog_absorption] with
    X hX hlog hY hpoly
  have hXpos : 0 < X := by linarith
  have hlog28 : 28 ≤ Real.log X := (le_max_left _ _).trans hlog
  have hloge : Real.exp 1 ≤ Real.log X := (le_max_right _ _).trans hlog
  have hlog1 : 1 ≤ Real.log X := by linarith
  have hscale := savingScale_bounds (Real.log X) hloge
  let Y : ℝ := X ^ (deficit (Real.log X) / 4)
  have hY' : 4 ≤ Y := hY
  obtain ⟨k, hk, hXk, hkupper⟩ := exists_cube_cutoff X hX
  obtain ⟨m, hm, hmY, hmlower⟩ := exists_sqrt_cutoff Y hY'
  have hcount := highLambdaSet_ncard_le X Y k m (by linarith) hk hm hXk hmY
  have hsmall : 2 * (k : ℝ) ^ 2 ≤
      X * Real.exp (-(savingScale (Real.log X)) / 100) := by
    calc
      _ ≤ 8 * X ^ (2 / 3 : ℝ) := by
        have h := cube_cutoff_square_le X k hX hkupper
        linarith
      _ ≤ X * Real.exp (-(savingScale (Real.log X)) / 100) :=
        cube_error_absorption X hX hlog28 hscale.2
  have hlarge : X / (m : ℝ) * (1 + Real.log ((k : ℝ) ^ 2)) ≤
      X * Real.exp (-(savingScale (Real.log X)) / 100) := by
    calc
      _ ≤ 8 * X * Real.log X / Real.sqrt Y :=
        crt_harmonic_term_le X Y k m hX hlog1 hY' hk hkupper hm hmlower
      _ = X * (8 * Real.log X * Real.exp (-(savingScale (Real.log X)) / 32)) := by
        dsimp [Y]
        rw [sqrt_cutoff_eq_exp X hXpos, div_eq_mul_inv,
          show -(savingScale (Real.log X)) / 32 =
            -(savingScale (Real.log X) / 32) by ring,
          Real.exp_neg]
        ring
      _ ≤ X * Real.exp (-(savingScale (Real.log X)) / 100) :=
        mul_le_mul_of_nonneg_left hpoly hXpos.le
  change ((highLambdaSet X Y).ncard : ℝ) ≤ _
  linarith

/-- The low-λ bound is stronger than one copy of the final bound. -/
theorem eventually_lowLambdaSet_le_final_scale :
    ∀ᶠ X : ℝ in atTop,
      ((lowLambdaSet X (X ^ (deficit (Real.log X) / 4))).ncard : ℝ) ≤
        X * Real.exp (-(savingScale (Real.log X)) / 100) := by
  filter_upwards [eventually_lowLambdaSet_ncard_le, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)] with X hlow hX hlog
  have hXpos : 0 < X := by linarith
  have hscale0 := (savingScale_bounds (Real.log X) hlog).1
  have hpow : X ^ (1 - deficit (Real.log X) / 2) =
      X * Real.exp (-(savingScale (Real.log X)) / 8) := by
    rw [Real.rpow_def_of_pos hXpos]
    calc
      Real.exp (Real.log X * (1 - deficit (Real.log X) / 2)) =
          Real.exp (Real.log X + (-(savingScale (Real.log X)) / 8)) := by
        congr 1
        have h := deficit_mul (Real.log X)
        nlinarith
      _ = X * Real.exp (-(savingScale (Real.log X)) / 8) := by
        rw [Real.exp_add, Real.exp_log hXpos]
  calc
    ((lowLambdaSet X (X ^ (deficit (Real.log X) / 4))).ncard : ℝ) ≤
        X ^ (1 - deficit (Real.log X) / 2) := hlow
    _ = X * Real.exp (-(savingScale (Real.log X)) / 8) := hpow
    _ ≤ X * Real.exp (-(savingScale (Real.log X)) / 100) := by
      apply mul_le_mul_of_nonneg_left _ hXpos.le
      apply Real.exp_le_exp.mpr
      nlinarith

/-- Every Carmichael number is covered by the low and high sets; equality at
the cutoff is allowed in both sets, so no rounding boundary is omitted. -/
theorem counting_le_low_add_high (X Y : ℝ) :
    Erdos1057.carmichaelCounting X ≤
      ((lowLambdaSet X Y).ncard : ℝ) + ((highLambdaSet X Y).ncard : ℝ) := by
  classical
  let S : Set ℕ := {n | IsCarmichael n ∧ (n : ℝ) ≤ X}
  have hfinite : (lowLambdaSet X Y ∪ highLambdaSet X Y).Finite := by
    apply (Finset.finite_toSet (Finset.Icc 0 ⌊X⌋₊)).subset
    intro n hn
    have hnX : (n : ℝ) ≤ X := by
      rcases hn with hl | hh
      · exact hl.2.1
      · exact hh.2.1
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le n, Nat.le_floor hnX⟩)
  have hcover : S ⊆ lowLambdaSet X Y ∪ highLambdaSet X Y := by
    intro n hn
    rcases le_total (ArithmeticFunction.carmichael n : ℝ) Y with hlow | hhigh
    · exact Or.inl ⟨hn.1, hn.2, hlow⟩
    · exact Or.inr ⟨hn.1, hn.2, hhigh⟩
  have hcard : S.ncard ≤ (lowLambdaSet X Y).ncard + (highLambdaSet X Y).ncard :=
    (Set.ncard_le_ncard hcover hfinite).trans (Set.ncard_union_le _ _)
  change (S.ncard : ℝ) ≤ _
  exact_mod_cast hcard

/-- Unconditional Carmichael counting upper bound with the requested constant.
This is a sublinear upper estimate, not a disproof of Erdős Problem 1057. -/
theorem eventually_carmichaelCounting_le_lambda_bound :
    ∀ᶠ X : ℝ in atTop,
      Erdos1057.carmichaelCounting X ≤
        3 * X * Real.exp (-(1 / 100 : ℝ) * Real.log X *
          Real.log (Real.log (Real.log X)) / Real.log (Real.log X)) := by
  filter_upwards [eventually_lowLambdaSet_le_final_scale,
    eventually_highLambdaSet_ncard_le] with X hlow hhigh
  have hsplit := counting_le_low_add_high X (X ^ (deficit (Real.log X) / 4))
  have harg : -(savingScale (Real.log X)) / 100 =
      -(1 / 100 : ℝ) * Real.log X *
        Real.log (Real.log (Real.log X)) / Real.log (Real.log X) := by
    unfold savingScale
    ring
  rw [← harg]
  nlinarith

/-- A distinct proper divisor of `L` for each admissible odd prime power:
encode `p` by the even divisor `p-1`, and `p^(j+1)` for `j ≥ 1` by the
odd divisor `p^j`. -/
def oddPrimePowerCode (t : ℕ × ℕ) : ℕ :=
  if t.2 = 0 then t.1 - 1 else t.1 ^ t.2

theorem oddPrimePowerCode_dvd {p j L : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdiv : ArithmeticFunction.carmichael (p ^ (j + 1)) ∣ L) :
    oddPrimePowerCode (p, j) ∣ L := by
  have hlambda : ArithmeticFunction.carmichael (p ^ (j + 1)) =
      p ^ j * (p - 1) := by
    rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two _ hp hp2,
      Nat.totient_prime_pow_succ hp j]
  rw [hlambda] at hdiv
  by_cases hj : j = 0
  · simp only [oddPrimePowerCode, hj, if_true]
    exact (dvd_mul_left (p - 1) (p ^ j)).trans hdiv
  · simp only [oddPrimePowerCode, hj, if_false]
    exact (dvd_mul_right (p ^ j) (p - 1)).trans hdiv

theorem oddPrimePowerCode_ne_one {p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    oddPrimePowerCode (p, j) ≠ 1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases hj : j = 0
  · simp only [oddPrimePowerCode, hj, if_true]
    omega
  · simp only [oddPrimePowerCode, hj, if_false]
    have hpow := Nat.le_pow (show 0 < j by omega) (a := p)
    omega

theorem oddPrimePowerCode_le {p j : ℕ} (hp : p.Prime) :
    oddPrimePowerCode (p, j) ≤ p ^ (j + 1) := by
  by_cases hj : j = 0
  · subst j
    simp only [oddPrimePowerCode, if_true, zero_add, pow_one]
    exact Nat.sub_le _ _
  · simp only [oddPrimePowerCode, hj, if_false]
    exact Nat.pow_le_pow_right hp.pos (by omega)

theorem oddPrimePowerCode_injOn (S : Finset (ℕ × ℕ))
    (hodd : ∀ t ∈ S, t.1.Prime ∧ t.1 ≠ 2) :
    Set.InjOn oddPrimePowerCode (S : Set (ℕ × ℕ)) := by
  intro x hx y hy heq
  rcases x with ⟨p, j⟩
  rcases y with ⟨q, k⟩
  have hp := (hodd (p, j) hx).1
  have hp2 := (hodd (p, j) hx).2
  have hq := (hodd (q, k) hy).1
  have hq2 := (hodd (q, k) hy).2
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hpodd : (p ^ j) % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two hp2).pow)
  have hqodd : (q ^ k) % 2 = 1 := Nat.odd_iff.mp ((hq.odd_of_ne_two hq2).pow)
  have hp2le := hp.two_le
  have hq2le := hq.two_le
  by_cases hj : j = 0 <;> by_cases hk : k = 0
  · simp only [oddPrimePowerCode, hj, hk, if_true] at heq
    simp only [Prod.mk.injEq]
    omega
  · simp only [oddPrimePowerCode, hj, hk, if_true, if_false] at heq
    exfalso
    omega
  · simp only [oddPrimePowerCode, hj, hk, if_true, if_false] at heq
    exfalso
    omega
  · simp only [oddPrimePowerCode, hj, hk, if_false] at heq
    obtain ⟨hpq, hjk⟩ := hp.pow_inj' hq hj hk heq
    simp only [Prod.mk.injEq]
    exact ⟨hpq, hjk⟩

/-- The weighted odd prime-power costs inject into the divisor sum with the
unit divisor removed; no squarefreeness assumption is made. -/
theorem oddPrimePower_weight_le (L : ℕ) (s : ℝ) (S : Finset (ℕ × ℕ))
    (hL : 1 ≤ L) (hs : 0 ≤ s)
    (hvalid : ∀ t ∈ S, t.1.Prime ∧ t.1 ≠ 2 ∧
      ArithmeticFunction.carmichael (t.1 ^ (t.2 + 1)) ∣ L) :
    (∑ t ∈ S, ((t.1 : ℝ) ^ (-s)) ^ (t.2 + 1)) ≤
      (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) - 1 := by
  classical
  let D := S.image oddPrimePowerCode
  have hodd : ∀ t ∈ S, t.1.Prime ∧ t.1 ≠ 2 := by
    intro t ht
    exact ⟨(hvalid t ht).1, (hvalid t ht).2.1⟩
  have hinj := oddPrimePowerCode_injOn S hodd
  have hsubset : D ⊆ L.divisors.erase 1 := by
    intro d hd
    obtain ⟨⟨p, j⟩, ht, rfl⟩ := Finset.mem_image.mp hd
    have hv := hvalid (p, j) ht
    apply Finset.mem_erase.mpr
    exact ⟨oddPrimePowerCode_ne_one hv.1 hv.2.1,
      Nat.mem_divisors.mpr ⟨oddPrimePowerCode_dvd hv.1 hv.2.1 hv.2.2, by omega⟩⟩
  have hpoint : ∀ t ∈ S, ((t.1 : ℝ) ^ (-s)) ^ (t.2 + 1) ≤
      ((oddPrimePowerCode t : ℕ) : ℝ) ^ (-s) := by
    intro t ht
    rcases t with ⟨p, j⟩
    have hp := (hvalid (p, j) ht).1
    have hp2 := (hvalid (p, j) ht).2.1
    have hcodepos : (0 : ℝ) < ((oddPrimePowerCode (p, j) : ℕ) : ℝ) := by
      have hdiv := oddPrimePowerCode_dvd hp hp2 (hvalid (p, j) ht).2.2
      exact_mod_cast (Nat.pos_of_dvd_of_pos hdiv (by omega : 0 < L))
    have hcodele : ((oddPrimePowerCode (p, j) : ℕ) : ℝ) ≤ (p ^ (j + 1) : ℕ) := by
      exact_mod_cast (oddPrimePowerCode_le hp (j := j))
    calc
      ((p : ℝ) ^ (-s)) ^ (j + 1) = ((p ^ (j + 1) : ℕ) : ℝ) ^ (-s) := by
        rw [Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg p) (-s) (j + 1)]
      _ ≤ ((oddPrimePowerCode (p, j) : ℕ) : ℝ) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hcodepos hcodele (by linarith)
  have hone : 1 ∈ L.divisors := Nat.mem_divisors.mpr ⟨one_dvd L, by omega⟩
  have hsum : (∑ d ∈ L.divisors.erase 1, (d : ℝ) ^ (-s)) + 1 =
      ∑ d ∈ L.divisors, (d : ℝ) ^ (-s) := by
    simpa using Finset.sum_erase_add L.divisors (fun d : ℕ ↦ (d : ℝ) ^ (-s)) hone
  calc
    (∑ t ∈ S, ((t.1 : ℝ) ^ (-s)) ^ (t.2 + 1)) ≤
        ∑ t ∈ S, ((oddPrimePowerCode t : ℕ) : ℝ) ^ (-s) := Finset.sum_le_sum hpoint
    _ = ∑ d ∈ D, (d : ℝ) ^ (-s) := by
      exact (Finset.sum_image (f := fun d : ℕ ↦ (d : ℝ) ^ (-s)) hinj).symm
    _ ≤ ∑ d ∈ L.divisors.erase 1, (d : ℝ) ^ (-s) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro d hd hnot
      exact Real.rpow_nonneg (Nat.cast_nonneg d) _
    _ = (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) - 1 := by linarith


/-- The prime `2` is the exceptional local factor when the squarefree
restriction is dropped. For `s ≥ 3/4`, even the full finite geometric sum
is at most `exp 1`. -/
theorem two_power_geometric_le_exp_one (s : ℝ) (K : ℕ) (hs : (3 / 4 : ℝ) ≤ s) :
    (∑ j ∈ Finset.range K, ((2 : ℝ) ^ (-s)) ^ j) ≤ Real.exp 1 := by
  let u : ℝ := (2 : ℝ) ^ (-s)
  have hu : 0 ≤ u := Real.rpow_nonneg (by norm_num) _
  have hu4 : u ^ 4 ≤ (1 / 8 : ℝ) := by
    calc
      u ^ 4 = (2 : ℝ) ^ ((-s) * (4 : ℝ)) := by
        dsimp [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ (2 : ℝ) ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (1 / 8 : ℝ) := by
        rw [Real.rpow_neg (by norm_num)]
        norm_num
  have hubound : u ≤ 3 / 5 := by
    by_contra h
    have hgt : (3 / 5 : ℝ) < u := lt_of_not_ge h
    have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 3 / 5 by norm_num) hgt.le 4
    norm_num at hp
    linarith
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range K, u ^ j := by
    exact Finset.sum_nonneg (fun j hj ↦ pow_nonneg hu _)
  have hgeom := geom_sum_mul u K
  have hpow0 : 0 ≤ u ^ K := pow_nonneg hu _
  have hprod : 0 ≤ (∑ j ∈ Finset.range K, u ^ j) * (3 / 5 - u) :=
    mul_nonneg hsum0 (by linarith)
  have hsum : (∑ j ∈ Finset.range K, u ^ j) ≤ (5 / 2 : ℝ) := by
    nlinarith
  calc
    (∑ j ∈ Finset.range K, ((2 : ℝ) ^ (-s)) ^ j) ≤ 5 / 2 := hsum
    _ ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]

/-- Dirichlet weight supported on positive integers whose λ divides `L`. -/
noncomputable def lambdaDivisorWeight (L : ℕ) (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else if ArithmeticFunction.carmichael n ∣ L
    then (n : ℝ) ^ (-s) else 0, by simp⟩

theorem lambdaDivisorWeight_apply (L : ℕ) (s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    lambdaDivisorWeight L s n =
      if ArithmeticFunction.carmichael n ∣ L then (n : ℝ) ^ (-s) else 0 := by
  simp [lambdaDivisorWeight, hn]

theorem lambdaDivisorWeight_nonneg (L : ℕ) (s : ℝ) (n : ℕ) :
    0 ≤ lambdaDivisorWeight L s n := by
  by_cases hn : n = 0
  · simp [lambdaDivisorWeight, hn]
  · rw [lambdaDivisorWeight_apply L s hn]
    split_ifs <;> positivity

theorem lambdaDivisorWeight_multiplicative (L : ℕ) (s : ℝ) :
    (lambdaDivisorWeight L s).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · have hlam1 : ArithmeticFunction.carmichael 1 = 1 := by
      simpa using (ArithmeticFunction.carmichael_two_pow_of_le_two (n := 0) (by norm_num))
    simp [lambdaDivisorWeight, hlam1]
  · intro m n hm hn hcop
    rw [lambdaDivisorWeight_apply L s (mul_ne_zero hm hn),
      lambdaDivisorWeight_apply L s hm, lambdaDivisorWeight_apply L s hn]
    have hl : ArithmeticFunction.carmichael (m * n) ∣ L ↔
        ArithmeticFunction.carmichael m ∣ L ∧ ArithmeticFunction.carmichael n ∣ L := by
      rw [ArithmeticFunction.carmichael_mul hcop, Nat.lcm_dvd_iff]
    by_cases hml : ArithmeticFunction.carmichael m ∣ L <;>
      by_cases hnl : ArithmeticFunction.carmichael n ∣ L <;>
      simp [hl, hml, hnl, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

/-- The divisor sum of the multiplicative weight. -/
noncomputable def lambdaDivisorSum (L : ℕ) (s : ℝ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lambdaDivisorWeight L s

theorem lambdaDivisorSum_apply (L : ℕ) (s : ℝ) (M : ℕ) :
    lambdaDivisorSum L s M = ∑ d ∈ M.divisors, lambdaDivisorWeight L s d := by
  rw [lambdaDivisorSum, ArithmeticFunction.coe_zeta_mul_apply]

theorem lambdaDivisorSum_multiplicative (L : ℕ) (s : ℝ) :
    (lambdaDivisorSum L s).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul (lambdaDivisorWeight_multiplicative L s)

/-- The product over powers of `p` with λ dividing `L`. -/
noncomputable def lambdaLocalFactor (L : ℕ) (s : ℝ) (p k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    if ArithmeticFunction.carmichael (p ^ j) ∣ L then ((p : ℝ) ^ (-s)) ^ j else 0

theorem lambdaLocalFactor_nonneg (L : ℕ) (s : ℝ) (p k : ℕ) :
    0 ≤ lambdaLocalFactor L s p k := by
  unfold lambdaLocalFactor
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> positivity

theorem lambdaDivisorSum_prime_pow (L : ℕ) (s : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    lambdaDivisorSum L s (p ^ k) = lambdaLocalFactor L s p k := by
  rw [lambdaDivisorSum_apply, Nat.sum_divisors_prime_pow hp]
  unfold lambdaLocalFactor
  apply Finset.sum_congr rfl
  intro j hj
  rw [lambdaDivisorWeight_apply L s (pow_ne_zero _ hp.ne_zero)]
  split_ifs with h
  · simpa only [Nat.cast_pow] using (Real.rpow_pow_comm (Nat.cast_nonneg p) (-s) j).symm
  · rfl

theorem lambdaDivisorSum_euler (L M : ℕ) (s : ℝ) (hM : M ≠ 0) :
    (∑ d ∈ M.divisors, lambdaDivisorWeight L s d) =
      ∏ p ∈ M.primeFactors, lambdaLocalFactor L s p (M.factorization p) := by
  calc
    _ = lambdaDivisorSum L s M := (lambdaDivisorSum_apply L s M).symm
    _ = M.factorization.prod (fun p k ↦ lambdaDivisorSum L s (p ^ k)) :=
      (lambdaDivisorSum_multiplicative L s).multiplicative_factorization _ hM
    _ = _ := by
      apply Finset.prod_congr (Nat.support_factorization M)
      intro p hp
      exact lambdaDivisorSum_prime_pow L s (Nat.prime_of_mem_primeFactors hp) _

/-- The nonconstant terms of a local Euler factor, indexed from one. -/
noncomputable def lambdaLocalTail (L : ℕ) (s : ℝ) (p k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,
    if ArithmeticFunction.carmichael (p ^ (j + 1)) ∣ L
      then ((p : ℝ) ^ (-s)) ^ (j + 1) else 0

theorem lambdaLocalTail_nonneg (L : ℕ) (s : ℝ) (p k : ℕ) :
    0 ≤ lambdaLocalTail L s p k := by
  unfold lambdaLocalTail
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> positivity

theorem lambdaLocalFactor_eq_one_add_tail (L : ℕ) (s : ℝ) (p k : ℕ) :
    lambdaLocalFactor L s p k = 1 + lambdaLocalTail L s p k := by
  have hlam1 : ArithmeticFunction.carmichael 1 = 1 := by
    simpa using (ArithmeticFunction.carmichael_two_pow_of_le_two (n := 0) (by norm_num))
  unfold lambdaLocalFactor lambdaLocalTail
  rw [Finset.sum_range_succ']
  simp [hlam1, add_comm]

theorem lambdaLocalTail_mono (L : ℕ) (s : ℝ) (p k j : ℕ) (h : k ≤ j) :
    lambdaLocalTail L s p k ≤ lambdaLocalTail L s p j := by
  unfold lambdaLocalTail
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro n hn hnot
  split_ifs <;> positivity

/-- Finite Euler product over odd primes, including all admissible powers. -/
theorem odd_local_product_le (L : ℕ) (s : ℝ) (P : Finset ℕ) (e : ℕ → ℕ)
    (hL : 1 ≤ L) (hs : 0 ≤ s)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ P, lambdaLocalFactor L s p (e p)) ≤
      Real.exp ((∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) - 1) := by
  classical
  let K : ℕ := ∑ p ∈ P, e p
  let S : Finset (ℕ × ℕ) := (P.product (Finset.range K)).filter
    (fun t ↦ ArithmeticFunction.carmichael (t.1 ^ (t.2 + 1)) ∣ L)
  have hK : ∀ p ∈ P, e p ≤ K := by
    intro p hp
    exact Finset.single_le_sum (s := P) (fun q hq ↦ Nat.zero_le (e q)) hp
  have hvalid : ∀ t ∈ S, t.1.Prime ∧ t.1 ≠ 2 ∧
      ArithmeticFunction.carmichael (t.1 ^ (t.2 + 1)) ∣ L := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    have hp : t.1 ∈ P := (Finset.mem_product.mp ht'.1).1
    exact ⟨(hP t.1 hp).1, (hP t.1 hp).2, ht'.2⟩
  have hsum : (∑ p ∈ P, lambdaLocalTail L s p K) =
      ∑ t ∈ S, ((t.1 : ℝ) ^ (-s)) ^ (t.2 + 1) := by
    dsimp [S, lambdaLocalTail]
    rw [Finset.sum_filter, Finset.sum_product]
  calc
    (∏ p ∈ P, lambdaLocalFactor L s p (e p)) ≤
        ∏ p ∈ P, (1 + lambdaLocalTail L s p K) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact lambdaLocalFactor_nonneg L s p (e p)
      · intro p hp
        rw [lambdaLocalFactor_eq_one_add_tail]
        linarith [lambdaLocalTail_mono L s p (e p) K (hK p hp)]
    _ ≤ Real.exp (∑ p ∈ P, lambdaLocalTail L s p K) :=
      Real.prod_one_add_le_exp_sum P (fun p ↦ lambdaLocalTail_nonneg L s p K)
    _ = Real.exp (∑ t ∈ S, ((t.1 : ℝ) ^ (-s)) ^ (t.2 + 1)) := by rw [hsum]
    _ ≤ Real.exp ((∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) - 1) :=
      Real.exp_le_exp.mpr (oddPrimePower_weight_le L s S hL hs hvalid)

/-- The prime `2` costs at most `exp 1`, uniformly in the multiplicity. -/
theorem lambdaLocalFactor_two_le (L : ℕ) (s : ℝ) (k : ℕ) (hs : (3 / 4 : ℝ) ≤ s) :
    lambdaLocalFactor L s 2 k ≤ Real.exp 1 := by
  calc
    lambdaLocalFactor L s 2 k ≤
        ∑ j ∈ Finset.range (k + 1), ((2 : ℝ) ^ (-s)) ^ j := by
      unfold lambdaLocalFactor
      apply Finset.sum_le_sum
      intro j hj
      split_ifs
      · exact le_rfl
      · positivity
    _ ≤ Real.exp 1 := two_power_geometric_le_exp_one s (k + 1) hs

/-- Uniform Euler bound for the unrestricted λ-divisibility weight, with no
squarefree hypothesis. -/
theorem lambdaDivisorSum_le_exp (L M : ℕ) (s : ℝ) (hL : 1 ≤ L) (hM : M ≠ 0)
    (hs : (3 / 4 : ℝ) ≤ s) :
    (∑ d ∈ M.divisors, lambdaDivisorWeight L s d) ≤
      Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) := by
  classical
  let P := M.primeFactors.erase 2
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp'.2, hp'.1⟩
  have hodd := odd_local_product_le L s P M.factorization hL (by linarith) hP
  rw [lambdaDivisorSum_euler L M s hM]
  by_cases htwo : 2 ∈ M.primeFactors
  · rw [← Finset.mul_prod_erase M.primeFactors
      (fun p ↦ lambdaLocalFactor L s p (M.factorization p)) htwo]
    change lambdaLocalFactor L s 2 (M.factorization 2) *
      (∏ p ∈ P, lambdaLocalFactor L s p (M.factorization p)) ≤ _
    calc
      _ ≤ Real.exp 1 * (∏ p ∈ P, lambdaLocalFactor L s p (M.factorization p)) := by
        apply mul_le_mul_of_nonneg_right (lambdaLocalFactor_two_le L s _ hs)
        exact Finset.prod_nonneg (fun p hp ↦ lambdaLocalFactor_nonneg L s p _)
      _ ≤ Real.exp 1 * Real.exp ((∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) - 1) :=
        mul_le_mul_of_nonneg_left hodd (Real.exp_pos _).le
      _ = Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) := by
        rw [← Real.exp_add]
        congr 1
        ring
  · have hP_eq : P = M.primeFactors := Finset.erase_eq_self.mpr htwo
    rw [← hP_eq]
    exact hodd.trans (Real.exp_le_exp.mpr (by linarith))

/-- All positive integers in a λ-divisibility fiber, without squarefreeness. -/
def fullLambdaFiber (L : ℕ) (X : ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ ArithmeticFunction.carmichael n ∣ L}

/-- An unconditional Rankin bound for the unrestricted λ-divisibility fiber.
The exponent range `s ≥ 3/4` pays for the exceptional powers of `2`. -/
theorem fullLambdaFiber_rankin (L : ℕ) (X s : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hs : (3 / 4 : ℝ) ≤ s) :
    ((fullLambdaFiber L X).ncard : ℝ) ≤
      X ^ s * Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) := by
  classical
  let N : ℕ := ⌊X⌋₊
  let F : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ ArithmeticFunction.carmichael n ∣ L)
  have hset : fullLambdaFiber L X = (F : Set ℕ) := by
    ext n
    simp only [fullLambdaFiber, Set.mem_ofPred_eq, F, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Icc, N, Nat.le_floor_iff hX, and_assoc]
  have hsub : F ⊆ N.factorial.divisors := by
    intro n hn
    have hn' : 1 ≤ n ∧ n ≤ N ∧ ArithmeticFunction.carmichael n ∣ L := by
      simpa [F, and_assoc] using hn
    apply Nat.mem_divisors.mpr
    exact ⟨Nat.dvd_factorial (by omega) hn'.2.1, (Nat.factorial_pos N).ne'⟩
  have hpoint : ∀ n ∈ F, (1 : ℝ) ≤ X ^ s * lambdaDivisorWeight L s n := by
    intro n hn
    have hn' : 1 ≤ n ∧ n ≤ N ∧ ArithmeticFunction.carmichael n ∣ L := by
      simpa [F, and_assoc] using hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnX : (n : ℝ) ≤ X := by
      exact (Nat.cast_le.mpr hn'.2.1).trans (Nat.floor_le hX)
    have hpow : (n : ℝ) ^ s ≤ X ^ s :=
      Real.rpow_le_rpow hnpos.le hnX (by linarith)
    have hrank : (1 : ℝ) ≤ X ^ s / (n : ℝ) ^ s :=
      (one_le_div (Real.rpow_pos_of_pos hnpos s)).mpr hpow
    rw [lambdaDivisorWeight_apply L s (by omega), if_pos hn'.2.2,
      Real.rpow_neg hnpos.le, ← div_eq_mul_inv]
    exact hrank
  have hcount : ((F.card : ℕ) : ℝ) ≤
      X ^ s * ∑ n ∈ N.factorial.divisors, lambdaDivisorWeight L s n := by
    calc
      ((F.card : ℕ) : ℝ) = ∑ _n ∈ F, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ F, X ^ s * lambdaDivisorWeight L s n := Finset.sum_le_sum hpoint
      _ = X ^ s * ∑ n ∈ F, lambdaDivisorWeight L s n := by rw [Finset.mul_sum]
      _ ≤ X ^ s * ∑ n ∈ N.factorial.divisors, lambdaDivisorWeight L s n := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX _)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro n hn hnot
        exact lambdaDivisorWeight_nonneg L s n
  rw [hset, Set.ncard_coe_finset]
  exact hcount.trans (mul_le_mul_of_nonneg_left
    (lambdaDivisorSum_le_exp L N.factorial s hL (Nat.factorial_pos N).ne' hs)
    (Real.rpow_nonneg hX _))

/-- Hence the displayed bound also holds for the exact λ-fiber over all
nonnegative integers; when `L > 0`, zero is automatically excluded. -/
theorem exactLambdaFiber_rankin (L : ℕ) (X s : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hs : (3 / 4 : ℝ) ≤ s) :
    (({n : ℕ | (n : ℝ) ≤ X ∧ ArithmeticFunction.carmichael n = L}.ncard : ℕ) : ℝ) ≤
      X ^ s * Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) := by
  classical
  have hsub : {n : ℕ | (n : ℝ) ≤ X ∧ ArithmeticFunction.carmichael n = L} ⊆
      fullLambdaFiber L X := by
    intro n hn
    have hn0 : n ≠ 0 := by
      intro hnzero
      subst n
      have heq : ArithmeticFunction.carmichael 0 = L := hn.2
      have hzero : ArithmeticFunction.carmichael 0 = 0 := ArithmeticFunction.carmichael.map_zero
      rw [hzero] at heq
      omega
    exact ⟨by omega, hn.1, hn.2 ▸ dvd_refl _⟩
  have hfinite : (fullLambdaFiber L X).Finite := by
    apply (Finset.finite_toSet (Finset.Icc 1 ⌊X⌋₊)).subset
    intro n hn
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hn.1, Nat.le_floor hn.2.1⟩)
  have hcard : (({n : ℕ | (n : ℝ) ≤ X ∧ ArithmeticFunction.carmichael n = L}.ncard : ℕ) : ℝ) ≤
      ((fullLambdaFiber L X).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hsub hfinite)
  exact hcard.trans (fullLambdaFiber_rankin L X s hL hX hs)


/-- Uniform little-o quantifiers for the logarithm of the divisor sum: the
threshold depends on `ε`, but not on `L`. -/
theorem eventually_log_divisor_sum_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ Real.exp T →
      Real.log (∑ d ∈ L.divisors, (d : ℝ) ^ (-(1 - deficit T))) ≤
        ε * Real.log T := by
  filter_upwards [eventually_ge_atTop (max (2 : ℝ) (Real.exp 1)),
    eventually_primeEnvelope_le (ε / 4) (by positivity)] with T hT henv
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTe : Real.exp 1 ≤ T := (le_max_right _ _).trans hT
  have ha := deficit_bounds T hTe
  intro L hL hLX
  have hlogL : Real.log (L : ℝ) ≤ T := by
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have h := Real.log_le_log hLpos hLX
    simpa only [Real.log_exp] using h
  have hbound := log_divisor_sum_le L T (deficit T) hL hT2 ha.1
    (by linarith [ha.2]) hlogL
  dsimp [primeEnvelope] at henv
  linarith

/-- Explicit threshold form of the final eventual statement. The threshold is
asserted to exist; this proof does not calculate its numerical value. -/
theorem exists_threshold_carmichaelCounting_le :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      Erdos1057.carmichaelCounting X ≤
        3 * X * Real.exp (-(1 / 100 : ℝ) * Real.log X *
          Real.log (Real.log (Real.log X)) / Real.log (Real.log X)) :=
  Filter.eventually_atTop.mp eventually_carmichaelCounting_le_lambda_bound

/-- The uniform divisor-sum bound written directly with the original real
cutoff `X`: the same eventual threshold works for every `1 ≤ L ≤ X`. -/
theorem eventually_divisor_sum_le_sqrt_log :
    ∀ᶠ X : ℝ in atTop, ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ X →
      (∑ d ∈ L.divisors, (d : ℝ) ^ (-(1 - deficit (Real.log X)))) ≤
        Real.sqrt (Real.log X) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually eventually_divisor_sum_le_sqrt] with X hX hdiv
  intro L hL hLX
  apply hdiv L hL
  simpa [Real.exp_log hX] using hLX

/-- The actual unrestricted exact-λ fiber bound after substituting the
uniform `sqrt(log X)` estimate. -/
theorem eventually_exactLambdaFiber_le :
    ∀ᶠ X : ℝ in atTop, ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ X →
      (({n : ℕ | (n : ℝ) ≤ X ∧ ArithmeticFunction.carmichael n = L}.ncard : ℕ) : ℝ) ≤
        X ^ (1 - deficit (Real.log X)) * Real.exp (Real.sqrt (Real.log X)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1),
    eventually_divisor_sum_le_sqrt_log] with X hX hlog hdiv
  intro L hL hLX
  have ha := deficit_bounds (Real.log X) hlog
  calc
    _ ≤ X ^ (1 - deficit (Real.log X)) *
        Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-(1 - deficit (Real.log X)))) :=
      exactLambdaFiber_rankin L X _ hL (by linarith) (by linarith [ha.2])
    _ ≤ X ^ (1 - deficit (Real.log X)) * Real.exp (Real.sqrt (Real.log X)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
      exact Real.exp_le_exp.mpr (hdiv L hL hLX)

/-- The `s ≥ 3/4` condition cannot be discarded when extending the Rankin
bound to *all* integers satisfying `λ(n) ∣ L`: at `s = 0`, `L = 2`, and
`X = 24` there are at least eight such integers, but the RHS is `e² < 8`.
This is not a counterexample to the exact-λ claim in the range used above. -/
theorem fullLambdaFiber_rankin_fails_at_zero :
    (24 : ℝ) ^ (0 : ℝ) *
        Real.exp (∑ d ∈ (2 : ℕ).divisors, (d : ℝ) ^ (-(0 : ℝ))) <
      ((fullLambdaFiber 2 24).ncard : ℝ) := by
  classical
  have h8 : ArithmeticFunction.carmichael 8 = 2 := by
    have h := ArithmeticFunction.carmichael_two_pow_of_ne_two (n := 3) (by norm_num)
    simpa using h
  have h3 : ArithmeticFunction.carmichael 3 = 2 := by
    simpa using (Erdos1057Audit.lambda_prime (p := 3) (by norm_num))
  have h24 : ArithmeticFunction.carmichael 24 = 2 := by
    have h := ArithmeticFunction.carmichael_mul (a := 8) (b := 3) (by decide)
    norm_num [h8, h3] at h ⊢
    exact h
  have hfin : (fullLambdaFiber 2 24).Finite := by
    apply (Finset.finite_toSet (Finset.Icc 1 24)).subset
    intro n hn
    have hn24 : n ≤ 24 := by exact_mod_cast hn.2.1
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hn.1, hn24⟩)
  have hsub : (((24 : ℕ).divisors : Finset ℕ) : Set ℕ) ⊆ fullLambdaFiber 2 24 := by
    intro n hn
    have hndiv : n ∣ 24 := (Nat.mem_divisors.mp hn).1
    have hnpos : 0 < n := Nat.pos_of_mem_divisors hn
    have hnle : n ≤ 24 := Nat.le_of_dvd (by norm_num) hndiv
    refine ⟨hnpos, by exact_mod_cast hnle, ?_⟩
    have h := ArithmeticFunction.carmichael_dvd hndiv
    simpa [h24] using h
  have hcard : (8 : ℝ) ≤ ((fullLambdaFiber 2 24).ncard : ℝ) := by
    have hnat : 8 ≤ (fullLambdaFiber 2 24).ncard := by
      calc
        8 = (((24 : ℕ).divisors : Finset ℕ) : Set ℕ).ncard := by
          rw [Set.ncard_coe_finset]
          decide
        _ ≤ (fullLambdaFiber 2 24).ncard := Set.ncard_le_ncard hsub hfin
    exact_mod_cast hnat
  have hsigma : (∑ d ∈ (2 : ℕ).divisors, (d : ℝ) ^ (-(0 : ℝ))) = 2 := by
    rw [Nat.prime_two.divisors]
    norm_num
  have hexp : Real.exp (2 : ℝ) < 8 := by
    have he : Real.exp 1 < (11 / 4 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hprod := mul_nonneg (show 0 ≤ (11 / 4 : ℝ) - Real.exp 1 by linarith)
      (show 0 ≤ (11 / 4 : ℝ) + Real.exp 1 by linarith)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  rw [hsigma]
  norm_num
  linarith


-- Audit the complete dependency closures of the principal results.
#print axioms fullLambdaFiber_rankin_fails_at_zero
#print axioms log_divisor_sum_le_four_primeFactors
#print axioms eventually_divisor_sum_le_sqrt_log
#print axioms eventually_exactLambdaFiber_le
#print axioms eventually_log_divisor_sum_le
#print axioms exists_threshold_carmichaelCounting_le
#print axioms fullLambdaFiber_rankin
#print axioms exactLambdaFiber_rankin
#print axioms lambdaDivisorWeight_multiplicative
#print axioms lambdaDivisorSum_euler
#print axioms odd_local_product_le
#print axioms lambdaDivisorSum_le_exp
#print axioms oddPrimePowerCode_dvd
#print axioms oddPrimePowerCode_injOn
#print axioms oddPrimePower_weight_le
#print axioms two_power_geometric_le_exp_one
#print axioms large_primeFactors_card_log
#print axioms large_primeFactors_weight_le
#print axioms small_primeFactors_weight_le
#print axioms primeFactors_weight_le
#print axioms log_divisor_sum_le
#print axioms rpow_deficit
#print axioms primeEnvelope_isLittleO_log
#print axioms eventually_divisor_sum_le_sqrt
#print axioms sqrt_mul_log_isLittleO_id
#print axioms eventually_sqrt_le_savingScale
#print axioms eventually_log_le_savingScale
#print axioms savingScale_tendsto_atTop
#print axioms eventually_low_power_absorption
#print axioms lowLambdaSet_ncard_le_of_divisor_bound
#print axioms eventually_lowLambdaSet_ncard_le
#print axioms highLambdaSet_ncard_le
#print axioms exists_cube_cutoff
#print axioms exists_sqrt_cutoff
#print axioms eventually_polylog_absorption
#print axioms cube_error_absorption
#print axioms crt_harmonic_term_le
#print axioms eventually_highLambdaSet_ncard_le
#print axioms eventually_lowLambdaSet_le_final_scale
#print axioms counting_le_low_add_high
#print axioms eventually_carmichaelCounting_le_lambda_bound

end Erdos1057LambdaAsymptotic
