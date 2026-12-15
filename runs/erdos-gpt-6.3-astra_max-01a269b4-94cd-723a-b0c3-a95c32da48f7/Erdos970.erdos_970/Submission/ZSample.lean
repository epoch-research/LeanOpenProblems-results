import Submission.Base
import Submission.ListDef
import Submission.PrEst
import Submission.ZSampleWeights

/-!
# Sampling a sparse reciprocal weight

Write `R` for the reciprocal sum over all primes in the sampling pool. We
allow up to `(log T - R) * T^10` selections, a slightly growing multiple of
`T^10`. This leaves enough room in the sparsity estimate, since the sum of
the charges is at most `R + #U / T^10`. It also absorbs the exponential
moment, since `R = O_c(log log T)` by the prime reciprocal estimate. Thus
we do not need a separate prime count or an estimate on the tail interval.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip
open Real Finset Filter

namespace Sample

private def cap (T : ℝ) (P : Finset ℕ) : ℝ :=
  (log T - ∑ q ∈ P, 1 / (q : ℝ)) * T^10

/-- The upper bound on `R` needed for the cutoff. Enlarge the endpoint
by one power of `T` so that the case `c = 0` is included as well. -/
private lemma recip_small (c : ℕ) : ∀ᶠ T : ℝ in atTop,
    exp 1 * (∑ q ∈ pr 0 (T^c), 1 / (q : ℝ)) + 1 ≤ log T := by
  obtain ⟨C, _, hC⟩ := PrEst.reciprocal_up_to
  let b := c + 1
  let K := 2 * (exp 1 * (log (b : ℝ) + C) + 1)
  have he : 0 < 2 * exp 1 := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop K),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (isLittleO_log_id_atTop.bound (inv_pos.mpr he))]
    with T ht hK hl hsmall
  have ht1 : 1 ≤ T := by linarith
  have hl0 := zero_lt_one.trans_le hl
  have hb : 0 < (b : ℝ) := by unfold b; positivity
  have hlog : 2 * exp 1 * log (log T) ≤ log T := by
    rw [← le_div_iff₀' he, ← inv_mul_eq_div]
    simpa only [id_eq, Real.norm_of_nonneg hl0.le,
      Real.norm_of_nonneg (log_nonneg hl)] using hsmall
  have hpow : 2 ≤ T^b := ht.trans (le_self_pow₀ ht1 (Nat.succ_ne_zero _))
  have hrec := (abs_le.mp (hC (T^b) hpow)).2
  rw [log_pow, log_mul hb.ne' hl0.ne'] at hrec
  have hsum : (∑ q ∈ pr 0 (T^c), 1 / (q : ℝ)) ≤ ∑ q ∈ pr 0 (T^b), 1 / (q : ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
    intro q hq
    obtain ⟨hp, hq0, hqx⟩ := mem_pr.mp hq
    exact mem_pr.mpr ⟨hp, hq0, hqx.trans (pow_le_pow_right₀ ht1 (Nat.le_succ _))⟩
  have hu : (∑ q ∈ pr 0 (T^c), 1 / (q : ℝ)) ≤ log b + log (log T) + C := by
    linarith only [hrec, hsum]
  unfold K at hK
  linarith only [hlog, hK, mul_le_mul_of_nonneg_left hu (exp_pos 1).le]

variable {T : ℝ} {P U : Finset ℕ}

/-- Enough slack to lose at most `exp (-T^10)` of the sampling probability. -/
private lemma cap_lower (hR : exp 1 * (∑ q ∈ P, 1 / (q : ℝ)) + 1 ≤ log T) :
    (exp 1 - 1) * (∑ q ∈ P, chance T q) + T^10 ≤ cap T P := by
  have hsum : (∑ q ∈ P, chance T q) ≤ (∑ q ∈ P, 1 / (q : ℝ)) * T^10 := by
    rw [sum_mul]
    refine sum_le_sum fun q _ ↦ ?_
    rw [div_mul_eq_mul_div, one_mul]
    exact min_le_right _ _
  have he := sub_nonneg.mpr (Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1))
  unfold cap
  linarith only [mul_le_mul_of_nonneg_left hsum he,
    mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ T^10)]

/-- Every set below the cutoff passes the Euler product test in `weight`. -/
private lemma cap_charge (hT : 0 < T) (hU : U ⊆ P) (hs : (U.card : ℝ) ≤ cap T P) :
    (∑ q ∈ U, charge T q) ≤ log T := by
  calc
    _ ≤ ∑ q ∈ U, (1 / (q : ℝ) + 1 / T^10) := by
      refine sum_le_sum fun q _ ↦ ?_
      unfold charge
      rcases le_total (q : ℝ) (T^10) with h | h
      · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    _ ≤ (∑ q ∈ P, 1 / (q : ℝ)) + (log T - ∑ q ∈ P, 1 / (q : ℝ)) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ ↦ by positivity))
        ((div_le_iff₀ (pow_pos hT _)).mpr hs)
    _ = _ := by ring

/-- At most `T^11` selected primes, each with logarithm at most `T^2`. -/
private lemma product_mem {c : ℕ} (hT : 1 ≤ T) (hc : (c : ℝ) ≤ T)
    (hU : U ⊆ pr 0 (T^c)) (hs : (U.card : ℝ) ≤ cap T (pr 0 (T^c))) :
    (∏ q ∈ U, q) ∈ seg (exp (T^13)) := by
  have ht := zero_lt_one.trans_le hT
  have hcard : (U.card : ℝ) ≤ T^11 := by
    have hn : 0 ≤ ∑ q ∈ pr 0 (T^c), 1 / (q : ℝ) := sum_nonneg fun _ _ ↦ by positivity
    calc
      _ ≤ cap T (pr 0 (T^c)) := hs
      _ ≤ T * T^10 :=
        mul_le_mul_of_nonneg_right ((sub_le_self _ hn).trans (log_le_self ht.le)) (by positivity)
      _ = T^11 := by ring
  have hp : 0 < ∏ q ∈ U, q := prod_pos fun q hq ↦ (mem_pr.mp (hU hq)).1.pos
  refine mem_seg.mpr ⟨hp, (log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mp ?_⟩
  rw [Nat.cast_prod, Real.log_prod (fun q hq ↦ (mem_pr.mp (hU hq)).2.1.ne')]
  calc
    _ ≤ ∑ _q ∈ U, T^2 := by
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨_, hq0, hqx⟩ := mem_pr.mp (hU hq)
      apply (log_le_log hq0 hqx).trans
      rw [log_pow, sq]
      exact mul_le_mul hc (log_le_self ht.le) (log_nonneg hT) ht.le
    _ ≤ T^11 * T^2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = _ := by ring

/-- The exponential tail beats even the trivial bound `T^(c+a)` on a
single response. -/
private lemma margin {n : ℕ} (ht : 2 < T) (hn : ((n+2 : ℕ) : ℝ) ≤ T) :
    1/T^2 + T^n * exp (-(T^10)) < 1/T := by
  have h1 : 1 ≤ T := by linarith
  have h0 := zero_lt_one.trans_le h1
  have hp : T^(n+2) ≤ exp (T^10) := by
    rw [← log_le_iff_le_exp (pow_pos h0 _), log_pow]
    calc
      _ ≤ T * T := mul_le_mul hn (log_le_self h0.le) (log_nonneg h1) h0.le
      _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h1 (by decide)
  have hl : T^n * exp (-(T^10)) ≤ 1/T^2 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity), one_mul, ← pow_add]
    exact hp
  calc
    _ ≤ 1/T^2 + 1/T^2 := add_le_add le_rfl hl
    _ = 2/T^2 := by ring
    _ < 1/T := by
      rw [div_lt_div_iff₀ (by positivity) h0, one_mul, sq]
      exact mul_lt_mul_of_pos_right ht h0

end Sample

open Sample

/-- Independent prime sampling supplies an admissible family of divisor
weights, with one small index witnessing each qualifying response. -/
theorem sampling : Sampling := by
  intro c a
  filter_upwards [eventually_gt_atTop (2 : ℝ), eventually_ge_atTop (c : ℝ),
    eventually_ge_atTop ((c+a+2 : ℕ) : ℝ), recip_small c] with T ht hc hca hR S hS hsf
  have ht1 : 1 ≤ T := by linarith
  have ht0 := zero_lt_one.trans_le ht1
  refine ⟨weight T, weight_spec ht0 hsf, ?_⟩
  intro F hF hmain
  let P := pr 0 (T^c)
  let Y := fun U : Finset ℕ ↦ ∑ m ∈ S, chosen T U m * F m
  have havg : 1/T^2 + T^(c+a) * exp (-(T^10)) < ∑ U ∈ P.powerset, law P (chance T) U * Y U :=
    (margin ht hca).trans_le (hmain.trans_eq (response_mean ht0 hS hsf F).symm)
  obtain ⟨U, hU, hs, hy⟩ := exists_small (P := P) (Y := Y)
    (A := 1/T^2) (V := T^(c+a)) (D := cap T P) (L := T^10)
    (chance_bounds T) (by positivity) (by positivity)
    (fun U _ ↦ response_upper ht1 hS hF U) (cap_lower hR) havg
  have hu := mem_powerset.mp hU
  refine ⟨∏ q ∈ U, q, product_mem ht1 hc hu hs, ?_⟩
  have hpr : (∏ q ∈ U, q).primeFactors = U :=
    Nat.primeFactors_prod fun q hq ↦ (mem_pr.mp (hu hq)).1
  unfold weight
  rw [hpr, if_pos (cap_charge ht0 hu hs)]
  exact hy

end E970.Zip
