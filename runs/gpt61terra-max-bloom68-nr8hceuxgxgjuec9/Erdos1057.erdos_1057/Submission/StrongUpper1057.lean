import Submission.UpperIndep1057
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Unconditional logarithmic savings for Carmichael counting

This file uses Korselt's criterion and the elementary large-prime-factor count
from `UpperIndep1057`, not either admitted assertion in `Spec`.  The small
prime factors are handled by a finite Rankin-weighted subset-product bound.
-/

open Nat Real Filter Set Finset
open scoped Topology BigOperators Asymptotics

namespace Erdos1057StrongUpper

/-- Subsets of primes below `y` whose product is at most `x`. -/
noncomputable def boundedPrimeSubsets (y : ℕ) (x : ℝ) : Finset (Finset ℕ) := by
  classical
  exact (Nat.primesBelow y).powerset.filter
    (fun t ↦ (∏ p ∈ t, (p : ℝ)) ≤ x)

/-- Rankin's inequality for a finite family of squarefree prime products. -/
theorem boundedPrimeSubsets_card_le (y : ℕ) (x s : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    ((boundedPrimeSubsets y x).card : ℝ) ≤
      x ^ s * ∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-s)) := by
  classical
  let F := boundedPrimeSubsets y x
  have hpoint : ∀ t ∈ F, (1 : ℝ) ≤ x ^ s * ∏ p ∈ t, (p : ℝ) ^ (-s) := by
    intro t ht
    have ht' : t ⊆ Nat.primesBelow y ∧ (∏ p ∈ t, (p : ℝ)) ≤ x := by
      simpa [F, boundedPrimeSubsets] using ht
    have hp : ∀ p ∈ t, 0 < (p : ℝ) := by
      intro p hp
      exact_mod_cast (Nat.mem_primesBelow.mp (ht'.1 hp)).2.pos
    have hprod : 0 < ∏ p ∈ t, (p : ℝ) := Finset.prod_pos hp
    have hpow : (∏ p ∈ t, (p : ℝ)) ^ s ≤ x ^ s :=
      Real.rpow_le_rpow hprod.le ht'.2 hs
    have hdiv : (1 : ℝ) ≤ x ^ s / (∏ p ∈ t, (p : ℝ)) ^ s :=
      (one_le_div (Real.rpow_pos_of_pos hprod s)).mpr hpow
    simpa only [Real.finsetProd_rpow t (fun p ↦ (p : ℝ))
      (fun p hpt ↦ (hp p hpt).le) (-s), Real.rpow_neg hprod.le,
      div_eq_mul_inv] using hdiv
  calc
    ((boundedPrimeSubsets y x).card : ℝ) = ∑ t ∈ F, (1 : ℝ) := by simp [F]
    _ ≤ ∑ t ∈ F, x ^ s * ∏ p ∈ t, (p : ℝ) ^ (-s) :=
      Finset.sum_le_sum hpoint
    _ = x ^ s * ∑ t ∈ F, ∏ p ∈ t, (p : ℝ) ^ (-s) := by rw [Finset.mul_sum]
    _ ≤ x ^ s * ∑ t ∈ (Nat.primesBelow y).powerset, ∏ p ∈ t, (p : ℝ) ^ (-s) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx _)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro t ht hnot
        exact Finset.prod_nonneg fun p hp ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _
    _ = x ^ s * ∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-s)) := by
      rw [Finset.prod_one_add]

/-- Splitting into a weighted small-prime part and the verified large-prime part. -/
theorem counting_le_weighted (x : ℝ) (y : ℕ) (s : ℝ)
    (hx : 0 ≤ x) (hy : 2 ≤ y) (hs : 0 ≤ s) :
    Erdos1057.carmichaelCounting x ≤
      x ^ s * ∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-s)) +
        (x + 1) / ((y : ℝ) - 1) := by
  classical
  let S : Set ℕ := {n | IsCarmichael n ∧ (n : ℝ) ≤ x}
  let F := boundedPrimeSubsets y x
  let T : Set ℕ := ((F.image fun t ↦ ∏ p ∈ t, p : Finset ℕ) : Set ℕ)
  let U : Set ℕ := Erdos1057UpperIndep.largePrimeSet ⌈x⌉₊ y
  have hTfin : T.Finite := Finset.finite_toSet _
  have hUfin : U.Finite :=
    (Finset.finite_toSet (Erdos1057UpperIndep.cofactorCandidates ⌈x⌉₊ y)).subset
      (Erdos1057UpperIndep.largePrimeSet_subset_candidates ⌈x⌉₊ y)
  have hsub : S ⊆ T ∪ U := by
    intro n hn
    by_cases hlarge : ∃ p, y ≤ p ∧ p.Prime ∧ p ∣ n
    · apply Or.inr
      have hnceil : n ≤ ⌈x⌉₊ := by
        exact_mod_cast hn.2.trans (Nat.le_ceil x)
      exact ⟨hn.1, hnceil, hlarge⟩
    · apply Or.inl
      have hsq : Squarefree n :=
        ((Erdos1057Audit.carmichael_iff_korselt n).mp hn.1).2.2.1
      have hp : n.primeFactors ⊆ Nat.primesBelow y := by
        intro p hp
        obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
        apply Nat.mem_primesBelow.mpr
        refine ⟨?_, hpp⟩
        by_contra hpy
        exact hlarge ⟨p, Nat.le_of_not_gt hpy, hpp, hpn⟩
      have hprod : (∏ p ∈ n.primeFactors, p) = n :=
        Nat.prod_primeFactors_of_squarefree hsq
      have hprodR : (∏ p ∈ n.primeFactors, (p : ℝ)) = (n : ℝ) := by
        rw [← Nat.cast_prod, hprod]
      have hF : n.primeFactors ∈ F := by
        change n.primeFactors ∈ boundedPrimeSubsets y x
        simp only [boundedPrimeSubsets, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hp, hprodR ▸ hn.2⟩
      change n ∈ F.image _
      exact Finset.mem_image.mpr ⟨n.primeFactors, hF, hprod⟩
  have hbound : S.ncard ≤ T.ncard + U.ncard :=
    (Set.ncard_le_ncard hsub (hTfin.union hUfin)).trans (Set.ncard_union_le T U)
  have hT : (T.ncard : ℝ) ≤ x ^ s * ∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-s)) := by
    have ht : T.ncard ≤ F.card := by
      change (((F.image fun t ↦ ∏ p ∈ t, p : Finset ℕ) : Finset ℕ) : Set ℕ).ncard ≤ F.card
      rw [Set.ncard_coe_finset]
      exact Finset.card_image_le
    have ht' : (T.ncard : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast ht
    exact ht'.trans (boundedPrimeSubsets_card_le y x s hx hs)
  have hden : 0 ≤ (y : ℝ) - 1 := by
    have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
    linarith
  have hU : (U.ncard : ℝ) ≤ (x + 1) / ((y : ℝ) - 1) := by
    calc
      (U.ncard : ℝ) ≤ (⌈x⌉₊ : ℝ) / ((y : ℝ) - 1) :=
        Erdos1057UpperIndep.largePrimeSet_ncard_le ⌈x⌉₊ y hy
      _ ≤ (x + 1) / ((y : ℝ) - 1) :=
        div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hx).le hden
  change (S.ncard : ℝ) ≤ _
  have hb : (S.ncard : ℝ) ≤ (T.ncard : ℝ) + (U.ncard : ℝ) := by exact_mod_cast hbound
  exact hb.trans (add_le_add hT hU)

/-- A finite constant controlling a p-series with exponent `1 + d`. -/
noncomputable def rankinConstant (d : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ (-(1 + d))

theorem rankinConstant_nonneg (d : ℝ) : 0 ≤ rankinConstant d := by
  unfold rankinConstant
  exact tsum_nonneg (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Bounding the weighted prime sum by a convergent p-series. -/
theorem weighted_prime_sum_le (y : ℕ) (d : ℝ) (hd : 0 < d) :
    (∑ p ∈ Nat.primesBelow y, (p : ℝ) ^ (-(1 - d))) ≤
      rankinConstant d * (y : ℝ) ^ (2 * d) := by
  have hsum : (∑ p ∈ Nat.primesBelow y, (p : ℝ) ^ (-(1 + d))) ≤
      rankinConstant d := by
    unfold rankinConstant
    apply Summable.sum_le_tsum _ (fun n hn ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact Real.summable_nat_rpow.mpr (by linarith)
  calc
    (∑ p ∈ Nat.primesBelow y, (p : ℝ) ^ (-(1 - d))) ≤
        ∑ p ∈ Nat.primesBelow y, (y : ℝ) ^ (2 * d) * (p : ℝ) ^ (-(1 + d)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := Nat.mem_primesBelow.mp hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp'.2.pos
      have hpy : (p : ℝ) ≤ y := by exact_mod_cast hp'.1.le
      calc
        (p : ℝ) ^ (-(1 - d)) = (p : ℝ) ^ ((2 * d) + (-(1 + d))) := by congr 1; ring
        _ = (p : ℝ) ^ (2 * d) * (p : ℝ) ^ (-(1 + d)) :=
          Real.rpow_add hp0 _ _
        _ ≤ (y : ℝ) ^ (2 * d) * (p : ℝ) ^ (-(1 + d)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg p) _)
          exact Real.rpow_le_rpow hp0.le hpy (by positivity)
    _ = (y : ℝ) ^ (2 * d) * ∑ p ∈ Nat.primesBelow y, (p : ℝ) ^ (-(1 + d)) := by
      rw [Finset.mul_sum]
    _ ≤ (y : ℝ) ^ (2 * d) * rankinConstant d :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg y) _)
    _ = rankinConstant d * (y : ℝ) ^ (2 * d) := by ring

/-- A crude but useful finite Euler-product estimate; no prime-counting theorem is needed. -/
theorem weighted_euler_product_le (y : ℕ) (d : ℝ) (hd : 0 < d) :
    (∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-(1 - d)))) ≤
      Real.exp (rankinConstant d * (y : ℝ) ^ (2 * d)) := by
  calc
    (∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-(1 - d)))) ≤
        Real.exp (∑ p ∈ Nat.primesBelow y, (p : ℝ) ^ (-(1 - d))) :=
      Real.prod_one_add_le_exp_sum _ (fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _)
    _ ≤ Real.exp (rankinConstant d * (y : ℝ) ^ (2 * d)) :=
      Real.exp_le_exp.mpr (weighted_prime_sum_le y d hd)

/-- Uniform weighted version of the elementary split, for all real `x ≥ 0`. -/
theorem counting_le_rankin (x : ℝ) (y : ℕ) (d : ℝ)
    (hx : 0 ≤ x) (hy : 2 ≤ y) (hd : 0 < d) (hd1 : d ≤ 1) :
    Erdos1057.carmichaelCounting x ≤
      x ^ (1 - d) * Real.exp (rankinConstant d * (y : ℝ) ^ (2 * d)) +
        (x + 1) / ((y : ℝ) - 1) := by
  apply (counting_le_weighted x y (1 - d) hx hy (by linarith)).trans
  exact add_le_add
    (mul_le_mul_of_nonneg_left (weighted_euler_product_le y d hd)
      (Real.rpow_nonneg hx _)) le_rfl

/-- Any fixed multiple of `√t` is eventually at most `(d/2)t`. -/
theorem eventually_rankinConstant_mul_sqrt_le (d : ℝ) (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, rankinConstant d * Real.sqrt t ≤ (d / 2) * t := by
  let B : ℝ := rankinConstant d
  have hB : 0 ≤ B := rankinConstant_nonneg d
  have hq : 0 ≤ 2 * B / d := by positivity
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop ((2 * B / d) ^ 2)] with t ht0 htlarge
  have hroot : 2 * B / d ≤ Real.sqrt t := (Real.le_sqrt hq ht0).mpr htlarge
  have hcancel : (d / 2) * (2 * B / d) = B := by field_simp
  have hcoeff : B ≤ (d / 2) * Real.sqrt t := by
    have h := mul_le_mul_of_nonneg_left hroot (show 0 ≤ d / 2 by positivity)
    rwa [hcancel] at h
  change B * Real.sqrt t ≤ (d / 2) * t
  calc
    B * Real.sqrt t ≤ ((d / 2) * Real.sqrt t) * Real.sqrt t :=
      mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg t)
    _ = (d / 2) * t := by rw [mul_assoc, ← pow_two, Real.sq_sqrt ht0]

/-- For each positive integer `m`, a power-saving remainder plus `4x/(log x)^m`.
The power saving is explicit and depends only on `m`. -/
theorem eventually_counting_le_rpow_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ x : ℝ in atTop,
      Erdos1057.carmichaelCounting x ≤
        x ^ (1 - 1 / (8 * (m : ℝ))) + 4 * x / (Real.log x) ^ m := by
  let d : ℝ := 1 / (4 * (m : ℝ))
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]
    apply (div_le_one₀ (by positivity : 0 < 4 * (m : ℝ))).mpr
    linarith
  have hdm : (m : ℝ) * (2 * d) = (1 / 2 : ℝ) := by
    dsimp [d]
    field_simp [hm0]
    ring
  have hdhalf : d / 2 = 1 / (8 * (m : ℝ)) := by
    dsimp [d]
    field_simp [hm0]
    ring
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 4,
    Real.tendsto_log_atTop.eventually (eventually_rankinConstant_mul_sqrt_le d hd)]
    with x hx hlog hroot
  have hxpos : 0 < x := by linarith
  have hL0 : 0 ≤ Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hLpow4 : 4 ≤ (Real.log x) ^ m :=
    hlog.trans (le_self_pow₀ hL1 (by omega))
  have hLpowpos : 0 < (Real.log x) ^ m := by linarith
  let y : ℕ := ⌊(Real.log x) ^ m⌋₊
  have hy : 2 ≤ y := by
    dsimp [y]
    apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    linarith
  have hyupper : (y : ℝ) ≤ (Real.log x) ^ m :=
    Nat.floor_le (le_of_lt hLpowpos)
  have hden : (Real.log x) ^ m / 2 ≤ (y : ℝ) - 1 := by
    have hf : (Real.log x) ^ m < (y : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hY : (y : ℝ) ^ (2 * d) ≤ Real.sqrt (Real.log x) := by
    calc
      (y : ℝ) ^ (2 * d) ≤ ((Real.log x) ^ m) ^ (2 * d) :=
        Real.rpow_le_rpow (Nat.cast_nonneg y) hyupper (by positivity)
      _ = Real.sqrt (Real.log x) := by
        rw [← Real.rpow_natCast (Real.log x) m, ← Real.rpow_mul hL0, hdm,
          ← Real.sqrt_eq_rpow]
  have hexponent : rankinConstant d * (y : ℝ) ^ (2 * d) ≤ (d / 2) * Real.log x :=
    (mul_le_mul_of_nonneg_left hY (rankinConstant_nonneg d)).trans hroot
  have hexp : Real.exp (rankinConstant d * (y : ℝ) ^ (2 * d)) ≤ x ^ (d / 2) := by
    rw [Real.rpow_def_of_pos hxpos]
    apply Real.exp_le_exp.mpr
    simpa only [mul_comm] using hexponent
  have hsmall : x ^ (1 - d) * Real.exp (rankinConstant d * (y : ℝ) ^ (2 * d)) ≤
      x ^ (1 - d / 2) := by
    calc
      _ ≤ x ^ (1 - d) * x ^ (d / 2) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hxpos.le _)
      _ = x ^ ((1 - d) + (d / 2)) := (Real.rpow_add hxpos _ _).symm
      _ = x ^ (1 - d / 2) := by congr 1; ring
  have hlarge : (x + 1) / ((y : ℝ) - 1) ≤ 4 * x / (Real.log x) ^ m := by
    calc
      (x + 1) / ((y : ℝ) - 1) ≤ (2 * x) / ((Real.log x) ^ m / 2) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hden
      _ = 4 * x / (Real.log x) ^ m := by field_simp; ring
  have h := counting_le_rankin x y d (by linarith) hy hd hd1
  exact h.trans (add_le_add (by simpa only [hdhalf] using hsmall) hlarge)

/-- Every fixed power of `log x` is negligible compared to a positive power of `x`. -/
theorem tendsto_log_pow_div_rpow (k : ℕ) (e : ℝ) (he : 0 < e) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x ^ e) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) he).tendsto_div_nhds_zero
  simpa only [Real.rpow_natCast] using h

/-- All fixed logarithmic powers are saved unconditionally. -/
theorem counting_mul_log_pow_div_self_tendsto_zero (k : ℕ) :
    Tendsto (fun x : ℝ ↦ Erdos1057.carmichaelCounting x * (Real.log x) ^ k / x)
      atTop (𝓝 0) := by
  let e : ℝ := 1 / (8 * ((k + 1 : ℕ) : ℝ))
  have he : 0 < e := by dsimp [e]; positivity
  have h1 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x ^ e) atTop (𝓝 0) :=
    tendsto_log_pow_div_rpow k e he
  have h2 : Tendsto (fun x : ℝ ↦ 4 / Real.log x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
      (Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (4 : ℝ))
  apply squeeze_zero' _ _ (by simpa using h1.add h2)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_nonneg
      (mul_nonneg (Erdos1057Audit.counting_nonneg x)
        (pow_nonneg (Real.log_pos hx).le k)) (by linarith)
  · filter_upwards [eventually_counting_le_rpow_add_log (k + 1) (by omega),
      eventually_gt_atTop (1 : ℝ)] with x hbound hx
    have hxpos : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos hx
    have hpow : 0 < x ^ e := Real.rpow_pos_of_pos hxpos e
    have hbound' : Erdos1057.carmichaelCounting x ≤
        x ^ (1 - e) + 4 * x / (Real.log x) ^ (k + 1) := by
      simpa only [e] using hbound
    have hmono := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbound' (pow_nonneg hlog.le k)) hxpos.le
    have hpow_eq : x ^ (1 - e) = x / x ^ e := by
      rw [Real.rpow_sub hxpos, Real.rpow_one]
    calc
      Erdos1057.carmichaelCounting x * (Real.log x) ^ k / x ≤
          (x ^ (1 - e) + 4 * x / (Real.log x) ^ (k + 1)) * (Real.log x) ^ k / x := hmono
      _ = (Real.log x) ^ k / x ^ e + 4 / Real.log x := by
        rw [hpow_eq, pow_succ]
        field_simp [ne_of_gt hxpos, ne_of_gt hlog, ne_of_gt hpow]

/-- The logarithmic saving holds for every fixed real exponent, not just natural ones. -/
theorem counting_mul_log_rpow_div_self_tendsto_zero (r : ℝ) :
    Tendsto (fun x : ℝ ↦ Erdos1057.carmichaelCounting x * (Real.log x) ^ r / x)
      atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt r
  apply squeeze_zero' _ _ (counting_mul_log_pow_div_self_tendsto_zero k)
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with x hlog hx
    exact div_nonneg (mul_nonneg (Erdos1057Audit.counting_nonneg x)
      (Real.rpow_nonneg (by linarith) _)) hx.le
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with x hlog hx
    apply div_le_div_of_nonneg_right _ hx.le
    apply mul_le_mul_of_nonneg_left _ (Erdos1057Audit.counting_nonneg x)
    calc
      (Real.log x) ^ r ≤ (Real.log x) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog hk.le
      _ = (Real.log x) ^ k := Real.rpow_natCast _ _

/-- A single-term explicit `O(x / (log x)^m)` bound, for every natural `m`.
The threshold may depend on `m`, but the displayed constant `5` does not. -/
theorem eventually_counting_le_five_mul_div_log_pow (m : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      Erdos1057.carmichaelCounting x ≤ 5 * x / (Real.log x) ^ m := by
  by_cases hm : m = 0
  · subst m
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have h := Erdos1057Audit.counting_le x hx
    simpa only [pow_zero, div_one] using (show Erdos1057.carmichaelCounting x ≤ 5 * x by linarith)
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    let e : ℝ := 1 / (8 * (m : ℝ))
    have he : 0 < e := by
      dsimp [e]
      have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      positivity
    have hratio : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ m / x ^ e < 1 :=
      (tendsto_log_pow_div_rpow m e he).eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [eventually_counting_le_rpow_add_log m hm1, hratio,
      eventually_gt_atTop (1 : ℝ)] with x hbound hratio hx
    have hxpos : 0 < x := by linarith
    have hlogpow : 0 < (Real.log x) ^ m := pow_pos (Real.log_pos hx) m
    have hpowpos : 0 < x ^ e := Real.rpow_pos_of_pos hxpos e
    have hpows : (Real.log x) ^ m ≤ x ^ e := ((div_lt_one hpowpos).mp hratio).le
    have hsmall : x ^ (1 - e) ≤ x / (Real.log x) ^ m := by
      rw [Real.rpow_sub hxpos, Real.rpow_one]
      exact div_le_div_of_nonneg_left hxpos.le hlogpow hpows
    calc
      Erdos1057.carmichaelCounting x ≤
          x ^ (1 - e) + 4 * x / (Real.log x) ^ m := by simpa only [e] using hbound
      _ ≤ x / (Real.log x) ^ m + 4 * x / (Real.log x) ^ m :=
        add_le_add hsmall le_rfl
      _ = 5 * x / (Real.log x) ^ m := by ring

/-- The requested `k = 1` special case, stated without a redundant first power. -/
theorem counting_mul_log_div_self_tendsto_zero :
    Tendsto (fun x : ℝ ↦ Erdos1057.carmichaelCounting x * Real.log x / x)
      atTop (𝓝 0) := by
  simpa only [pow_one] using counting_mul_log_pow_div_self_tendsto_zero 1

-- These checks ensure that the proofs do not depend on the admissions in `Spec`.
#print axioms boundedPrimeSubsets_card_le
#print axioms counting_le_weighted
#print axioms weighted_prime_sum_le
#print axioms weighted_euler_product_le
#print axioms counting_le_rankin
#print axioms eventually_counting_le_rpow_add_log
#print axioms counting_mul_log_pow_div_self_tendsto_zero
#print axioms counting_mul_log_rpow_div_self_tendsto_zero
#print axioms eventually_counting_le_five_mul_div_log_pow
#print axioms counting_mul_log_div_self_tendsto_zero

end Erdos1057StrongUpper
