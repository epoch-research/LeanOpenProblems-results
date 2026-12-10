import Submission.Proof.Deep7
import Submission.Proof.SiftAP30

/-!
# Cumulative counts of rough nonunits

For `N ≤ W` the count is zero. For `N > W` sieve only up to a cutoff `b`
with `b^256 ≤ W`, so the sieve applies even at `N = W + 1`. The harmonic
sum up to `b` bounds the inverse Euler product below by `log (b + 1)`.
This choice of logarithm pairs with the strict upper bound on the integer root.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Deep7

open Finset Filter

private noncomputable def reciprocal : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_comm]

/-- The full-prime sieve volume, with no asymptotic input. -/
theorem rough_volume_le {b : ℕ} (hb : 0 < b) :
    (∏ p ∈ b.primesLE, (1 - 1 / (p : ℝ))) ≤ 1 / Real.log ((b + 1 : ℕ) : ℝ) := by
  classical
  let A := Icc 1 b
  let e : {n // n ∈ A} ↪ (b + 1).smoothNumbers :=
    ⟨fun n ↦ ⟨n.val, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.property).1
        (Nat.lt_succ_of_le (mem_Icc.mp n.property).2)⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : (b + 1).smoothNumbers ↦ x.val) h)⟩
  have h := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := reciprocal) (N := b + 1) fun {p} hp ↦ by
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hs := h.1.of_norm.sum_le_tsum (A.attach.map e)
    (fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg (n : ℕ)))
  rw [h.2.tsum_eq, sum_map] at hs
  have hsum : ∑ n ∈ A, (n : ℝ)⁻¹ ≤ ∏ p ∈ b.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [← sum_attach A (fun n ↦ (n : ℝ)⁻¹)]
    exact hs
  have hlog := (log_add_one_le_harmonic b).trans (show (_root_.harmonic b : ℝ) ≤ _ from by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hsum)
  rw [prod_inv_distrib] at hlog
  have hpos : 0 < Real.log ((b + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.succ_lt_succ hb)
  simpa only [one_div, inv_inv] using inv_anti₀ hpos hlog

/-- Finite version: a single sieve depth gives a bound for every natural endpoint. -/
theorem cumulative_rough_of_depth {W b : ℕ} {S : Set ℕ} (hb : 2 ≤ b) (hdepth : b ^ 256 ≤ W)
    (hS : S ⊆ {n : ℕ | ∀ p ∈ W.primesLE, ¬ p ∣ n}) :
    Cumulative S (4 / Real.log ((b + 1 : ℕ) : ℝ)) := by
  classical
  have hpos : 0 < Real.log ((b + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast
    (show 1 < b + 1 by omega))
  intro N
  by_cases hN : N ≤ W
  · have hempty : (Ioc 1 N).filter (· ∈ S) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hin, hs⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnN⟩ := mem_Ioc.mp hin
      exact hS hs n.minFac (Nat.mem_primesLE.mpr
        ⟨((Nat.minFac_le (by omega)).trans hnN).trans hN, Nat.minFac_prime hn1.ne'⟩)
        (Nat.minFac_dvd n)
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  · have hWN : W < N := lt_of_not_ge hN
    have hbW : b ≤ W := (Nat.le_self_pow (by decide : 256 ≠ 0) b).trans hdepth
    have hsub : (Ioc 1 N).filter (· ∈ S) ⊆ SiftAP30.apAvoid 0 N 1 0 b.primesLE := by
      intro n hn
      obtain ⟨hin, hs⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnN⟩ := mem_Ioc.mp hin
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by simpa using hnN⟩,
        Subsingleton.elim _ _, fun p hp ↦ hS hs p (Nat.primesLE_mono hbW hp)⟩
    have hu := SiftAP30.upper_four (x := 0) (h := N) (q := 1) (b := b) 0 b.primesLE
      Nat.zero_lt_one (by omega) hb (fun p hp ↦ ⟨Nat.prime_of_mem_primesLE hp,
        (Nat.prime_of_mem_primesLE hp).not_dvd_one, Nat.le_of_mem_primesLE hp⟩)
      (by simpa only [Nat.div_one] using hdepth.trans hWN.le)
    calc
      _ ≤ ((SiftAP30.apAvoid 0 N 1 0 b.primesLE).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ 4 * (N : ℝ) * ∏ p ∈ b.primesLE, (1 - 1 / (p : ℝ)) := by
        simpa only [Nat.cast_one, div_one] using hu
      _ ≤ 4 * (N : ℝ) * (1 / Real.log ((b + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (rough_volume_le (by omega)) (by positivity)
      _ = _ := by ring

/-- Explicit rough count at the squared cutoff. The threshold is independent of `N`. -/
theorem cumulative_rough_sq {w : ℕ} (hw : 2 ^ 128 ≤ w) :
    Cumulative {n : ℕ | ∀ p ∈ (w ^ 2).primesLE, ¬ p ∣ n} (512 / Real.log (w : ℝ)) := by
  let b := Nat.nthRoot 256 (w ^ 2)
  have hb : 2 ≤ b := (Nat.le_nthRoot_iff (by decide : 256 ≠ 0)).mpr (calc
    (2 : ℕ) ^ 256 = ((2 : ℕ) ^ 128) ^ 2 := by rw [← pow_mul]
    _ ≤ w ^ 2 := Nat.pow_le_pow_left hw 2)
  have hdepth : b ^ 256 ≤ w ^ 2 := Nat.pow_nthRoot_le (.inl (by decide))
  have hnext : w ^ 2 < (b + 1) ^ 256 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have hw1 : 1 < w := (by decide : 1 < (2 : ℕ) ^ 128).trans_le hw
  have hwR : 1 < (w : ℝ) := by exact_mod_cast hw1
  have hbR : 1 < ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < b + 1 by omega)
  have hlog := Real.log_le_log (pow_pos (zero_lt_one.trans hwR) 2)
    (show (w : ℝ) ^ 2 ≤ ((b + 1 : ℕ) : ℝ) ^ 256 by exact_mod_cast hnext.le)
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  have hcoef : 4 / Real.log ((b + 1 : ℕ) : ℝ) ≤ 512 / Real.log (w : ℝ) := by
    apply (div_le_div_iff₀ (Real.log_pos hbR) (Real.log_pos hwR)).mpr
    linarith only [hlog]
  intro N
  exact (cumulative_rough_of_depth hb hdepth Set.Subset.rfl N).trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg N))

/-- An absolute cumulative coefficient, for all rough naturals, eventually in natural `w`. -/
theorem eventually_cumulative_rough :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ w : ℕ in atTop,
      Cumulative {n : ℕ | ∀ p ∈ (w ^ 2).primesLE, ¬ p ∣ n} (D / Real.log (w : ℝ)) :=
  ⟨512, by norm_num, (eventually_ge_atTop (2 ^ 128 : ℕ)).mono fun _ hw ↦ cumulative_rough_sq hw⟩

end Erdos970.Deep7
