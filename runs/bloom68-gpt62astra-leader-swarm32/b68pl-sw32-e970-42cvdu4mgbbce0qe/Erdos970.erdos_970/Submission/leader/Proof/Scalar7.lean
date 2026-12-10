import Submission.Proof.IntervalBrun18
import Submission.Proof.Sharp7

/-!
# Absolute scalar bounds for the far tail

The totient estimate uses all positive rough naturals, not just squarefree ones.
The volume estimate specializes the local finite Euler-product bound `Sharp7.mertens_up`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Deep7

open Finset Filter

private lemma scalar_log_three : 1 ≤ Real.log (3 : ℝ) :=
  (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le

private lemma scalar_log_nine {W : ℕ} (hW : 9 ≤ W) : 2 ≤ Real.log (W : ℝ) := by
  calc
    2 ≤ Real.log ((3 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num; linarith only [scalar_log_three]
    _ ≤ _ := Real.log_le_log (by norm_num) (by norm_num; exact_mod_cast hW)

/-- A uniform totient ratio on all positive `W`-rough numbers up to a real endpoint.
The size condition controls the number of distinct prime factors, regardless of multiplicity. -/
theorem rough_totient_le_two {W n : ℕ} {R : ℝ} (hW : 9 ≤ W) (hn : 0 < n)
    (hnR : (n : ℝ) ≤ R) (hlog : Real.log R ≤ W)
    (hrough : ∀ p ∈ W.primesLE, ¬ p ∣ n) : (n : ℝ) / n.totient ≤ 2 := by
  have hpf (p : ℕ) (hp : p ∈ n.primeFactors) : W < p := lt_of_not_ge fun hpW ↦
    hrough p (Nat.mem_primesLE.mpr ⟨hpW, Nat.prime_of_mem_primeFactors hp⟩)
      (Nat.dvd_of_mem_primeFactors hp)
  have hpow : W ^ n.primeFactors.card ≤ n :=
    (pow_card_le_prod n.primeFactors id W (fun p hp ↦ (hpf p hp).le)).trans
      (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  have hW1 : 1 ≤ (W : ℝ) := by exact_mod_cast (show 1 ≤ W by omega)
  have hW0 : 0 < (W : ℝ) := zero_lt_one.trans_le hW1
  have hc : (n.primeFactors.card : ℝ) * 2 ≤ W := calc
    _ ≤ (n.primeFactors.card : ℝ) * Real.log W :=
      mul_le_mul_of_nonneg_left (scalar_log_nine hW) (Nat.cast_nonneg _)
    _ = Real.log ((W : ℝ) ^ n.primeFactors.card) := (Real.log_pow ..).symm
    _ ≤ Real.log R := Real.log_le_log (pow_pos hW0 _)
      ((show (W : ℝ) ^ n.primeFactors.card ≤ n by exact_mod_cast hpow).trans hnR)
    _ ≤ _ := hlog
  have hcW : (n.primeFactors.card : ℝ) / W ≤ 1 / 2 := (div_le_iff₀ hW0).mpr (by linarith only [hc])
  have hWi := inv_le_one_of_one_le₀ hW1
  have hvol : (1 / 2 : ℝ) ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := calc
    (1 / 2 : ℝ) ≤ 1 - (n.primeFactors.card : ℝ) / W := by linarith only [hcW]
    _ ≤ (1 - (W : ℝ)⁻¹) ^ n.primeFactors.card := by
      simpa only [mul_neg, ← sub_eq_add_neg, ← div_eq_mul_inv] using
        one_add_mul_le_pow (by linarith only [hWi] : -2 ≤ -(W : ℝ)⁻¹) n.primeFactors.card
    _ ≤ _ := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ ↦ sub_nonneg.mpr hWi) fun p hp ↦
        sub_le_sub_left (inv_anti₀ hW0 (by exact_mod_cast (hpf p hp).le)) 1
  have ht : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)), ht]
  linarith only [mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg (α := ℝ) n)]

/-- Natural endpoint version. -/
theorem rough_totient_le_two_nat {W R n : ℕ} (hW : 9 ≤ W) (hn : 0 < n) (hnR : n ≤ R)
    (hlog : Real.log (R : ℝ) ≤ W) (hrough : ∀ p ∈ W.primesLE, ¬ p ∣ n) :
    (n : ℝ) / n.totient ≤ 2 :=
  rough_totient_le_two hW hn (Nat.cast_le.mpr hnR) hlog hrough

/-- Coarse Mertens lower bound at the exact inclusive sieve cutoff `W = w²`.
There is no endpoint factor to pay: a square is never prime. -/
theorem mertens_lower_sq {w : ℕ} (hw : 3 ≤ w) :
    1 / (3 * Real.exp 48) ≤ Real.log (w : ℝ) * Brun18.vol (w ^ 2).primesLE Brun18.recp := by
  have hL := scalar_log_three.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hw) :
    Real.log 3 ≤ Real.log (w : ℝ))
  have hW : 2 ≤ Real.log ((w ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]; linarith only [hL]
  have hsets : (w ^ 2).primesLE = (w ^ 2).primesBelow := by
    rw [Nat.primesLE, Nat.primesBelow_succ, if_neg (Nat.Prime.not_prime_pow (by decide))]
  have he := Erdos970.Sharp7.mertens_up (w ^ 2) hW
  change (∏ p ∈ (w ^ 2).primesBelow, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹) ≤ _ at he
  let V := Brun18.vol (w ^ 2).primesLE Brun18.recp
  have hV : 0 < V := prod_pos fun p hp ↦ sub_pos.mpr <| inv_lt_one_of_one_lt₀
    (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt : 1 < (p : ℝ))
  have hinv : V⁻¹ ≤ Real.exp 48 * (1 + 2 * Real.log (w : ℝ)) := by
    simpa only [V, Brun18.vol, Brun18.recp, hsets, Real.rpow_neg_one, prod_inv_distrib,
      Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using he
  have h1 := (inv_le_iff_one_le_mul₀ hV).mp (hinv.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hL] : 1 + 2 * Real.log (w : ℝ) ≤ 3 * Real.log w) (Real.exp_pos _).le))
  change 1 / (3 * Real.exp 48) ≤ Real.log (w : ℝ) * V
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h1])

/-- The normalization constant is fixed before `w` is chosen. -/
theorem eventually_mertens_lower_sq : ∃ ν : ℝ, 0 < ν ∧ ∀ᶠ w : ℕ in atTop,
    ν ≤ Real.log (w : ℝ) * Brun18.vol (w ^ 2).primesLE Brun18.recp :=
  ⟨1 / (3 * Real.exp 48), by positivity,
    (eventually_ge_atTop (3 : ℕ)).mono fun _ hw ↦ mertens_lower_sq hw⟩

end Erdos970.Deep7
