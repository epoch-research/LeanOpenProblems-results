import Submission.PartialDivisor

/-! The divisor bound alone cannot settle the proposed polylogarithmic estimate. -/

open Finset Filter Asymptotics

namespace Erdos829

lemma nth_prime_le_pow_two (m : ℕ) : Nat.nth Nat.Prime m ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ m ih =>
    obtain ⟨p, hp, hlt, hbound⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime m) (Nat.prime_nth_prime m).ne_zero
    have hnext : Nat.nth Nat.Prime (m + 1) ≤ p := by
      by_contra h
      have := Nat.le_nth_of_lt_nth_succ (not_le.mp h) hp
      omega
    calc
      Nat.nth Nat.Prime (m + 1) ≤ p := hnext
      _ ≤ 2 * Nat.nth Nat.Prime m := hbound
      _ ≤ 2 * 2 ^ (m + 1) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (m.succ + 1) := by simp [pow_succ, Nat.mul_comm, Nat.add_assoc]

noncomputable def primorialNth (m : ℕ) : ℕ := primorial (Nat.nth Nat.Prime m)

lemma primecount_nth (m : ℕ) : (Nat.primesLE (Nat.nth Nat.Prime m)).card = m + 1 := by
  rw [Nat.primesLE_card_eq_primeCounting]
  exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime m

lemma primorialNth_bound (m : ℕ) : primorialNth m ≤ 2 ^ ((m + 1) ^ 2) := by
  unfold primorialNth
  rw [primorial_eq_prod_primesLE]
  calc
    _ ≤ (2 ^ (m + 1)) ^ (Nat.primesLE (Nat.nth Nat.Prime m)).card := by
      apply Finset.prod_le_pow_card
      intro p hp
      have hp' := Nat.le_of_mem_primesLE hp
      exact hp'.trans (nth_prime_le_pow_two m)
    _ = 2 ^ ((m + 1) ^ 2) := by
      rw [primecount_nth, ← pow_mul]
      congr 1
      ring

lemma primorialNth_divisors (m : ℕ) : (primorialNth m).divisors.card = 2 ^ (m + 1) := by
  unfold primorialNth
  rw [Nat.card_divisors (primorial_ne_zero _), primeFactors_primorial]
  calc
    _ = ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime m), (2 : ℕ) := by
      apply Finset.prod_congr rfl
      intro p hp
      have pp : p.Prime := Nat.prime_of_mem_primesLE hp
      have dp : p ∣ primorial (Nat.nth Nat.Prime m) :=
        pp.dvd_primorial_iff.mpr (Nat.le_of_mem_primesLE hp)
      rw [Nat.factorization_eq_one_of_squarefree (squarefree_primorial _) pp dp]
    _ = 2 ^ (m + 1) := by rw [Finset.prod_const, primecount_nth]

lemma primorialNth_tendsto : Tendsto primorialNth atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards with m
  exact (Nat.le_add_right m 2).trans ((Nat.add_two_le_nth_prime m).trans le_primorial_self)

lemma primorialNth_log_bound (m : ℕ) :
    Real.log (primorialNth m) ≤ ((m : ℝ) + 1) ^ 2 := by
  have hpos : (0 : ℝ) < (primorialNth m : ℝ) := by
    exact_mod_cast (primorial_pos (Nat.nth Nat.Prime m))
  have hle : (primorialNth m : ℝ) ≤ (2 : ℝ) ^ ((m + 1) ^ 2) := by
    exact_mod_cast primorialNth_bound m
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hcast : (((m + 1) ^ 2 : ℕ) : ℝ) = ((m : ℝ) + 1) ^ 2 := by push_cast; ring
  rw [hcast] at hlog
  have hsq : 0 ≤ ((m : ℝ) + 1) ^ 2 := by positivity
  exact hlog.trans (by nlinarith [mul_le_mul_of_nonneg_left hlog2 hsq])

lemma log_primorialNth_power_bound (m C : ℕ) :
    Real.log (primorialNth m) ^ C ≤ ((m : ℝ) + 1) ^ (2 * C) := by
  calc
    Real.log (primorialNth m) ^ C ≤ (((m : ℝ) + 1) ^ 2) ^ C :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg _) (primorialNth_log_bound m) _
    _ = ((m : ℝ) + 1) ^ (2 * C) := by rw [← pow_mul]

lemma log_primorialNth_power_bigO (C : ℕ) :
    (fun m : ℕ => Real.log (primorialNth m) ^ C) =O[atTop]
      (fun m : ℕ => ((m : ℝ) + 1) ^ (2 * C)) := by
  apply IsBigO.of_norm_le
  intro m
  rw [Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _)]
  exact log_primorialNth_power_bound m C

/-- The divisor-count function itself exceeds every fixed logarithmic power.
Thus the bound `sumRep cubes n ≤ 2 * n.divisors.card` is insufficient by itself. -/
theorem divisor_count_not_polylog :
    ¬ ∃ C : ℕ, (fun n : ℕ => (n.divisors.card : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ C) := by
  rintro ⟨C, h⟩
  have hseq : (fun m : ℕ => (2 : ℝ) ^ (m + 1)) =O[atTop]
      (fun m : ℕ => Real.log (primorialNth m) ^ C) := by
    simpa only [Function.comp_def, primorialNth_divisors, Nat.cast_pow, Nat.cast_ofNat]
      using h.comp_tendsto primorialNth_tendsto
  have hbig := hseq.trans (log_primorialNth_power_bigO C)
  have hsucc : Tendsto (fun m : ℕ => m + 1) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ tendsto_id
    exact Filter.Eventually.of_forall (fun m => Nat.le_add_right m 1)
  have hsmall : (fun m : ℕ => ((m : ℝ) + 1) ^ (2 * C)) =o[atTop]
      (fun m : ℕ => (2 : ℝ) ^ (m + 1)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (2 * C) (r := 2) (by norm_num)).comp_tendsto hsucc
  have hne : ∃ᶠ m : ℕ in atTop, ((m : ℝ) + 1) ^ (2 * C) ≠ 0 := by
    apply Filter.Eventually.frequently
    exact Filter.Eventually.of_forall (fun m => (pow_pos (by positivity) _).ne')
  exact (hsmall.not_isBigO hne) hbig

end Erdos829
