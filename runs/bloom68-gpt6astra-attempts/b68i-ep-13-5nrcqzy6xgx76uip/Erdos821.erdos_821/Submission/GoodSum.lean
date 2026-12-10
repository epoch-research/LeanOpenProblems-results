import Submission.ConverseDefs

/-!
# A bounded good-prime sum from failure of smooth-prime supply

Failure of supply gives a polynomial counting bound for every finite set of
smooth good primes. We apply it on shells with endpoints `2 ^ (2 * r * j)`;
the weighted shell bounds form a geometric progression of ratio `1 / 2`.
-/

namespace Erdos821Converse

open Erdos821Upper
open scoped BigOperators

/-- Enlarging the cutoff absorbs the exceptional small cutoffs. The strict
bound for odd primes also leaves room for the prime `2`. -/
private theorem good_card_bound_of_not_supply
    (h : ¬ Erdos821Reduction.SmoothPrimeSupply) :
    ∃ r : ℕ, 5 ≤ r ∧ ∃ K : ℕ,
      ∀ B : ℕ, 1 ≤ B → ∀ T : Finset ℕ,
        (∀ p ∈ T, Nat.Prime p ∧ SmoothPred r p ∧ p ≤ B ^ r) →
        T.card ≤ K * B ^ (r - 1) := by
  classical
  unfold Erdos821Reduction.SmoothPrimeSupply at h
  push Not at h
  obtain ⟨r, hr, N, hN⟩ := h
  refine ⟨r, hr, (N + 2) ^ (r - 1), ?_⟩
  intro B hB T hT
  let P := T.filter (fun p => 3 ≤ p)
  have hBB : B ≤ (N + 2) * B := Nat.le_mul_of_pos_left B (by omega)
  have hNB : N ≤ (N + 2) * B :=
    (show N ≤ N + 2 by omega).trans (Nat.le_mul_of_pos_right (N + 2) (by omega))
  have hcard : P.card < ((N + 2) * B) ^ (r - 1) := by
    apply hN ((N + 2) * B) hNB P
    · intro p hp
      obtain ⟨hpT, hp3⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpprime, _, hpB⟩ := hT p hpT
      exact ⟨hpprime, hp3, hpB.trans (Nat.pow_le_pow_left hBB r)⟩
    · intro p hp q hq hqp
      have hpT := (Finset.mem_filter.mp hp).1
      have hqpow : q ^ r ≤ B ^ r := ((hT p hpT).2.1 q hq hqp).trans (hT p hpT).2.2
      exact ((Nat.pow_le_pow_iff_left (by omega : r ≠ 0)).mp hqpow).trans hBB
  have hsub : T ⊆ insert 2 P := by
    intro p hp
    by_cases hp2 : p = 2
    · simp [hp2]
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨hp, ?_⟩
      have := (hT p hp).1.two_le
      omega
  calc
    T.card ≤ (insert 2 P).card := Finset.card_le_card hsub
    _ ≤ P.card + 1 := Finset.card_insert_le _ _
    _ ≤ ((N + 2) * B) ^ (r - 1) := Nat.succ_le_of_lt hcard
    _ = (N + 2) ^ (r - 1) * B ^ (r - 1) := mul_pow _ _ _

/-- The exponent was chosen so that doubling the logarithmic shell width
makes the geometric ratio exactly `1 / 2`. -/
private theorem shell_factor (r k : ℕ) (hr : 1 ≤ r) :
    (2 : ℝ) ^ (2 * (k + 1) * (r - 1)) *
        ((2 : ℝ) ^ (2 * r * k)) ^ (-exponent r) =
      (2 : ℝ) ^ (2 * (r - 1)) * (1 / 2 : ℝ) ^ k := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have he : ((2 * (k + 1) * (r - 1) : ℕ) : ℝ) +
      ((2 * r * k : ℕ) : ℝ) * (-exponent r) =
      ((2 * (r - 1) : ℕ) : ℝ) + (-1 : ℝ) * (k : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hr, Nat.cast_ofNat, Nat.cast_one,
      exponent]
    field_simp
    ring
  rw [← Real.rpow_natCast (2 : ℝ) (2 * (k + 1) * (r - 1)),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), he,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg_one]
  norm_num

/-- The counting bound times the maximal weight on a shell. -/
private theorem good_shell_bound {r K k : ℕ} (hr : 1 ≤ r)
    (hcount : ∀ B : ℕ, 1 ≤ B → ∀ T : Finset ℕ,
      (∀ p ∈ T, Nat.Prime p ∧ SmoothPred r p ∧ p ≤ B ^ r) →
      T.card ≤ K * B ^ (r - 1))
    (T : Finset ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ SmoothPred r p ∧ p ≤ 2 ^ (2 * r * (k + 1)))
    (hlower : ∀ p ∈ T, 2 ^ (2 * r * k) < p) :
    (∑ p ∈ T, weight r p) ≤
      (K : ℝ) * (2 : ℝ) ^ (2 * (r - 1)) * (1 / 2 : ℝ) ^ k := by
  have hcard : T.card ≤ K * 2 ^ (2 * (k + 1) * (r - 1)) := by
    have hc := hcount (2 ^ (2 * (k + 1))) Nat.one_le_two_pow T (by
      intro p hp
      refine ⟨(hT p hp).1, (hT p hp).2.1, ?_⟩
      simpa only [← pow_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        using (hT p hp).2.2)
    simpa only [← pow_mul] using hc
  have hw : ∀ p ∈ T, weight r p ≤ ((2 : ℝ) ^ (2 * r * k)) ^ (-exponent r) := by
    intro p hp
    apply Real.rpow_le_rpow_of_nonpos
    · positivity
    · exact_mod_cast (show 2 ^ (2 * r * k) ≤ p - 1 by have := hlower p hp; omega)
    · have := exponent_pos hr
      linarith
  calc
    (∑ p ∈ T, weight r p) ≤
        (T.card : ℝ) * ((2 : ℝ) ^ (2 * r * k)) ^ (-exponent r) := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul T (weight r) _ hw
    _ ≤ ((K : ℝ) * (2 : ℝ) ^ (2 * (k + 1) * (r - 1))) *
        ((2 : ℝ) ^ (2 * r * k)) ^ (-exponent r) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hcard
      · positivity
    _ = (K : ℝ) * (2 : ℝ) ^ (2 * (r - 1)) * (1 / 2 : ℝ) ^ k := by
      rw [mul_assoc, shell_factor r k hr, ← mul_assoc]

/-- Summing the shells up to any finite cutoff. -/
private theorem sum_good_primes_le {r K : ℕ} (hr : 1 ≤ r)
    (hcount : ∀ B : ℕ, 1 ≤ B → ∀ T : Finset ℕ,
      (∀ p ∈ T, Nat.Prime p ∧ SmoothPred r p ∧ p ≤ B ^ r) →
      T.card ≤ K * B ^ (r - 1)) (k : ℕ) :
    ∀ T : Finset ℕ,
      (∀ p ∈ T, Nat.Prime p ∧ SmoothPred r p ∧ p ≤ 2 ^ (2 * r * k)) →
      (∑ p ∈ T, weight r p) ≤
        ((K : ℝ) * (2 : ℝ) ^ (2 * (r - 1))) *
          ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
  classical
  induction k with
  | zero =>
    intro T hT
    have hTempty : T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hp2 := (hT p hp).1.two_le
      have hp1 : p ≤ 1 := by simpa only [Nat.mul_zero, pow_zero] using (hT p hp).2.2
      omega
    simp [hTempty]
  | succ k ih =>
    intro T hT
    let L := T.filter (fun p => p ≤ 2 ^ (2 * r * k))
    let U := T.filter (fun p => ¬p ≤ 2 ^ (2 * r * k))
    have hL := ih L (by
      intro p hp
      obtain ⟨hpT, hpL⟩ := Finset.mem_filter.mp hp
      exact ⟨(hT p hpT).1, (hT p hpT).2.1, hpL⟩)
    have hU := good_shell_bound hr hcount U (by
      intro p hp
      exact hT p (Finset.mem_filter.mp hp).1) (by
      intro p hp
      exact Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2)
    calc
      (∑ p ∈ T, weight r p) = (∑ p ∈ L, weight r p) + ∑ p ∈ U, weight r p :=
        (Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ 2 ^ (2 * r * k))
          (weight r)).symm
      _ ≤ ((K : ℝ) * (2 : ℝ) ^ (2 * (r - 1))) *
            (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) +
          (K : ℝ) * (2 : ℝ) ^ (2 * (r - 1)) * (1 / 2 : ℝ) ^ k :=
        add_le_add hL hU
      _ = ((K : ℝ) * (2 : ℝ) ^ (2 * (r - 1))) *
          ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_range_succ, mul_add]

/-- If smooth-prime supply fails, one exponent has a uniformly bounded sum
of weights over the good candidate primes, independently of `n`. -/
theorem bounded_good_sum_of_not_supply (h : ¬ Erdos821Reduction.SmoothPrimeSupply) :
    ∃ r : ℕ, 5 ≤ r ∧ ∃ C : ℝ, ∀ n : ℕ,
      (∑ p ∈ goodCandidates n r, weight r p) ≤ C := by
  classical
  obtain ⟨r, hr, K, hcount⟩ := good_card_bound_of_not_supply h
  refine ⟨r, hr, (K : ℝ) * (2 : ℝ) ^ (2 * (r - 1)) * 2, ?_⟩
  intro n
  have hT : ∀ p ∈ goodCandidates n r,
      Nat.Prime p ∧ SmoothPred r p ∧ p ≤ 2 ^ (2 * r * (n + 1)) := by
    intro p hp
    obtain ⟨hpC, hpS⟩ := Finset.mem_filter.mp hp
    refine ⟨candidatePrimes_prime hpC, hpS, ?_⟩
    have hpbound : p ≤ n + 1 := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hpC).1
      omega
    calc
      p ≤ n + 1 := hpbound
      _ ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (2 * r * (n + 1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left (n + 1) (by omega))
  have hs := sum_good_primes_le (by omega : 1 ≤ r) hcount (n + 1)
    (goodCandidates n r) hT
  exact hs.trans (mul_le_mul_of_nonneg_left (sum_geometric_two_le (n + 1)) (by positivity))

end Erdos821Converse
