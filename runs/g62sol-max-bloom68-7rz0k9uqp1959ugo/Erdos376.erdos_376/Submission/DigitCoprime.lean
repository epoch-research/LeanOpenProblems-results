import FormalConjecturesUtil

/-!
# Digit bounds for coprimality of central binomial coefficients
-/

namespace Erdos376

private theorem digits_two_mul_of_no_carry {p n : ℕ} (hp : 1 < p)
    (hd : ∀ d ∈ Nat.digits p n, 2 * d < p) :
    Nat.digits p (2 * n) = (Nat.digits p n).map (2 * ·) := by
  have hval : Nat.ofDigits p ((Nat.digits p n).map (2 * ·)) = 2 * n := by
    rw [← Nat.mul_ofDigits, Nat.ofDigits_digits]
  rw [← hval]
  apply Nat.digits_ofDigits p hp
  · intro d hd'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd'
    exact hd a ha
  · intro h
    have hn : n ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp (by simpa using h)
    rw [List.getLast_map]
    exact mul_ne_zero (by decide) (Nat.getLast_digit_ne_zero p hn)

/-- If doubling `n` in base `p` causes no carries, its central binomial coefficient
has zero `p`-adic valuation. -/
theorem padicValNat_centralBinom_eq_zero_of_digits {p n : ℕ} (hp : p.Prime)
    (hd : ∀ d ∈ Nat.digits p n, 2 * d < p) :
    padicValNat p n.centralBinom = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hsum : (Nat.digits p (2 * n)).sum = 2 * (Nat.digits p n).sum := by
    rw [digits_two_mul_of_no_carry hp.one_lt hd]
    simpa using List.sum_map_mul_left (Nat.digits p n) id 2
  have hKummer := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (n := n) (k := n)
  rw [← two_mul n, ← Nat.centralBinom_eq_two_mul_choose, hsum,
    ← two_mul (Nat.digits p n).sum, Nat.sub_self] at hKummer
  exact (mul_eq_zero.mp hKummer).resolve_left (Nat.sub_ne_zero_of_lt hp.one_lt)

/-- Coprimality with a prime is equivalent to vanishing of the corresponding valuation. -/
theorem centralBinom_coprime_prime_iff_padicValNat_eq_zero {p n : ℕ} (hp : p.Prime) :
    n.centralBinom.Coprime p ↔ padicValNat p n.centralBinom = 0 := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, padicValNat.eq_zero_iff]
  simp [hp.ne_one, Nat.centralBinom_ne_zero]

/-- If each base-`p` digit `d` satisfies `2 * d < p`, then `p` is coprime to `n.centralBinom`. -/
theorem centralBinom_coprime_prime_of_digits {p n : ℕ} (hp : p.Prime)
    (hd : ∀ d ∈ Nat.digits p n, 2 * d < p) :
    n.centralBinom.Coprime p :=
  (centralBinom_coprime_prime_iff_padicValNat_eq_zero hp).2
    (padicValNat_centralBinom_eq_zero_of_digits hp hd)

/-- No carry occurs across any cut between base-`p` digits. -/
theorem centralBinom_coprime_prime_iff_remainders {p n : ℕ} (hp : p.Prime) :
    n.centralBinom.Coprime p ↔ ∀ k : ℕ, 2 * (n % p ^ k) < p ^ k := by
  let : Fact p.Prime := ⟨hp⟩
  rw [centralBinom_coprime_prime_iff_padicValNat_eq_zero hp]
  have hcard {b : ℕ} (hb : Nat.log p (n + n) < b) :
      padicValNat p n.centralBinom =
        ((Finset.Ico 1 b).filter (fun i ↦ p ^ i ≤ 2 * (n % p ^ i))).card := by
    simpa only [Nat.centralBinom, two_mul] using
      (padicValNat_choose' (p := p) (n := n) (k := n) hb)
  constructor
  · intro h k
    rcases k with _ | k
    · simp [Nat.mod_one]
    · let b := max (Nat.log p (n + n)) (k + 1) + 1
      have hb : Nat.log p (n + n) < b := Nat.lt_succ_of_le (le_max_left _ _)
      have hk : k + 1 ∈ Finset.Ico 1 b :=
        Finset.mem_Ico.mpr ⟨Nat.succ_pos _, Nat.lt_succ_of_le (le_max_right _ _)⟩
      rw [hcard hb, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
      exact lt_of_not_ge (h hk)
  · intro h
    rw [hcard (Nat.lt_succ_self (Nat.log p (n + n))), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    exact fun k _ ↦ not_le_of_gt (h k)

/-- Coprimality with a prime is equivalent to doubling every digit without a carry. -/
theorem centralBinom_coprime_prime_iff_digits {p n : ℕ} (hp : p.Prime) :
    n.centralBinom.Coprime p ↔ ∀ d ∈ Nat.digits p n, 2 * d < p := by
  refine ⟨?_, centralBinom_coprime_prime_of_digits hp⟩
  intro h d hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hr := (centralBinom_coprime_prime_iff_remainders hp).mp h (i + 1)
  rw [Nat.self_mod_pow_eq_ofDigits_take _ _ hp.two_le, List.take_succ_eq_append_getElem hi,
    Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_take,
    min_eq_left hi.le, pow_succ] at hr
  by_contra! hd
  have hm := Nat.mul_le_mul_left (p ^ i) hd
  rw [Nat.mul_left_comm (p ^ i) 2] at hm
  omega

/-- The base-3, base-5, and base-7 digit bounds suffice for coprimality with `105`. -/
theorem centralBinom_coprime_105_of_digits {n : ℕ}
    (h3 : ∀ d ∈ Nat.digits 3 n, d ≤ 1)
    (h5 : ∀ d ∈ Nat.digits 5 n, d ≤ 2)
    (h7 : ∀ d ∈ Nat.digits 7 n, d ≤ 3) :
    n.centralBinom.Coprime 105 := by
  have hc3 : n.centralBinom.Coprime 3 := centralBinom_coprime_prime_of_digits (by decide)
    (fun d hd ↦ (Nat.mul_le_mul_left 2 (h3 d hd)).trans_lt (by decide))
  have hc5 : n.centralBinom.Coprime 5 := centralBinom_coprime_prime_of_digits (by decide)
    (fun d hd ↦ (Nat.mul_le_mul_left 2 (h5 d hd)).trans_lt (by decide))
  have hc7 : n.centralBinom.Coprime 7 := centralBinom_coprime_prime_of_digits (by decide)
    (fun d hd ↦ (Nat.mul_le_mul_left 2 (h7 d hd)).trans_lt (by decide))
  exact (hc3.mul_right hc5).mul_right hc7

/-- Coprimality with `105` is equivalent to the three half-digit restrictions. -/
theorem centralBinom_coprime_105_iff_digits (n : ℕ) :
    n.centralBinom.Coprime 105 ↔
      (∀ d ∈ Nat.digits 3 n, d ≤ 1) ∧
      (∀ d ∈ Nat.digits 5 n, d ≤ 2) ∧
      (∀ d ∈ Nat.digits 7 n, d ≤ 3) := by
  refine ⟨?_, fun ⟨h3, h5, h7⟩ ↦ centralBinom_coprime_105_of_digits h3 h5 h7⟩
  intro h
  have hc3 : n.centralBinom.Coprime 3 := h.coprime_dvd_right (by decide)
  have hc5 : n.centralBinom.Coprime 5 := h.coprime_dvd_right (by decide)
  have hc7 : n.centralBinom.Coprime 7 := h.coprime_dvd_right (by decide)
  refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · have := (centralBinom_coprime_prime_iff_digits (by decide)).mp hc3 d hd
    omega
  · have := (centralBinom_coprime_prime_iff_digits (by decide)).mp hc5 d hd
    omega
  · have := (centralBinom_coprime_prime_iff_digits (by decide)).mp hc7 d hd
    omega

end Erdos376
