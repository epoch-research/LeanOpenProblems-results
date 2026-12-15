import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.NormNum.Prime

/-! # Kummer reduction for Erdős problem 376 -/

namespace Erdos376

/-- Each base-`p` digit of `n` is strictly below `p/2`. -/
def Low (p n : ℕ) : Prop := ∀ i : ℕ, 2 * (n / p ^ i % p) < p

/-- A digitwise bound is equivalent to the corresponding bound at all cutoffs. -/
theorem low_iff_mod {p : ℕ} (n : ℕ) :
    Low p n ↔ ∀ i : ℕ, 2 * (n % p ^ i) < p ^ i := by
  constructor
  · intro h i
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      rw [pow_succ, Nat.mod_mul]
      have step := Nat.mul_le_mul_left (p ^ i) (h i)
      nlinarith [Nat.zero_le (n % p ^ i)]
  · intro h i
    have hi := h (i+1)
    rw [pow_succ, Nat.mod_mul] at hi
    by_contra! h'
    have hmul := Nat.mul_le_mul_left (p ^ i) h'
    nlinarith [Nat.zero_le (n % p ^ i)]

/-- Apply Kummer's theorem to the addition `n + n`, counting a carry across each
power of `p` at which the low part is at least half that power. -/
theorem coprime_prime_iff_low {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.centralBinom.Coprime p ↔ Low p n := by
  rw [low_iff_mod, Nat.coprime_comm, hp.coprime_iff_not_dvd,
    ← emultiplicity_eq_zero, Nat.centralBinom_eq_two_mul_choose, two_mul]
  constructor
  · intro h i
    cases i with
    | zero => simp [Nat.mod_one]
    | succ i =>
      rw [hp.emultiplicity_choose' (b := Nat.log p (n+n) + i + 2) (by omega)] at h
      by_contra! h'
      rw [two_mul] at h'
      rw [Nat.cast_eq_zero, Finset.card_eq_zero] at h
      have hi : i + 1 ∈ (Finset.Ico 1 (Nat.log p (n+n) + i + 2)).filter
          (fun j => p ^ j ≤ n % p ^ j + n % p ^ j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h'⟩
      rw [h] at hi
      exact Finset.notMem_empty _ hi
  · intro h
    rw [hp.emultiplicity_choose' (b := Nat.log p (n+n) + 1) (by omega)]
    suffices (Finset.Ico 1 (Nat.log p (n+n) + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) = ∅ by simp [this]
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have h' := (Finset.mem_filter.mp hi).2
    have := h i
    omega

theorem coprime_105_iff (n : ℕ) :
    n.centralBinom.Coprime 105 ↔ Low 3 n ∧ Low 5 n ∧ Low 7 n := by
  rw [show 105 = 3 * (5 * 7) by decide, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right, coprime_prime_iff_low (by norm_num : Nat.Prime 3),
    coprime_prime_iff_low (by norm_num : Nat.Prime 5),
    coprime_prime_iff_low (by norm_num : Nat.Prime 7)]

theorem infinite_iff_low : {n : ℕ | n.centralBinom.Coprime 105}.Infinite ↔
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Low 3 n ∧ Low 5 n ∧ Low 7 n := by
  simp only [Set.infinite_iff_exists_gt, Set.mem_ofPred_eq, coprime_105_iff, and_comm]

end Erdos376
