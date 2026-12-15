import Submission.LargerSieve
import Mathlib.Data.Nat.Choose.Factorization

/-!
# A sharp lower bound on the total prime weight in the larger sieve

Using the factorization of `n!` first gives the bound with denominator
`p - 1`. To replace this by `p`, the difference is bounded by a
telescoping sum with potential `(log n + 2) / n`.
-/

namespace Erdos431

open Real Finset

private theorem log_step {x : ℝ} (h : 1 ≤ x) : log (x + 1) - log x ≤ 1 / x := by
  have hx : 0 < x := by linarith
  rw [← log_div (by positivity) hx.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

private theorem factorial_lower (n : ℕ) : (n : ℝ) * log n - n ≤ log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Nat.cast_succ]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst n; simp
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (log_step hn')
    linarith

private theorem factorial_upper (n : ℕ) :
    log n.factorial ≤ (n : ℝ) * ∑ p ∈ n.primesLE, log p / (p - 1 : ℝ) := by
  have hs : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, h, _⟩ ↦ ⟨hp.dvd_factorial.mp h, hp⟩,
      fun ⟨h, hp⟩ ↦ ⟨hp, hp.dvd_factorial.mpr h, Nat.factorial_ne_zero _⟩⟩
  have he := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
  rw [hs] at he
  conv_lhs => rw [he, Nat.cast_prod]
  rw [log_prod (by
    intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero)), mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have h := Nat.prime_of_mem_primesLE hp
  have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast h.one_le)
  have hd : (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / (p - 1 : ℝ) := by
    calc
      _ ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.factorization_factorial_le_div_pred h n
      _ ≤ (n : ℝ) / (↑(p - 1) : ℝ) := Nat.cast_div_le
      _ = _ := by rw [Nat.cast_sub h.one_le, Nat.cast_one]
  rw [Nat.cast_pow, log_pow]
  exact (mul_le_mul_of_nonneg_right hd hl).trans (le_of_eq (by ring))

private noncomputable def potential (n : ℕ) : ℝ := (log n + 2) / n

private theorem potential_drop (i : ℕ) (hi : 2 ≤ i) :
    log i / (i - 1 : ℝ) - log i / i ≤ potential (i - 1) - potential i := by
  have h : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hp : 0 < (i : ℝ) := by linarith
  have hq : 0 < (i - 1 : ℝ) := by linarith
  unfold potential
  rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  have hd := log_step (x := i - 1) (by linarith)
  rw [sub_add_cancel] at hd
  have hd' := (mul_le_mul_of_nonneg_right hd hp.le).trans
    (show 1 / (i - 1 : ℝ) * i ≤ 2 by field_simp; linarith)
  field_simp
  linarith

private theorem weights_error (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ n.primesLE, (log p / (p - 1 : ℝ) - log p / p) ≤ 2 := by
  have hsub : n.primesLE ⊆ Ico 2 (n + 1) := fun p hp ↦
    mem_Ico.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp)⟩
  calc
    _ ≤ ∑ p ∈ Ico 2 (n + 1), (log p / (p - 1 : ℝ) - log p / p) := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_
      have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (log_nonneg (by linarith))
        (by linarith) (by linarith))
    _ ≤ ∑ i ∈ Ico 2 (n + 1), (potential (i-1) - potential i) :=
      sum_le_sum fun i hi ↦ potential_drop i (mem_Ico.mp hi).1
    _ = potential 1 - potential n := by
      simpa only [Nat.add_sub_cancel, neg_sub_neg, show 2 - 1 = (1 : ℕ) by decide] using
        sum_Ico_sub (fun i ↦ -potential (i - 1)) (show 2 ≤ n + 1 by omega)
    _ ≤ 2 := by
      have h : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
      have hn' : 0 ≤ potential n := by unfold potential; positivity
      simpa [potential] using sub_le_self (potential 1) hn'

/-- The constant multiplying `log n` here, unlike the additive constant, is important. -/
theorem prime_weight_lower {n : ℕ} (hn : 0 < n) :
    log n - 3 ≤ ∑ p ∈ n.primesLE, log p / p := by
  have h := (factorial_lower n).trans (factorial_upper n)
  have h' : log n - 1 ≤ ∑ p ∈ n.primesLE, log p / (p - 1 : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
    linarith
  have he := weights_error n hn
  rw [sum_sub_distrib] at he
  linarith

end Erdos431
