import Submission.Gap

/-!
# An arithmetic form of the Ramsey ratio question

`Question` is the multiplicative gap question itself, stated independently of
any conjecture specification.  It is equivalent to an eventual inequality of
natural numbers with a fixed positive multiplier.  We also spell out the
negation: every proposed multiplier fails arbitrarily far out.

These equivalences do not prove either the question or its negation.
-/

open Combinatorics
open Erdos812Gap (R)

namespace Erdos812Arithmetic

/-- The uniform eventual multiplicative gap question, as a standalone proposition. -/
def Question : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n in Filter.atTop,
    (hypergraphRamsey 2 (n + 1) : ℝ) / (hypergraphRamsey 2 n : ℝ) ≥ 1 + c

/-- A Ramsey number is positive at a positive index. -/
private theorem ramsey_pos {n : ℕ} (hn : 0 < n) : 0 < hypergraphRamsey 2 n :=
  lt_of_lt_of_le hn (Erdos812Gap.ramsey_lower n)

/-- An explicit real-inequality form of the failure of the question. -/
theorem explicit_real_negation : ¬ Question ↔
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (hypergraphRamsey 2 (n + 1) : ℝ) / (hypergraphRamsey 2 n : ℝ) < 1 + ε := by
  simp only [Question, Filter.eventually_atTop, not_exists]
  push Not
  rfl

/-- The ratio condition is equivalent to a product inequality after a positive
index.  The threshold `max N 1` ensures that division is by a positive number. -/
theorem question_iff_multiplicative : Question ↔
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 + c) * (hypergraphRamsey 2 n : ℝ) ≤ (hypergraphRamsey 2 (n + 1) : ℝ) := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
    refine ⟨c, hc, max N 1, ?_⟩
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hr : 0 < (hypergraphRamsey 2 n : ℝ) := by
      exact_mod_cast ramsey_pos (by omega : 0 < n)
    exact (le_div_iff₀ hr).mp (hN n hnN)
  · rintro ⟨c, hc, N, hN⟩
    refine ⟨c, hc, Filter.eventually_atTop.mpr ⟨max N 1, ?_⟩⟩
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hr : 0 < (hypergraphRamsey 2 n : ℝ) := by
      exact_mod_cast ramsey_pos (by omega : 0 < n)
    exact (le_div_iff₀ hr).mpr (hN n hnN)

/-- The uniform real gap exists exactly when some fixed positive natural
multiplier satisfies the eventual integer inequality.  Here `R` is the diagonal
Ramsey number defined in `Erdos812Gap`. -/
theorem question_iff_integer_gap : Question ↔
    ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ, ∀ n ≥ N,
      (k + 1) * R n ≤ k * R (n + 1) := by
  rw [question_iff_multiplicative]
  constructor
  · rintro ⟨c, hc, N, hN⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
    have hkreal : (0 : ℝ) < k := lt_trans (by positivity : (0 : ℝ) < 1 / c) hk
    have hkNat : 0 < k := by exact_mod_cast hkreal
    have hkc : (1 : ℝ) / (k : ℝ) < c := by
      apply (div_lt_iff₀ hkreal).mpr
      have hk' := (div_lt_iff₀ hc).mp hk
      nlinarith
    refine ⟨k, hkNat, N, ?_⟩
    intro n hn
    have hn0 : 0 ≤ (hypergraphRamsey 2 n : ℝ) := by positivity
    have hsmall : (1 + 1 / (k : ℝ)) * (hypergraphRamsey 2 n : ℝ) ≤
        (hypergraphRamsey 2 (n + 1) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hn0) (hN n hn)
    have hmul := mul_le_mul_of_nonneg_left hsmall hkreal.le
    have heq : (k : ℝ) * ((1 + 1 / (k : ℝ)) * (hypergraphRamsey 2 n : ℝ)) =
        ((k : ℝ) + 1) * (hypergraphRamsey 2 n : ℝ) := by
      field_simp
    rw [heq] at hmul
    exact_mod_cast hmul
  · rintro ⟨k, hk, N, hN⟩
    have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
    refine ⟨1 / (k : ℝ), by positivity, N, ?_⟩
    intro n hn
    have hcast : ((k : ℝ) + 1) * (hypergraphRamsey 2 n : ℝ) ≤
        (k : ℝ) * (hypergraphRamsey 2 (n + 1) : ℝ) := by
      exact_mod_cast hN n hn
    have heq : (k : ℝ) * ((1 + 1 / (k : ℝ)) * (hypergraphRamsey 2 n : ℝ)) =
        ((k : ℝ) + 1) * (hypergraphRamsey 2 n : ℝ) := by
      field_simp
    rw [← heq] at hcast
    exact le_of_mul_le_mul_left hcast hkreal

/-- Explicit arithmetic negation: for each positive multiplier and each
threshold, the required inequality fails at some index at or beyond it. -/
theorem explicit_integer_negation : ¬ Question ↔
    ∀ k : ℕ, 0 < k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      k * R (n + 1) < (k + 1) * R n := by
  rw [question_iff_integer_gap]
  push Not
  rfl

/-- The additive gap gives an explicit *index-dependent* lower bound for each
ratio.  The extra term depends on `n`, so this alone gives no uniform positive
constant and does not settle `Question`. -/
theorem ratio_ge_one_add_two_n_div (n : ℕ) (hn : 2 ≤ n) :
    1 + (2 * (n : ℝ)) / (hypergraphRamsey 2 n : ℝ) ≤
      (hypergraphRamsey 2 (n + 1) : ℝ) / (hypergraphRamsey 2 n : ℝ) := by
  have hr : 0 < (hypergraphRamsey 2 n : ℝ) := by
    exact_mod_cast ramsey_pos (by omega : 0 < n)
  have hgap : (hypergraphRamsey 2 n : ℝ) + 2 * (n : ℝ) ≤
      (hypergraphRamsey 2 (n + 1) : ℝ) := by
    exact_mod_cast Erdos812Gap.hypergraphRamsey_two_additive_gap n hn
  calc
    1 + (2 * (n : ℝ)) / (hypergraphRamsey 2 n : ℝ) =
        ((hypergraphRamsey 2 n : ℝ) + 2 * (n : ℝ)) /
          (hypergraphRamsey 2 n : ℝ) := by
            rw [add_div, div_self (ne_of_gt hr)]
    _ ≤ (hypergraphRamsey 2 (n + 1) : ℝ) / (hypergraphRamsey 2 n : ℝ) :=
      div_le_div_of_nonneg_right hgap hr.le

/-- Each individual ratio is strictly greater than one for `n ≥ 2`.  The
positive gap may depend on `n`; this is not the uniform gap in `Question`. -/
theorem ratio_gt_one (n : ℕ) (hn : 2 ≤ n) :
    (1 : ℝ) <
      (hypergraphRamsey 2 (n + 1) : ℝ) / (hypergraphRamsey 2 n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hr : 0 < (hypergraphRamsey 2 n : ℝ) := by
    exact_mod_cast ramsey_pos (by omega : 0 < n)
  have hterm : 0 < (2 * (n : ℝ)) / (hypergraphRamsey 2 n : ℝ) := by
    positivity
  have hratio := ratio_ge_one_add_two_n_div n hn
  linarith

#print axioms Question
#print axioms explicit_real_negation
#print axioms question_iff_multiplicative
#print axioms question_iff_integer_gap
#print axioms explicit_integer_negation
#print axioms ratio_ge_one_add_two_n_div
#print axioms ratio_gt_one

end Erdos812Arithmetic
