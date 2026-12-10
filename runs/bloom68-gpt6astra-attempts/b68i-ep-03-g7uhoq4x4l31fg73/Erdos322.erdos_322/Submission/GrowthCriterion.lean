import FormalConjecturesUtil

/-!
# A growth criterion for natural-valued sequences

For an arbitrary `r : ℕ → ℕ`, the absence of a positive power exceeded infinitely
often is equivalent to an eventual bound by every positive power. It is also
equivalent to the constant-factor bound usually called Hypothesis K when `r`
counts power representations.

The restriction `1 ≤ n` in the constant-factor bound leaves `r 0` unrestricted.
These are only equivalences: neither side is asserted for any particular
representation-counting function, and no original conjecture is resolved here.
-/

namespace GrowthCriterion

open Filter

/-- Absence of an infinite positive-power lower bound is equivalent to eventual
upper bounds by every positive power, with no multiplicative constant. -/
theorem not_exists_infinite_rpow_lt_iff_eventually_le (r : ℕ → ℕ) :
    (¬ ∃ c : ℝ, 0 < c ∧ Set.Infinite {n : ℕ | (n : ℝ) ^ c < (r n : ℝ)}) ↔
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (r n : ℝ) ≤ (n : ℝ) ^ ε) := by
  simp only [not_exists, not_and, ← Nat.frequently_atTop_iff_infinite,
    not_frequently, not_lt]

/-- Eventual bounds by every positive power are equivalent to a positive
constant-factor bound for every positive power and every positive natural input.
The reverse implication uses the bound at `ε / 2` to absorb the constant. -/
theorem eventually_le_rpow_iff_forall_le_const_mul_rpow (r : ℕ → ℕ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (r n : ℝ) ≤ (n : ℝ) ^ ε) ↔
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 1 ≤ n → (r n : ℝ) ≤ C * (n : ℝ) ^ ε) := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε hε)
    -- A finite initial segment can be bounded by one larger than its maximum.
    let C : ℝ := (((Finset.range N).sup r : ℕ) : ℝ) + 1
    have hC : 1 ≤ C := by
      dsimp [C]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    refine ⟨C, lt_of_lt_of_le zero_lt_one hC, ?_⟩
    intro n hn
    have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    by_cases hNn : N ≤ n
    · exact (hN n hNn).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) ε) hC)
    · have hr : r n ≤ (Finset.range N).sup r :=
        Finset.le_sup (Finset.mem_range.2 (lt_of_not_ge hNn))
      have hrC : (r n : ℝ) ≤ C := by
        calc
          (r n : ℝ) ≤ (((Finset.range N).sup r : ℕ) : ℝ) := by exact_mod_cast hr
          _ ≤ C := le_add_of_nonneg_right zero_le_one
      exact hrC.trans
        (le_mul_of_one_le_right (zero_le_one.trans hC) (Real.one_le_rpow hnR hε.le))
  · intro h ε hε
    obtain ⟨C, _, hbound⟩ := h (ε / 2) (half_pos hε)
    have hlarge : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ (ε / 2) :=
      ((tendsto_rpow_atTop (half_pos hε)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop C
    filter_upwards [hlarge, eventually_ge_atTop (1 : ℕ)] with n hnC hn
    calc
      (r n : ℝ) ≤ C * (n : ℝ) ^ (ε / 2) := hbound n hn
      _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right hnC (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (n : ℝ) ^ ε := by
        have hnpos : (0 : ℝ) < n := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
        rw [← Real.rpow_add hnpos, add_halves]

/-- The negation of an infinite positive-power lower bound is equivalent to the
standard Hypothesis K form of a subpower upper bound for an arbitrary sequence. -/
theorem not_exists_infinite_rpow_lt_iff_forall_le_const_mul_rpow (r : ℕ → ℕ) :
    (¬ ∃ c : ℝ, 0 < c ∧ Set.Infinite {n : ℕ | (n : ℝ) ^ c < (r n : ℝ)}) ↔
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 1 ≤ n → (r n : ℝ) ≤ C * (n : ℝ) ^ ε) := by
  exact (not_exists_infinite_rpow_lt_iff_eventually_le r).trans
    (eventually_le_rpow_iff_forall_le_const_mul_rpow r)

end GrowthCriterion
