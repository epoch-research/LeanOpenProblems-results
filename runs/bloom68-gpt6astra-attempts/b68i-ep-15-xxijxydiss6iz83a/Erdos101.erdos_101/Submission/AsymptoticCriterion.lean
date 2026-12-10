import FormalConjecturesUtil

/-!
# A uniform criterion for a natural-number extremal function

This is a reduction of a little-o assertion, not a proof that the criterion holds.
-/

namespace Erdos101.AsymptoticCriterion

open Filter Asymptotics

/-- A bounded natural supremum is little-o of the square exactly when every admissible
value obeys the corresponding uniform eventual estimate. Empty admissible families are allowed. -/
theorem isLittleO_sSup_iff (a : ℕ → Set ℕ) (hb : ∀ n, BddAbove (a n)) :
    (fun n => ((sSup (a n) : ℕ) : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ 2) ↔
      ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ x ∈ a n, (x : ℝ) ≤ c * (n : ℝ) ^ 2 := by
  rw [isLittleO_iff]
  constructor
  · intro h c hc
    have he : ∀ᶠ n : ℕ in atTop, ((sSup (a n) : ℕ) : ℝ) ≤ c * (n : ℝ) ^ 2 := by
      simpa using h hc
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    refine ⟨N, fun n hn x hx => ?_⟩
    exact (Nat.cast_le.mpr (le_csSup (hb n) hx)).trans (hN n hn)
  · intro h c hc
    obtain ⟨N, hN⟩ := h c hc
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    suffices ((sSup (a n) : ℕ) : ℝ) ≤ c * (n : ℝ) ^ 2 by simpa using this
    by_cases ha : (a n).Nonempty
    · exact hN n hn _ (Nat.sSup_mem ha (hb n))
    · have ha' : a n = ∅ := Set.not_nonempty_iff_eq_empty.mp ha
      simp only [ha', csSup_empty, Nat.bot_eq_zero, Nat.cast_zero]
      positivity

/-- To disprove the little-o assertion one needs a fixed positive constant and
arbitrarily large admissible values exceeding that constant times the square. -/
theorem not_isLittleO_sSup_iff (a : ℕ → Set ℕ) (hb : ∀ n, BddAbove (a n)) :
    ¬ (fun n => ((sSup (a n) : ℕ) : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ 2) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        ∃ x ∈ a n, c * (n : ℝ) ^ 2 < (x : ℝ) := by
  rw [isLittleO_sSup_iff a hb]
  push Not
  rfl

end Erdos101.AsymptoticCriterion
