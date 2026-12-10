import Submission.Cubic

/-!
# The remaining higher-degree assertion

The verified cubic case removes `k = 3` from the remaining problem. The negation is
exactly an eventual subpower bound at at least one fixed degree `k ≥ 4`.
-/

namespace Erdos322

/-- Eventual domination of the representation count by every positive real power. -/
def SubpowerCount (k : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in Filter.atTop,
    (representationCount k n : ℝ) ≤ (n : ℝ) ^ c

lemma not_power_growth_iff (k : ℕ) :
    ¬ (∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite) ↔
      SubpowerCount k := by
  simp only [SubpowerCount, ← Nat.cofinite_eq_atTop, Filter.eventually_cofinite,
    not_le, not_exists, not_and, Set.not_infinite]

lemma conjecture_iff_higher_degrees :
    (∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite) ↔
    (∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite) := by
  constructor
  · intro h k hk
    exact h k (by omega)
  · intro h k hk
    by_cases hk3 : k = 3
    · subst k
      exact erdos_322_cubic
    · exact h k (by omega)

lemma negation_iff_subpower_at_some_degree :
    (¬ (∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite)) ↔
      ∃ k : ℕ, 4 ≤ k ∧ SubpowerCount k := by
  rw [conjecture_iff_higher_degrees]
  simp only [not_forall, exists_prop]
  simp_rw [not_power_growth_iff]

end Erdos322
