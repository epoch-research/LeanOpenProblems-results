import Submission.Erdos213Seven

/-! Elementary reductions for the still-unresolved Erdős 213 conjecture. -/

namespace Erdos213

/-- Arbitrarily large witnesses suffice, since witnesses are closed under taking subsets. -/
theorem all_sizes_iff_unbounded :
    (∀ n : ℕ, 4 ≤ n → Erdos213For n) ↔
      ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ Erdos213For n := by
  constructor
  · intro h M
    exact ⟨max M 4, le_max_left _ _, h _ (le_max_right _ _)⟩
  · intro h n hn
    obtain ⟨m, hnm, hm⟩ := h n
    exact Erdos213Seven.erdos213For_mono hnm hm

/-- The negation is equivalent to a uniform upper bound on witness sizes. -/
theorem negation_iff_uniform_size_bound :
    (¬ ∀ n : ℕ, 4 ≤ n → Erdos213For n) ↔
      ∃ M : ℕ, ∀ n : ℕ, Erdos213For n → n ≤ M := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨n, hn, hne⟩ := h
    refine ⟨n, ?_⟩
    intro m hm
    by_contra hle
    exact hne (Erdos213Seven.erdos213For_mono (by omega) hm)
  · rintro ⟨M, hM⟩ h
    have hb := hM (M+4) (h (M+4) (by omega))
    omega

/-- The checked seven-point example excludes counterexamples below eight. -/
theorem negation_iff_counterexample_at_least_eight :
    (¬ ∀ n : ℕ, 4 ≤ n → Erdos213For n) ↔
      ∃ n : ℕ, 8 ≤ n ∧ ¬ Erdos213For n := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨n, hn, hne⟩ := h
    have hn8 : 8 ≤ n := by
      by_contra hsmall
      have hn7 : n ≤ 7 := by omega
      exact hne (Erdos213Seven.erdos213For_le_seven n hn7)
    exact ⟨n, hn8, hne⟩
  · rintro ⟨n, hn, hne⟩ h
    exact hne (h n (by omega))

#print axioms all_sizes_iff_unbounded
#print axioms negation_iff_uniform_size_bound
#print axioms negation_iff_counterexample_at_least_eight
end Erdos213
