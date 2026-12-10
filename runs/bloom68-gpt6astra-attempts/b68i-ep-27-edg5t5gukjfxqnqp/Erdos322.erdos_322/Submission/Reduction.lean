import Submission.Cubic

/-!
# Exact upper-bound alternative for Erdős 322

This file reformulates the negation of the requested positive-power growth.
It does not establish either side of that alternative. In particular, an
actual eventual upper bound in a degree at least four is still required.
-/

namespace Erdos322Reduction

open Erdos322Cubic

/-- The positive-power conclusion in a single degree. -/
def PowerGrowth (k : ℕ) : Prop :=
  ∃ c > (0 : ℝ),
    {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite

/-- Every positive power eventually bounds the representation count.
The cutoff may depend on the exponent. -/
def EventualSubpolynomial (k : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (representationCount k n : ℝ) ≤ (n : ℝ) ^ c

/-- This is an equivalence, not an assertion of an upper bound. -/
theorem not_powerGrowth_iff (k : ℕ) :
    ¬ PowerGrowth k ↔ EventualSubpolynomial k := by
  classical
  constructor
  · intro h c hc
    have hf : {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Finite := by
      apply Set.not_infinite.mp
      intro hi
      exact h ⟨c, hc, hi⟩
    obtain ⟨M, hM⟩ := hf.bddAbove
    refine ⟨M + 1, fun n hn ↦ ?_⟩
    apply le_of_not_gt
    intro hgt
    have hle : n ≤ M := hM hgt
    omega
  · intro h hg
    obtain ⟨c, hc, hi⟩ := hg
    obtain ⟨N, hN⟩ := h c hc
    obtain ⟨n, hn, hlarge⟩ := hi.exists_gt N
    exact not_lt_of_ge (hN n hlarge.le) hn

/-- Since the cubic case is proved, the negation of the original universal
statement is exactly an eventual subpolynomial bound in some degree at least
four. This theorem does not provide such a degree or bound. -/
theorem neg_all_powerGrowth_iff :
    ¬ (∀ k : ℕ, 3 ≤ k → PowerGrowth k) ↔
      ∃ k : ℕ, 4 ≤ k ∧ EventualSubpolynomial k := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨k, hk, hnot⟩ := h
    have hk4 : 4 ≤ k := by
      by_contra hlt
      have heq : k = 3 := by omega
      subst k
      exact hnot erdos_322_cubic
    exact ⟨k, hk4, (not_powerGrowth_iff k).mp hnot⟩
  · rintro ⟨k, hk, hbound⟩ hall
    exact (not_powerGrowth_iff k).mpr hbound (hall k (by omega))

end Erdos322Reduction
