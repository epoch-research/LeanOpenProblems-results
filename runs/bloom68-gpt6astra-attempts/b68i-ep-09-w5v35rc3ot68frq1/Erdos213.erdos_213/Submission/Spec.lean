import FormalConjecturesUtil
import Submission.FiniteCases

/-!
# Erdős Problem 213

*Reference:* [erdosproblems.com/213](https://www.erdosproblems.com/213)
-/

open EuclideanGeometry

namespace Erdos213

/--
The predicate (on $n$) that there exist $n$ points in $\mathbb{R}^2$,
no three on a line and no four on a circle,
such that all pairwise distances are integers.
-/
def Erdos213For (n : ℕ) : Prop := ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast)

/-- Taking a subset preserves all the required conditions. -/
theorem erdos213For_downward {m n : ℕ} (hmn : m ≤ n) (hn : Erdos213For n) :
    Erdos213For m := by
  exact Erdos213Finite.erdos213For_downward hmn hn

/-- The explicit seven-point configuration proves every case through seven. -/
theorem erdos213For_le_seven (n : ℕ) (hn : n ≤ 7) : Erdos213For n := by
  exact Erdos213Finite.erdos213For_le_seven n hn

/-- Arbitrarily large examples suffice; no compatible infinite set is assumed. -/
theorem all_iff_unbounded :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Erdos213For n := by
  constructor
  · intro h N
    exact ⟨max N 4, le_max_left _ _, h _ (le_max_right _ _)⟩
  · intro h n _
    obtain ⟨m, hnm, hm⟩ := h n
    exact erdos213For_downward hnm hm

/-- Disproving the conjecture is equivalent to an absolute bound, not merely
finiteness for each fixed configuration of anchors. -/
theorem not_all_iff_uniform_bound :
    (¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n)) ↔
      ∃ B : ℕ, ∀ n : ℕ, Erdos213For n → n ≤ B := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨N, hN, hNP⟩ := h
    refine ⟨N - 1, ?_⟩
    intro n hn
    by_contra hle
    have hNn : N ≤ n := by omega
    exact hNP (erdos213For_downward hNn hn)
  · rintro ⟨B, hB⟩ h
    have hx : Erdos213For (B + 4) := h (B + 4) (by omega)
    have := hB (B + 4) hx
    omega

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
