import FormalConjecturesUtil
import Submission.KnownCases
import Submission.InversionReduction
import Submission.ArithmeticNormalForm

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

/-- The property is hereditary with respect to the requested cardinality. -/
theorem Erdos213For.of_le {m n : ℕ} (hn : Erdos213For n) (hmn : m ≤ n) :
    Erdos213For m :=
  Config.exists_of_le hn hmn

/-- A certified example supplies every cardinality up to seven. -/
theorem erdos213For_of_le_seven (n : ℕ) (hn : n ≤ 7) : Erdos213For n :=
  KnownCases.exists_at_most_seven n hn

/-- The unrestricted conjecture asks exactly for unbounded cardinalities. -/
theorem all_ge_four_iff_unbounded :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      (∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ Erdos213For n) :=
  Config.all_ge_four_iff_unbounded

/-- Its negation would supply a uniform bound, not merely a diameter-dependent bound. -/
theorem not_all_ge_four_iff_bounded :
    (¬ ∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      (∃ B : ℕ, ∀ n : ℕ, Erdos213For n → n ≤ B) :=
  Config.not_all_ge_four_iff_bounded

/-- Inversion makes it enough to exclude four collinear points instead of three. -/
theorem all_ge_four_iff_weak_unbounded :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      (∀ B : ℕ, ∃ S : Set ℝ², S.Finite ∧ B ≤ S.ncard ∧
        InversionReduction.WeakAdmissible S) :=
  InversionReduction.weak_sets_unbounded_iff_all_ge_four.symm

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
