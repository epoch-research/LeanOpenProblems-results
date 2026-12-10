import FormalConjecturesUtil
import Submission.SevenPoints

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

/-- The published seven-point example and its subsets establish these finite cases. -/
theorem erdos213For_of_le_seven (n : ℕ) (hn : n ≤ 7) : Erdos213For n :=
  Erdos213Aux.integral_distance_example_of_le_seven n hn

/-- Taking a subset preserves all three geometric and arithmetic requirements. -/
theorem Erdos213For.mono {m n : ℕ} (hn : Erdos213For n) (hmn : m ≤ n) :
    Erdos213For m := by
  obtain ⟨S, hfin, hcard, htri, hcirc, hdist⟩ := hn
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (hcard ▸ hmn)
  refine ⟨T, hfin.subset hTS, hTcard, htri.mono hTS, ?_, hdist.mono hTS⟩
  intro Q hQ
  exact hcirc Q ⟨hQ.1.trans hTS, hQ.2⟩

/-- The verified finite cases leave precisely the cardinalities at least eight. -/
theorem large_cases_iff :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔ (∀ n : ℕ, n ≥ 8 → Erdos213For n) := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n _
    by_cases hn : n ≤ 7
    · exact erdos213For_of_le_seven n hn
    · exact h n (by omega)

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
