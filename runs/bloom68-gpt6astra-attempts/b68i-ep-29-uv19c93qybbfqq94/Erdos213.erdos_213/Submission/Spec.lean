import FormalConjecturesUtil
import Submission.SevenPoints
import Submission.RationalScaling
import Submission.FiniteFieldBound
import Submission.PrimeReduction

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

/-- For finite configurations, rational distances and integer distances give the same
existence problem: a positive common denominator scales the former to the latter. -/
theorem erdos213For_iff_rational (n : ℕ) :
    Erdos213For n ↔ ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun p q => dist p q ∈ Set.range Rat.cast) := by
  constructor
  · rintro ⟨S, hfin, hcard, htri, hcircle, hdist⟩
    refine ⟨S, hfin, hcard, htri, hcircle, ?_⟩
    intro p hp q hq hpq
    obtain ⟨z, hz⟩ := hdist hp hq hpq
    exact ⟨(z : ℚ), by simpa using hz⟩
  · rintro ⟨S, hfin, hcard, htri, hcircle, hdist⟩
    obtain ⟨T, hTfin, hTcard, hTtri, hTcircle, hTdist⟩ :=
      Config.integral_of_rational hfin htri hcircle hdist
    exact ⟨T, hTfin, hTcard.trans hcard, hTtri, hTcircle, hTdist⟩

/-- The existence property is inherited by smaller cardinalities. -/
theorem Erdos213For.mono {m n : ℕ} (hn : Erdos213For n) (hmn : m ≤ n) :
    Erdos213For m := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist⟩ := hn
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (hcard ▸ hmn)
  refine ⟨T, hfin.subset hTS, hTcard, ?_, ?_, ?_⟩
  · exact Set.Triplewise.mono hTS htri
  · rintro Q ⟨hQT, hQcard⟩
    exact hcircle Q ⟨hQT.trans hTS, hQcard⟩
  · exact Set.Pairwise.mono hTS hdist

/-- The published integer-coordinate seven-point configuration. -/
theorem erdos213For_seven : Erdos213For 7 := SevenPoints.exists_seven

/-- All cases through seven follow from the checked seven-point configuration. -/
theorem erdos213For_of_le_seven {n : ℕ} (hn : n ≤ 7) : Erdos213For n :=
  erdos213For_seven.mono hn

/-- After the known finite cases, the unresolved assertion starts at eight. -/
theorem conjecture_iff_ge_eight :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔ (∀ n : ℕ, n ≥ 8 → Erdos213For n) := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n _
    by_cases hn : n ≤ 7
    · exact erdos213For_of_le_seven hn
    · exact h n (by omega)

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
