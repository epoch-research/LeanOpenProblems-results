import FormalConjecturesUtil
import Submission.Certificate
import Submission.Normalization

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

/-- The known seven-point certificate also supplies every smaller cardinality. -/
theorem erdos213For_le_seven (n : ℕ) (hn : n ≤ 7) : Erdos213For n :=
  Erdos213Certificate.exists_le_seven n hn

/-- The required properties are inherited by subsets of a specified size. -/
theorem Erdos213For.of_le {m n : ℕ} (hn : Erdos213For n) (hmn : m ≤ n) :
    Erdos213For m :=
  Erdos213Certificate.ExistsConfiguration.of_le hn hmn

/-- For at least three points, the geometric existence problem is exactly an
arithmetic existence problem over rational numbers and natural distances. -/
theorem erdos213For_iff_exactCertificate {n : ℕ} (hn : 3 ≤ n) :
    Erdos213For n ↔
      ∃ (D : ℚ) (p : Fin n → Erdos213Certificate.RationalPoint)
        (d : Fin n → Fin n → ℕ), Erdos213Certificate.ExactCertificate D p d :=
  Erdos213Certificate.existsConfiguration_iff_exactCertificate hn

/-- The unrestricted conjecture is equivalent to the arithmetic tail starting at
8. The smaller cases are supplied by the exact seven-point certificate. This
reduction does not assert that the tail holds or fails. -/
theorem erdos213_iff_exactCertificate_tail :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∀ n : ℕ, n ≥ 8 →
        ∃ (D : ℚ) (p : Fin n → Erdos213Certificate.RationalPoint)
          (d : Fin n → Fin n → ℕ), Erdos213Certificate.ExactCertificate D p d := by
  constructor
  · intro h n hn
    exact (erdos213For_iff_exactCertificate (by omega)).mp (h n (by omega))
  · intro h n hn
    by_cases hn7 : n ≤ 7
    · exact erdos213For_le_seven n hn7
    · exact (erdos213For_iff_exactCertificate (by omega)).mpr (h n (by omega))

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
