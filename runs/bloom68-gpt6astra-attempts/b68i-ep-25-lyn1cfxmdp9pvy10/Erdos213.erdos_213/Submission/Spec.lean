import FormalConjecturesUtil
import Submission.FiniteWitness
import Submission.RationalReduction
import Submission.QuadraticModel
import Submission.MedianConstruction
import Submission.SquareClassRamsey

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

/-- Clearing finitely many denominators gives the equivalent rational-distance formulation. -/
theorem erdos213For_iff_rationalConfiguration (n : ℕ) :
    Erdos213For n ↔ RationalConfiguration n :=
  (rationalConfiguration_iff_integral n).symm

/-- For at least three points, the geometric predicate is equivalent to finite
integer arrays satisfying square-distance and nonzero-determinant conditions. -/
theorem erdos213For_iff_quadraticCertificate (n : ℕ) (hn : 3 ≤ n) :
    Erdos213For n ↔ Nonempty (QuadraticModel.Certificate n) :=
  QuadraticModel.integral_iff_certificate n hn

/-- Passing to a subset preserves every condition in the conjecture. -/
theorem Erdos213For.mono {m n : ℕ} (hn : Erdos213For n) (hmn : m ≤ n) :
    Erdos213For m := by
  rcases hn with ⟨S, hS, hcard, hline, hcircle, hdist⟩
  have hmS : m ≤ S.ncard := by simpa only [hcard] using hmn
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq hmS
  refine ⟨T, hS.subset hTS, hTcard, ?_, ?_, ?_⟩
  · exact Set.Triplewise.mono hTS hline
  · intro Q hQ
    exact hcircle Q ⟨hQ.1.trans hTS, hQ.2⟩
  · exact hdist.mono hTS

/-- The published seven-point configuration satisfies the precise predicate used here. -/
theorem erdos213For_seven : Erdos213For 7 := FiniteWitness.exists_seven

/-- Certified finite cases, including all four cardinalities from four through seven. -/
theorem erdos213For_of_le_seven {n : ℕ} (hn : n ≤ 7) : Erdos213For n :=
  erdos213For_seven.mono hn

/-- A uniform finite palette of rational multiples of positive factors is an
equivalent global existence condition. Neither side is asserted here. -/
theorem erdos213_iff_unboundedFinitePalette :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∃ c : ℕ, 0 < c ∧ SquareClassRamsey.UnboundedFinitePalette c := by
  rw [SquareClassRamsey.unbounded_finite_palette_iff]
  constructor
  · intro h n
    apply (erdos213For_iff_rationalConfiguration n).mp
    by_cases hn : 4 ≤ n
    · exact h n hn
    · exact erdos213For_of_le_seven (by omega)
  · intro h n _
    exact (erdos213For_iff_rationalConfiguration n).mpr (h n)

/-- A negative resolution is exactly a missing quadratic certificate at some
cardinality at least eight. This equivalence does not assert such a failure. -/
theorem not_erdos213_iff_missing_certificate :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∃ n : ℕ, 8 ≤ n ∧ ¬ Nonempty (QuadraticModel.Certificate n) := by
  constructor
  · intro h
    push_neg at h
    obtain ⟨n, _, hno⟩ := h
    have hn : 8 ≤ n := by
      by_contra hlt
      exact hno (erdos213For_of_le_seven (by omega))
    refine ⟨n, hn, ?_⟩
    intro hc
    exact hno ((erdos213For_iff_quadraticCertificate n (by omega)).mpr hc)
  · rintro ⟨n, hn, hno⟩ h
    exact hno ((erdos213For_iff_quadraticCertificate n (by omega)).mp
      (h n (by omega)))

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
