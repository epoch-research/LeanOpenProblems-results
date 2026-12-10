import Submission.CoordinateCertificates
import Submission.FiniteConfigurations

/-!
# A seven-point integral-distance configuration

This file certifies an explicit seven-point example using integer arithmetic.
It does not assert the existence of configurations of unbounded size.
The coordinates are from Kurz, Noll, Rathbun, and Simmons, arXiv:1312.2318.
-/

open EuclideanGeometry
open Erdos213.Certificate

namespace Erdos213.KnownCases

/-- The coordinates of a seven-point configuration. -/
def sevenCoordinates : Fin 7 → ℤ × ℤ :=
  ![(0, 0),
    (374400, -2230800),
    (1081600, -1488240),
    (-453024, -1630200),
    (426725, -1630200),
    (569088, -1291680),
    (-439040, -1308720)]

/-- Its exact nonnegative integral distances. -/
def sevenLengths : Fin 7 → Fin 7 → ℤ :=
  ![![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400],
    ![2262000, 0, 1025440, 1022424, 602875, 959088, 1229600],
    ![1839760, 1025440, 0, 1541176, 670085, 548912, 1531200],
    ![1691976, 1022424, 1541176, 0, 879749, 1076712, 321784],
    ![1685125, 602875, 670085, 879749, 0, 367237, 923525],
    ![1411488, 959088, 548912, 1076712, 367237, 0, 1008272],
    ![1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]]

set_option maxRecDepth 10000 in
lemma seven_injective : Function.Injective sevenCoordinates := by
  decide +kernel

set_option maxRecDepth 10000 in
lemma seven_triple : TripleNondegenerate sevenCoordinates := by
  decide +kernel

set_option maxRecDepth 10000 in
lemma seven_quadruple : QuadrupleNondegenerate sevenCoordinates := by
  decide +kernel

set_option maxRecDepth 10000 in
lemma seven_distances : IntegerDistances sevenCoordinates sevenLengths := by
  decide +kernel

/-- A fully verified seven-point example, stated in the original set-theoretic form. -/
theorem exists_seven : ∃ S : Set ℝ², S.Finite ∧ S.ncard = 7 ∧
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  exact ⟨Set.range (fun i => intPoint (sevenCoordinates i)),
    certify_int_range sevenCoordinates sevenLengths seven_injective
      seven_triple seven_quadruple seven_distances⟩

/-- Taking subsets supplies all cardinalities up to seven. -/
theorem exists_at_most_seven (n : ℕ) (hn : n ≤ 7) : Config.Exists n :=
  Config.exists_of_le exists_seven hn

/-- The seven-point certificate isolates the still-unresolved cardinalities. -/
theorem all_ge_four_iff_all_ge_eight :
    (∀ n : ℕ, 4 ≤ n → Config.Exists n) ↔
      (∀ n : ℕ, 8 ≤ n → Config.Exists n) := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n _
    by_cases hn : n ≤ 7
    · exact exists_at_most_seven n hn
    · exact h n (by omega)

end Erdos213.KnownCases
