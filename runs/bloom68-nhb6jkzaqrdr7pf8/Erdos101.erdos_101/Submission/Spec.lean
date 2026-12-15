import FormalConjecturesUtil
import Submission.Geometry2D

/-!
# Erdős Problem 101

*Reference:* [erdosproblems.com/101](https://www.erdosproblems.com/101)
-/

namespace Erdos101

open EuclideanGeometry Filter Asymptotics

/--
The set of lines in $\mathbb{R}^2$ containing exactly $k$ points from a given set $S$.
-/
noncomputable def linesWithPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

/--
The maximum number of lines containing exactly $4$ points among all sets $S$ of $n$
points in $\mathbb{R}^2$ satisfying the condition that no five points are collinear.
-/
noncomputable def numLinesWithFourPointMax (n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}

/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  refine isLittleO_of_orderedQuadrupleFamily_bound numLinesWithFourPointMax (fun n b hb ↦ ?_)
    orderedQuadrupleFamily_card_bound
  apply nat_sSup_le
  rintro m ⟨S, hS_card, hS_fin, hS5, rfl⟩
  obtain ⟨p_of, hp_inj, hp_range, hp_mono⟩ := exists_lex_order_iso hS_fin hS_card
  obtain ⟨F, hF_card⟩ := exists_ordered_quadruple_family p_of hp_inj hp_range
    (linesWithPointsFor 4 S) (fun L hL ↦ by
      rcases hL with ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩
      exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩)
  rw [← hF_card]
  exact hb S hS_card hS_fin hS5 p_of hp_mono hp_range F

-- TODO(firsching): formalize other results from the additional material

end Erdos101

theorem Erdos101.erdos_101.disproof : ¬ (type_of% @Erdos101.erdos_101) := sorry
