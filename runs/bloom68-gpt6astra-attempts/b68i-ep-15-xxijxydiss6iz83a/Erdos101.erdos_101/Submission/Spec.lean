import FormalConjecturesUtil
import Submission.LineCounting
import Submission.AsymptoticCriterion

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

/-- The unconditional ordered-pair bound for the four-point lines of a finite set. -/
theorem linesWithPointsFor_four_bound (S : Set ℝ²) (hS : S.Finite) :
    12 * (linesWithPointsFor 4 S).ncard ≤ S.ncard * (S.ncard - 1) := by
  apply LineCounting.four_lines_bound S (linesWithPointsFor 4 S) hS
  · rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
    exact ⟨p, hp, q, hq, rfl⟩
  · intro L hL
    exact hL.2

/-- The family defining the extremal function is genuinely bounded in the naturals. -/
theorem four_point_counts_bddAbove (n : ℕ) :
    BddAbove {((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)} := by
  refine ⟨n * (n - 1) / 12, ?_⟩
  rintro x ⟨S, hcard, hfin, _, rfl⟩
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
  simpa [hcard, Nat.mul_comm] using linesWithPointsFor_four_bound S hfin

/-- Pair counting gives a quadratic bound, not the asserted little-o estimate. -/
theorem numLinesWithFourPointMax_bound (n : ℕ) :
    12 * numLinesWithFourPointMax n ≤ n * (n - 1) := by
  have h : numLinesWithFourPointMax n ≤ n * (n - 1) / 12 := by
    apply csSup_le'
    rintro x ⟨S, hcard, hfin, _, rfl⟩
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
    simpa [hcard, Nat.mul_comm] using linesWithPointsFor_four_bound S hfin
  simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mp h

/-- The exact uniform estimate needed to prove the conjecture. -/
theorem littleO_iff_uniform_bound :
    (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) ↔
      ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Set ℝ²,
        S.Finite → NonCollinearFor 5 S → N ≤ S.ncard →
          ((linesWithPointsFor 4 S).ncard : ℝ) ≤ c * (S.ncard : ℝ)^2 := by
  rw [show (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2) ↔
      ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ x ∈ {((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²)
          (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)},
          (x : ℝ) ≤ c * (n : ℝ)^2 from
    AsymptoticCriterion.isLittleO_sSup_iff _ four_point_counts_bddAbove]
  constructor
  · intro h c hc
    obtain ⟨N, hN⟩ := h c hc
    refine ⟨N, fun S hfin hnc hn => ?_⟩
    exact hN S.ncard hn _ ⟨S, rfl, hfin, hnc, rfl⟩
  · intro h c hc
    obtain ⟨N, hN⟩ := h c hc
    refine ⟨N, ?_⟩
    rintro n hn x ⟨S, hcard, hfin, hnc, rfl⟩
    simpa only [hcard] using hN S hfin hnc (by simpa only [hcard] using hn)

/-- The exact positive-density, unbounded-size family needed for a disproof. -/
theorem not_littleO_iff_uniform_counterexamples :
    ¬ (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ S : Set ℝ²,
        S.Finite ∧ NonCollinearFor 5 S ∧ N ≤ S.ncard ∧
          c * (S.ncard : ℝ)^2 < ((linesWithPointsFor 4 S).ncard : ℝ) := by
  rw [littleO_iff_uniform_bound]
  push Not
  rfl

/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

-- TODO(firsching): formalize other results from the additional material

end Erdos101

theorem Erdos101.erdos_101.disproof : ¬ (type_of% @Erdos101.erdos_101) := sorry
