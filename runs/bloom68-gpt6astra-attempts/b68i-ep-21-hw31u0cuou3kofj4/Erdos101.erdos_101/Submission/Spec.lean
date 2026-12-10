import FormalConjecturesUtil
import Submission.LineCounting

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

/-- The family of lines determined by a finite point set is finite. -/
theorem linesWithPointsFor_finite (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    (linesWithPointsFor k S).Finite :=
  LineCounting.countedLines_finite ℝ k S hS

/-- Four-point lines use disjoint sets of twelve distinct ordered pairs. -/
theorem linesWithFourPoints_pair_bound (S : Set ℝ²) (hS : S.Finite) :
    12 * (linesWithPointsFor 4 S).ncard ≤ S.ncard * (S.ncard - 1) :=
  LineCounting.four_point_line_bound ℝ S hS

/-- The set of candidate counts in the definition of the maximum is bounded. -/
theorem fourPoint_candidateCounts_bddAbove (n : ℕ) :
    BddAbove {((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)} := by
  refine ⟨n * (n - 1) / 12, ?_⟩
  rintro m ⟨S, hn, hS, hnc, rfl⟩
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
    (by simpa [hn, Nat.mul_comm] using linesWithFourPoints_pair_bound S hS)

/-- The elementary quadratic bound on the extremal function. This is not a little-o bound. -/
theorem numLinesWithFourPointMax_pair_bound (n : ℕ) :
    12 * numLinesWithFourPointMax n ≤ n * (n - 1) := by
  have hmax : numLinesWithFourPointMax n ≤ n * (n - 1) / 12 := by
    unfold numLinesWithFourPointMax
    apply csSup_le'
    rintro m ⟨S, hn, hS, hnc, rfl⟩
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
      (by simpa [hn, Nat.mul_comm] using linesWithFourPoints_pair_bound S hS)
  simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mp hmax

/-- Every admissible configuration is bounded by the extremal function. -/
theorem linesWithFourPoints_le_max (S : Set ℝ²) (hS : S.Finite)
    (hnc : NonCollinearFor 5 S) :
    (linesWithPointsFor 4 S).ncard ≤ numLinesWithFourPointMax S.ncard := by
  exact le_csSup (fourPoint_candidateCounts_bddAbove S.ncard) ⟨S, rfl, hS, hnc, rfl⟩

/-- The precise uniform geometric estimate needed for the conjecture. -/
theorem erdos_101_iff_uniform_bound :
    ((fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ S : Set ℝ²,
      S.Finite → NonCollinearFor 5 S → N ≤ S.ncard →
      ((linesWithPointsFor 4 S).ncard : ℝ) ≤ ε * (S.ncard : ℝ)^2 := by
  have hquant :
      ((fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
        (fun n => (n : ℝ)^2)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (numLinesWithFourPointMax n : ℝ) ≤ ε * (n : ℝ)^2 := by
    simp [isLittleO_iff, eventually_atTop]
  rw [hquant]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun S hS hnc hn => ?_⟩
    exact (Nat.cast_le.mpr (linesWithFourPoints_le_max S hS hnc)).trans (hN S.ncard hn)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    let A : Set ℕ := {((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}
    have hmax : numLinesWithFourPointMax n = sSup A := rfl
    rcases A.eq_empty_or_nonempty with hA | hA
    · rw [hmax, hA]
      simpa using mul_nonneg hε.le (sq_nonneg (n : ℝ))
    · have hm : numLinesWithFourPointMax n ∈ A := by
        rw [hmax]
        exact Nat.sSup_mem hA (fourPoint_candidateCounts_bddAbove n)
      obtain ⟨S, hcard, hS, hnc, hcount⟩ := hm
      have hb := hN S hS hnc (by simpa [hcard] using hn)
      simpa [hcount, hcard] using hb

/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

-- TODO(firsching): formalize other results from the additional material

end Erdos101

theorem Erdos101.erdos_101.disproof : ¬ (type_of% @Erdos101.erdos_101) := sorry
