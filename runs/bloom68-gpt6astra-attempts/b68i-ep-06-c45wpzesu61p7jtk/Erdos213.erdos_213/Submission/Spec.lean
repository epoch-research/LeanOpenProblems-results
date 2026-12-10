import FormalConjecturesUtil
import Submission.SevenPoint
import Submission.RationalScaling
import Submission.GeneralizedCircleCover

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

/-- The required properties are inherited by subsets of any prescribed smaller cardinality. -/
theorem Erdos213For.mono {m n : ℕ} (h : Erdos213For n) (hmn : m ≤ n) :
    Erdos213For m := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist⟩ := h
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (s := S)
    (by simpa only [hcard] using hmn)
  refine ⟨T, hfin.subset hTS, hTcard, Set.Triplewise.mono hTS htri, ?_, ?_⟩
  · intro Q hQ
    exact hcircle Q ⟨hQ.1.trans hTS, hQ.2⟩
  · intro a ha b hb hab
    exact hdist (hTS ha) (hTS hb) hab

/-- The exact seven-point certificate, independent of the conjecture below. -/
theorem erdos213For_seven : Erdos213For 7 :=
  Erdos213Seven.exists_seven

/-- In particular, all cardinalities at most seven are established unconditionally. -/
theorem erdos213For_of_le_seven {n : ℕ} (hn : n ≤ 7) : Erdos213For n :=
  erdos213For_seven.mono hn

/-- A counterexample to the existence predicate must have at least eight points. -/
theorem eight_le_of_not_erdos213For {n : ℕ} (h : ¬ Erdos213For n) : 8 ≤ n := by
  by_contra hn
  exact h (erdos213For_of_le_seven (by omega))

/-- For finite configurations, allowing rational distances gives exactly the same
existence problem: a positive integer dilation clears all denominators at once. -/
theorem erdos213For_iff_rational (n : ℕ) :
    Erdos213For n ↔ ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
      NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
      S.Pairwise (fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ)) := by
  constructor
  · rintro ⟨S, hfin, hcard, htri, hcircle, hdist⟩
    refine ⟨S, hfin, hcard, htri, hcircle, ?_⟩
    intro p hp q hq hpq
    obtain ⟨z, hz⟩ := hdist hp hq hpq
    exact ⟨(z : ℚ), by simpa only [Rat.cast_intCast] using hz⟩
  · rintro ⟨S, hfin, hcard, htri, hcircle, hdist⟩
    obtain ⟨T, hTfin, hTcard, hTtri, hTcircle, hTdist⟩ :=
      RationalScaling.exists_integral_same_card hfin hdist htri hcircle
    exact ⟨T, hTfin, hTcard.trans hcard, hTtri, hTcircle, hTdist⟩

/-- Failure of the arbitrary-cardinality statement is equivalent to a uniform bound.
This equivalence does not assert that such a bound exists. -/
theorem not_all_iff_uniform_bound :
    (¬ ∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∃ N : ℕ, ∀ n : ℕ, Erdos213For n → n ≤ N := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨n, _, hn⟩ := h
    refine ⟨n, fun m hm => ?_⟩
    by_contra hmn
    exact hn (hm.mono (by omega))
  · rintro ⟨N, hN⟩ h
    have hlarge := hN (N + 4) (h (N + 4) (by omega))
    omega

/-- A uniform general-position bound is equivalent to a uniform line/circle
covering bound for all finite integral-distance sets, without general-position assumptions. -/
theorem uniform_bound_iff_uniform_cover :
    (∃ N : ℕ, ∀ n : ℕ, Erdos213For n → n ≤ N) ↔
      ∃ M : ℕ, ∀ S : Set ℝ², S.Finite →
        S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) →
        GeneralizedCircleCover.CoveredBy S M := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N + N ^ 2 + N ^ 3, fun S hfin hdist => ?_⟩
    apply GeneralizedCircleCover.coveredBy_of_good_subsets_bounded hfin
    intro T hTS hT
    apply hN T.ncard
    exact ⟨T, hfin.subset hTS, rfl, hT.1,
      fun Q hQ => hT.2 Q hQ.1 hQ.2, Set.Pairwise.mono hTS hdist⟩
  · rintro ⟨M, hM⟩
    refine ⟨3 * M, ?_⟩
    rintro n ⟨S, hfin, hcard, htri, hcircle, hdist⟩
    have hgood : GeneralizedCircleCover.Good S :=
      ⟨htri, fun Q hQ hQcard => hcircle Q ⟨hQ, hQcard⟩⟩
    simpa only [hcard] using
      GeneralizedCircleCover.ncard_le_of_coveredBy hgood (hM S hfin hdist)

/-- An exact reformulation of the negative direction; the uniform covering bound
on the right is not asserted here. -/
theorem not_all_iff_uniform_cover :
    (¬ ∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∃ M : ℕ, ∀ S : Set ℝ², S.Finite →
        S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) →
        GeneralizedCircleCover.CoveredBy S M :=
  not_all_iff_uniform_bound.trans uniform_bound_iff_uniform_cover

/-- An exact reformulation of the positive direction: it suffices to find finite
integral-distance sets whose line/circle covering numbers are unbounded. -/
theorem all_iff_unbounded_cover :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∀ M : ℕ, ∃ S : Set ℝ², S.Finite ∧
        S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) ∧
        ¬ GeneralizedCircleCover.CoveredBy S M := by
  constructor
  · intro h M
    obtain ⟨S, hfin, hcard, htri, hcircle, hdist⟩ := h (3 * M + 4) (by omega)
    refine ⟨S, hfin, hdist, ?_⟩
    intro hcover
    have hgood : GeneralizedCircleCover.Good S :=
      ⟨htri, fun Q hQ hQcard => hcircle Q ⟨hQ, hQcard⟩⟩
    have hbound := GeneralizedCircleCover.ncard_le_of_coveredBy hgood hcover
    omega
  · intro h n hn
    by_contra hnot
    have hneg : ¬ ∀ m : ℕ, m ≥ 4 → Erdos213For m := fun hall => hnot (hall n hn)
    obtain ⟨M, hM⟩ := not_all_iff_uniform_cover.mp hneg
    obtain ⟨S, hfin, hdist, hno⟩ := h M
    exact hno (hM S hfin hdist)

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
