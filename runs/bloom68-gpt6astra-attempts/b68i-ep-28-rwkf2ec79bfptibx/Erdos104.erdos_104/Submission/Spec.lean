import FormalConjecturesUtil
import Submission.Counting

/-!
# Erdős Problem 104

*References:*
- [erdosproblems.com/104](https://www.erdosproblems.com/104)
- [El84] Elekes, G., *{$n$} points in the plane can determine $n^{3/2}$ unit circles*. Combinatorica
  (1984), 131.
- [Er75h] Erdős, P., *Some problems on elementary geometry*. Austral. Math. Soc. Gaz. (1975), 2-3.
- [Er81d] Erdős, P., *Some applications of graph theory and combinatorial methods to number theory
  and geometry*. Algebraic methods in graph theory, Vol. I, II (Szeged, 1978) (1981), 137-148.
- [Er92e] Erdős, Pál, *Some Unsolved problems in Geometry, Number Theory and Combinatorics*. Eureka
  (1992), 44-48.
- [HaMe86] Harborth, Heiko and Mengersen, Ingrid, *Point sets with many unit circles*. Discrete
  Math. (1986), 193--197.
-/

open Filter
open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- The number of distinct unit circles containing at least three points of `P`. -/
noncomputable def unitCircleCount (P : Finset ℝ²) : ℕ :=
  Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

/-- The set of unit-circle counts attained by configurations of `n` points in the plane. -/
noncomputable def possibleUnitCircleCounts (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = k}

/-- The maximum number of qualifying unit circles attained by a configuration of `n` points. -/
noncomputable def maxUnitCircleCount (n : ℕ) : ℕ :=
  sSup (possibleUnitCircleCounts n)

/- ## Bridges to the literal counting definitions -/

/-- The auxiliary finite-filter definition describes exactly the circles in the specification. -/
lemma richUnitSpheres_eq_qualifyingUnitCircles (P : Finset ℝ²) :
    Counting.richUnitSpheres P =
      {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} := by
  ext s
  exact Counting.mem_richUnitSpheres_iff P s

/-- The literal set counted by `unitCircleCount` is finite. -/
lemma qualifyingUnitCircles_finite (P : Finset ℝ²) :
    {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}.Finite := by
  rw [← richUnitSpheres_eq_qualifyingUnitCircles]
  exact Counting.richUnitSpheres_finite P

/-- Compatibility of the two unit-circle counts. -/
lemma unitCircleCount_eq_ncard_richUnitSpheres (P : Finset ℝ²) :
    unitCircleCount P = (Counting.richUnitSpheres P).ncard := by
  rw [unitCircleCount, ← richUnitSpheres_eq_qualifyingUnitCircles]

/-- Compatibility of the two sets of possible counts. -/
lemma possibleUnitCircleCounts_eq_possibleCounts (n : ℕ) :
    possibleUnitCircleCounts n = Counting.possibleCounts n := by
  ext k
  simp only [possibleUnitCircleCounts, Counting.possibleCounts, Set.mem_ofPred_eq,
    unitCircleCount_eq_ncard_richUnitSpheres]

/-- Compatibility of the natural supremum with the auxiliary definition. -/
lemma maxUnitCircleCount_eq_sSup_possibleCounts (n : ℕ) :
    maxUnitCircleCount n = sSup (Counting.possibleCounts n) := by
  rw [maxUnitCircleCount, possibleUnitCircleCounts_eq_possibleCounts]

/-- The strong elementary pair-counting bound for the specified count. -/
lemma three_mul_unitCircleCount_le (P : Finset ℝ²) :
    3 * unitCircleCount P ≤ P.card * (P.card - 1) := by
  rw [unitCircleCount_eq_ncard_richUnitSpheres]
  exact Counting.three_mul_ncard_richUnitSpheres_le P

lemma possibleUnitCircleCounts_nonempty (n : ℕ) :
    (possibleUnitCircleCounts n).Nonempty := by
  rw [possibleUnitCircleCounts_eq_possibleCounts]
  exact Counting.possibleCounts_nonempty n

lemma possibleUnitCircleCounts_bddAbove (n : ℕ) :
    BddAbove (possibleUnitCircleCounts n) := by
  rw [possibleUnitCircleCounts_eq_possibleCounts]
  exact Counting.possibleCounts_bddAbove n

lemma possibleUnitCircleCounts_finite (n : ℕ) :
    (possibleUnitCircleCounts n).Finite := by
  rw [possibleUnitCircleCounts_eq_possibleCounts]
  exact Counting.possibleCounts_finite n

/-- The specified natural supremum is attained, including at small cardinalities. -/
lemma maxUnitCircleCount_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = maxUnitCircleCount n := by
  simpa only [unitCircleCount_eq_ncard_richUnitSpheres,
    maxUnitCircleCount_eq_sSup_possibleCounts] using Counting.sSup_possibleCounts_attained n

/-- Every configuration is bounded by the extremal count at its own cardinality. -/
lemma unitCircleCount_le_maxUnitCircleCount (P : Finset ℝ²) :
    unitCircleCount P ≤ maxUnitCircleCount P.card := by
  rw [unitCircleCount_eq_ncard_richUnitSpheres, maxUnitCircleCount_eq_sSup_possibleCounts]
  exact Counting.ncard_richUnitSpheres_le_sSup P

/-- The pair-counting bound also holds for the attained maximum. -/
lemma three_mul_maxUnitCircleCount_le (n : ℕ) :
    3 * maxUnitCircleCount n ≤ n * (n - 1) := by
  rw [maxUnitCircleCount_eq_sSup_possibleCounts]
  exact Counting.three_mul_sSup_possibleCounts_le n

/-- The little-o statement is exactly a bound uniform over all sufficiently large finite sets.

This is only a reformulation: neither side of the equivalence is proved here.
The reverse implication uses a configuration attaining the natural supremum.
-/
lemma maxUnitCircleCount_isLittleO_iff_uniform :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → (unitCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h hε)
    refine ⟨N, fun P hP => ?_⟩
    have hmax : (maxUnitCircleCount P.card : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg (maxUnitCircleCount P.card) : (0 : ℝ) ≤ _),
        abs_of_nonneg (sq_nonneg (P.card : ℝ))] using hN P.card hP
    exact (Nat.cast_le.mpr (unitCircleCount_le_maxUnitCircleCount P)).trans hmax
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨P, hP, hmax⟩ := maxUnitCircleCount_attained n
    have hbound := hN P (hP.symm ▸ hn)
    rw [hP, hmax] at hbound
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (maxUnitCircleCount n) : (0 : ℝ) ≤ _),
      abs_of_nonneg (sq_nonneg (n : ℝ))] using hbound

/-- Failure of the conjectured estimate is equivalent to arbitrarily large quadratic witnesses. -/
lemma not_isLittleO_iff_quadratic_witnesses :
    (¬ ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2))) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ P : Finset ℝ²,
      N ≤ P.card ∧ ε * (P.card : ℝ) ^ 2 < (unitCircleCount P : ℝ) := by
  rw [maxUnitCircleCount_isLittleO_iff_uniform]
  push Not
  rfl

/-- An arbitrarily large family with a fixed positive quadratic lower bound would disprove the estimate. -/
lemma not_isLittleO_of_quadratic_family
    (ε : ℝ) (hε : 0 < ε)
    (h : ∀ N : ℕ, ∃ P : Finset ℝ²,
      N ≤ P.card ∧ ε * (P.card : ℝ) ^ 2 ≤ (unitCircleCount P : ℝ)) :
    ¬ ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) := by
  apply not_isLittleO_iff_quadratic_witnesses.mpr
  refine ⟨ε / 2, by positivity, fun N => ?_⟩
  obtain ⟨P, hP, hbound⟩ := h (N + 1)
  refine ⟨P, by omega, ?_⟩
  have hc : (0 : ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
  have hs : (0 : ℝ) < (P.card : ℝ) ^ 2 := sq_pos_of_pos hc
  have hp : (0 : ℝ) < ε * (P.card : ℝ) ^ 2 := mul_pos hε hs
  nlinarith

/--
Given $n$ points in $\mathbb{R}^2$ the number of distinct unit circles containing at least three points is $o(n^2)$.
-/
theorem erdos_104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end Erdos104

theorem Erdos104.erdos_104.disproof : ¬ (type_of% @Erdos104.erdos_104) := sorry
