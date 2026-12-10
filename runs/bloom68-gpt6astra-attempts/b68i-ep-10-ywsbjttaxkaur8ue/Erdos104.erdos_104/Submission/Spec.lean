import FormalConjecturesUtil
import Submission.CircleCounting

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

/-- The elementary pair-counting bound; it does not give the conjectured little-o estimate. -/
lemma unitCircleCount_bound (P : Finset ℝ²) :
    3 * unitCircleCount P ≤ P.card * (P.card - 1) :=
  Erdos104Counting.unit_circle_count_bound P

lemma possibleUnitCircleCounts_nonempty (n : ℕ) :
    (possibleUnitCircleCounts n).Nonempty := by
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² n
  exact ⟨unitCircleCount P, P, hP, rfl⟩

lemma possibleUnitCircleCounts_bddAbove (n : ℕ) :
    BddAbove (possibleUnitCircleCounts n) := by
  refine ⟨n * (n - 1), ?_⟩
  rintro k ⟨P, hP, rfl⟩
  have h := unitCircleCount_bound P
  rw [hP] at h
  omega

lemma maxUnitCircleCount_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = maxUnitCircleCount n :=
  Nat.sSup_mem (possibleUnitCircleCounts_nonempty n) (possibleUnitCircleCounts_bddAbove n)

lemma unitCircleCount_le_max (P : Finset ℝ²) :
    unitCircleCount P ≤ maxUnitCircleCount P.card :=
  le_csSup (possibleUnitCircleCounts_bddAbove P.card) ⟨P, rfl, rfl⟩

lemma maxUnitCircleCount_bound (n : ℕ) :
    3 * maxUnitCircleCount n ≤ n * (n - 1) := by
  obtain ⟨P, hP, hcount⟩ := maxUnitCircleCount_attained n
  simpa only [hP, hcount] using unitCircleCount_bound P

/-- An exact reduction to a bound uniform over all finite configurations. -/
lemma littleO_iff_uniform_estimate :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → (unitCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Asymptotics.isLittleO_iff.mp h) hε)
    refine ⟨N, fun P hP => ?_⟩
    have hbound : (maxUnitCircleCount P.card : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
      have hmax : (0 : ℝ) ≤ (maxUnitCircleCount P.card : ℝ) := Nat.cast_nonneg _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hmax,
        abs_of_nonneg (sq_nonneg (P.card : ℝ))] using hN P.card hP
    exact (Nat.cast_le.mpr (unitCircleCount_le_max P)).trans hbound
  · intro h
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨P, hP, hcount⟩ := maxUnitCircleCount_attained n
    have hh := hN P (by simpa only [hP] using hn)
    rw [hP, hcount] at hh
    have hmax : (0 : ℝ) ≤ (maxUnitCircleCount n : ℝ) := Nat.cast_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hmax,
      abs_of_nonneg (sq_nonneg (n : ℝ))] using hh

/--
Given $n$ points in $\mathbb{R}^2$ the number of distinct unit circles containing at least three points is $o(n^2)$.
-/
theorem erdos_104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end Erdos104

theorem Erdos104.erdos_104.disproof : ¬ (type_of% @Erdos104.erdos_104) := sorry
