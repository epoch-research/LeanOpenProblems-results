import FormalConjecturesUtil
import Submission.Counting
import Submission.ExactThree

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

/-- The elementary pair-counting upper bound. -/
theorem unitCircleCount_quadratic (P : Finset ℝ²) :
    3 * unitCircleCount P ≤ P.card * (P.card - 1) :=
  Erdos104Structure.three_mul_count_le_card_mul_pred P

/-- The maximum is attained, so it obeys the same upper bound. -/
theorem maxUnitCircleCount_quadratic (n : ℕ) :
    3 * maxUnitCircleCount n ≤ n * (n - 1) :=
  Erdos104Structure.three_mul_supremum_le_mul_pred n

/-- A uniform reformulation of the desired little-o estimate. -/
theorem maxUnitCircleCount_isLittleO_iff :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → (unitCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2 :=
  Erdos104Structure.formulation_iff_uniform_bound

/-- The full conjecture is equivalent to the uniform bound for circles containing
exactly three configuration points. This equivalence does not prove that bound. -/
theorem maxUnitCircleCount_isLittleO_iff_exactly_three :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card →
        ({s : Sphere ℝ² | s.radius = 1 ∧
          {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3}.ncard : ℝ) ≤
        ε * (P.card : ℝ) ^ 2 := by
  have hcount (P : Finset ℝ²) :
      (Erdos104Structure.boundedCircles P 3).card =
        {s : Sphere ℝ² | s.radius = 1 ∧
          {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3}.ncard := by
    have heq : (Erdos104Structure.boundedCircles P 3 : Set (Sphere ℝ²)) =
        {s : Sphere ℝ² | s.radius = 1 ∧
          {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3} := by
      ext s
      simp only [Finset.mem_coe, Erdos104Structure.mem_boundedCircles_three,
        Erdos104Structure.card_pointsOn, Set.mem_ofPred_eq]
    rw [← heq, Set.ncard_coe_finset]
  simpa only [hcount, maxUnitCircleCount, possibleUnitCircleCounts, unitCircleCount,
    Erdos104Structure.possible, Erdos104Structure.circles] using
    Erdos104Structure.formulation_iff_exactThree

/-- A counterexample requires one fixed positive density at arbitrarily large
cardinalities; isolated finite examples do not suffice. -/
theorem not_isLittleO_iff_exactThree_witnesses :
    (¬ ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2))) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ P : Finset ℝ²,
      N ≤ P.card ∧ ε * (P.card : ℝ) ^ 2 <
        ({s : Sphere ℝ² | s.radius = 1 ∧
          {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3}.ncard : ℝ) := by
  classical
  rw [maxUnitCircleCount_isLittleO_iff_exactly_three]
  simp only [not_forall, not_exists, not_le, exists_prop]

/-- The same counterexample criterion with a sequence of actual configurations.
This is an equivalence only, not the existence of such a sequence. -/
theorem not_isLittleO_iff_exactThree_sequence :
    (¬ ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2))) ↔
    ∃ (ε : ℝ) (P : ℕ → Finset ℝ²), 0 < ε ∧ ∀ N : ℕ,
      N ≤ (P N).card ∧ ε * ((P N).card : ℝ) ^ 2 <
        ({s : Sphere ℝ² | s.radius = 1 ∧
          {p ∈ (P N : Set ℝ²) | p ∈ s}.ncard = 3}.ncard : ℝ) := by
  classical
  rw [not_isLittleO_iff_exactThree_witnesses]
  constructor
  · rintro ⟨ε, hε, h⟩
    choose P hP using h
    exact ⟨ε, P, hε, hP⟩
  · rintro ⟨ε, P, hε, hP⟩
    exact ⟨ε, hε, fun N => ⟨P N, hP N⟩⟩


/--
Given $n$ points in $\mathbb{R}^2$ the number of distinct unit circles containing at least three points is $o(n^2)$.
-/
theorem erdos_104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end Erdos104

theorem Erdos104.erdos_104.disproof : ¬ (type_of% @Erdos104.erdos_104) := sorry
