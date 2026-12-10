import FormalConjecturesUtil
import Submission.Counting
import Submission.Reduction
import Submission.Sampling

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

/-- Qualifying unit circles form a finite set. -/
theorem qualifying_unit_circles_finite (P : Finset ℝ²) :
    {s : Sphere ℝ² | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}.Finite :=
  Counting.richUnitSpheres_finite P (by rfl)

/-- The elementary pair-incidence bound. -/
theorem unitCircleCount_pair_bound (P : Finset ℝ²) :
    3 * unitCircleCount P ≤ 2 * P.card.choose 2 :=
  Counting.richUnitSpheres_three_pair_bound P

/-- The attainable counts have a finite upper bound. -/
theorem possibleUnitCircleCounts_bddAbove (n : ℕ) :
    BddAbove (possibleUnitCircleCounts n) :=
  Counting.attainableRichThreeCounts_bddAbove n

/-- The supremum in the specification is attained by an actual configuration. -/
theorem maxUnitCircleCount_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = maxUnitCircleCount n :=
  Counting.maxRichThreeCount_attained n

/-- Every configuration is bounded by the maximum for its cardinality. -/
theorem unitCircleCount_le_max (P : Finset ℝ²) :
    unitCircleCount P ≤ maxUnitCircleCount P.card :=
  Counting.richThreeCount_le_max P

/-- The pair-incidence bound also holds for the attained maximum. -/
theorem maxUnitCircleCount_pair_bound (n : ℕ) :
    3 * maxUnitCircleCount n ≤ 2 * n.choose 2 :=
  Counting.maxRichThreeCount_pair_bound n

/-- An equivalent uniform formulation of the desired asymptotic assertion. -/
theorem littleO_iff_uniform_bound :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
      (unitCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  simp only [Real.norm_natCast, norm_pow]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h hε)
    refine ⟨N, fun P hP => ?_⟩
    exact (Nat.cast_le.mpr (unitCircleCount_le_max P)).trans (hN P.card hP)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    obtain ⟨P, hP, hcount⟩ := maxUnitCircleCount_attained n
    simpa only [hP, hcount] using hN P (hP.symm ▸ hn)

/-- It suffices, and is necessary, to handle every fixed bounded-richness range. -/
theorem littleO_iff_boundedRichness :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ k : ℕ, Counting.UniformSubquadratic
      (fun P => Counting.boundedRichThreeCount P k) := by
  rw [littleO_iff_uniform_bound]
  exact Counting.uniformSubquadratic_iff_boundedRichness

/-- A finite sampling argument reduces the conjecture to counting circles
containing exactly three selected points. The estimate on the right is not proved. -/
theorem littleO_iff_exactThree :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
      (Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧
        {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3} : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  rw [littleO_iff_uniform_bound]
  change Counting.UniformSubquadratic Counting.richThreeCount ↔ _
  rw [Counting.uniformSubquadratic_iff_exactThree]
  simp only [Counting.UniformSubquadratic, Counting.boundedRichThreeCount_four_eq]

/--
Given $n$ points in $\mathbb{R}^2$ the number of distinct unit circles containing at least three points is $o(n^2)$.
-/
theorem erdos_104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end Erdos104

theorem Erdos104.erdos_104.disproof : ¬ (type_of% @Erdos104.erdos_104) := sorry
