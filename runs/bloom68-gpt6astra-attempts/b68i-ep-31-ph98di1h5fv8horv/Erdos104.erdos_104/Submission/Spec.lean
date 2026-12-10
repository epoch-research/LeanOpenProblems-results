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

/-- The circle count is finite and obeys the elementary pair-counting bound. -/
theorem three_mul_unitCircleCount_le (P : Finset ℝ²) :
    3 * unitCircleCount P ≤ P.card * (P.card - 1) :=
  Erdos104Aux.three_mul_ncard_qualifying_spheres_le P

/-- The possible counts for any fixed number of points form a bounded set. -/
theorem possibleUnitCircleCounts_bddAbove (n : ℕ) :
    BddAbove (possibleUnitCircleCounts n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨P, hP, rfl⟩
  simpa [unitCircleCount, ← hP] using Erdos104Aux.ncard_qualifying_spheres_le_sq P

/-- Configurations with any prescribed finite number of points exist. -/
theorem possibleUnitCircleCounts_nonempty (n : ℕ) :
    (possibleUnitCircleCounts n).Nonempty := by
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² n
  exact ⟨unitCircleCount P, P, hP, rfl⟩

/-- The supremum in the statement really is attained by a configuration. -/
theorem maxUnitCircleCount_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = maxUnitCircleCount n :=
  Nat.sSup_mem (possibleUnitCircleCounts_nonempty n) (possibleUnitCircleCounts_bddAbove n)

/-- Every configuration is bounded by the maximum for its cardinality. -/
theorem unitCircleCount_le_max (P : Finset ℝ²) :
    unitCircleCount P ≤ maxUnitCircleCount P.card :=
  le_csSup (possibleUnitCircleCounts_bddAbove P.card) ⟨P, rfl, rfl⟩

/-- The elementary quadratic bound also applies to the attained maximum. -/
theorem three_mul_maxUnitCircleCount_le (n : ℕ) :
    3 * maxUnitCircleCount n ≤ n * (n - 1) := by
  obtain ⟨P, hP, hM⟩ := maxUnitCircleCount_attained n
  simpa [hP, hM] using three_mul_unitCircleCount_le P

/-- The asymptotic conjecture is equivalent to a uniform estimate over all configurations. -/
theorem maxUnitCircleCount_isLittleO_iff_uniform :
    ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
      (unitCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h hε)
    refine ⟨N, fun P hP => ?_⟩
    have hM : (maxUnitCircleCount P.card : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
      simpa only [norm_pow, Real.norm_natCast] using hN P.card hP
    exact (Nat.cast_le.mpr (unitCircleCount_le_max P)).trans hM
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    obtain ⟨P, hP, hM⟩ := maxUnitCircleCount_attained n
    have h := hN P (hP ▸ hn)
    simpa only [hP, hM, norm_pow, Real.norm_natCast] using h

/-- Failure of the conjectured bound is equivalent to arbitrarily large configurations
with a fixed positive quadratic density of qualifying circles. This criterion does not
use the conjecture itself. -/
theorem maxUnitCircleCount_not_isLittleO_iff :
    (¬ ((fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2))) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ P : Finset ℝ²,
      N ≤ P.card ∧ ε * (P.card : ℝ) ^ 2 < (unitCircleCount P : ℝ) := by
  rw [maxUnitCircleCount_isLittleO_iff_uniform]
  push Not
  rfl

/--
Given $n$ points in $\mathbb{R}^2$ the number of distinct unit circles containing at least three points is $o(n^2)$.
-/
theorem erdos_104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end Erdos104

theorem Erdos104.erdos_104.disproof : ¬ (type_of% @Erdos104.erdos_104) := sorry
