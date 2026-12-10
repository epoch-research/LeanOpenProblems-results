import Submission.Counts

/-!
# Asymptotic reductions for the unit-circle count

The little-o assertion for the attained extremal count is equivalent to a uniform
ε-bound for all sufficiently large finite configurations. Its negation is equivalent
to the existence of a fixed positive ε and arbitrarily large configurations violating
that bound. These are equivalences, not a proof or disproof of the little-o assertion.

This file imports only the foundational counting results, not the conjectural declarations.
-/

open scoped EuclideanGeometry

namespace Erdos104Counts

/-- The extremal count is little-o of `n²` exactly when every sufficiently large
configuration satisfies the corresponding uniform ε-bound. -/
theorem maxUnitCircleCount_isLittleO_iff :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ => (n : ℝ) ^ 2) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
        N ≤ P.card → (unitCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.def hε)
    refine ⟨N, ?_⟩
    intro P hP
    have hmax :
        (maxUnitCircleCount P.card : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
      simpa only [norm_pow, Real.norm_natCast] using hN P.card hP
    exact (Nat.cast_le.mpr (unitCircleCount_le_max P)).trans hmax
  · intro h
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine Filter.eventually_atTop.mpr ⟨N, ?_⟩
    intro n hn
    obtain ⟨P, hcard, hcount⟩ := maxUnitCircleCount_attained n
    have hbound := hN P (by simpa only [hcard] using hn)
    simpa only [hcard, hcount, norm_pow, Real.norm_natCast] using hbound

/-- Failure of the little-o assertion means that one fixed positive ε is exceeded
by configurations of arbitrarily large cardinality. The inequality is strictly `>`
because the uniform bound in `maxUnitCircleCount_isLittleO_iff` is non-strict. -/
theorem not_maxUnitCircleCount_isLittleO_iff :
    ¬ (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ => (n : ℝ) ^ 2) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ P : Finset ℝ²,
        N ≤ P.card ∧ ε * (P.card : ℝ) ^ 2 < (unitCircleCount P : ℝ) := by
  classical
  simp only [maxUnitCircleCount_isLittleO_iff, not_forall, not_exists, exists_prop, not_le]

/-- The elementary pair-incidence bound gives big-O of `n²`, which does not by itself
establish little-o of `n²`. -/
theorem maxUnitCircleCount_isBigO :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall ?_⟩
  intro n
  simp only [norm_pow, Real.norm_natCast, one_mul]
  have hnat : maxUnitCircleCount n ≤ n ^ 2 := by
    calc
      maxUnitCircleCount n ≤ 3 * maxUnitCircleCount n := by omega
      _ ≤ n * (n - 1) := three_mul_maxUnitCircleCount_le n
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ = n ^ 2 := (pow_two n).symm
  exact_mod_cast hnat

end Erdos104Counts
