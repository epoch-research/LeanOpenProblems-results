import FormalConjecturesUtil
import Submission.Cubic
import Submission.QuarticUnbounded
import Submission.QuarticLog
import Submission.GrowthCriterion
import Submission.QuarticPrimitiveGrowth
import Submission.MomentCriterion

/-!
# Erdős Problem 322

*References:*
- [erdosproblems.com/322](https://www.erdosproblems.com/322)
- [Er36] Erdős, Paul, *On the Representation of an Integer as the Sum of k k-th Powers*. J. London
  Math. Soc. (1936), 133-136.
- [Er65b] Erdős, Paul, *Some recent advances and current problems in number theory*. Lectures on
  Modern Mathematics, Vol. III (1965), 196-244.
- [Gu04] Guy, Richard K., *Unsolved problems in number theory*. (2004), xviii+437.
- [Ma36] Mahler, Kurt, *Note on Hypothesis K of Hardy and Littlewood*. J. London Math. Soc. (1936),
  136-138.
-/

namespace Erdos322

/-- For `k ≥ 3`, the number of ordered representations of `n` as a sum of `k` many `k`th
powers of positive integers. The bases can be restricted to the interval from `1` to `n`,
since `x ≤ x ^ k` for positive `x`. -/
def representationCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card

/-- The cubic instance, with an explicit exponent from Mahler's identity. -/
theorem erdos_322_cubic :
    ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount 3 n}.Infinite := by
  refine ⟨1 / 24, by norm_num, ?_⟩
  exact cubic_infinitely_many

/-- Quartic counts exceed every fixed threshold infinitely often. This does not
assert that they exceed a fixed positive power of the represented integer. -/
theorem erdos_322_quartic_unbounded (M : ℕ) :
    {n : ℕ | M < representationCount 4 n}.Infinite := by
  exact quartic_infinitely_many M

/-- An explicit logarithmic quartic lower bound, still weaker than a fixed
positive-power lower bound. -/
theorem erdos_322_quartic_log :
    {n : ℕ | Real.log (n : ℝ) ≤
      5616 * (representationCount 4 n : ℝ)}.Infinite := by
  exact quartic_log_infinitely_many

/-- The exact alternative to the conjecture is Hypothesis K for at least one
exponent at least four. This equivalence does not assert either alternative. -/
theorem erdos_322_negation_iff :
    (¬ ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite) ↔
    ∃ k : ℕ, 4 ≤ k ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → (representationCount k n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  classical
  constructor
  · intro h
    obtain ⟨k, hk⟩ := not_forall.mp h
    have hk3 : 3 ≤ k := by
      by_contra hn
      exact hk (fun h3 => (hn h3).elim)
    have hnot : ¬ ∃ c > (0 : ℝ),
        {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite := by
      intro hp
      exact hk (fun _ => hp)
    have hk4 : 4 ≤ k := by
      by_contra hn
      have heq : k = 3 := by omega
      subst k
      exact hnot erdos_322_cubic
    exact ⟨k, hk4,
      (GrowthCriterion.not_exists_infinite_rpow_lt_iff_forall_le_const_mul_rpow
        (representationCount k)).mp hnot⟩
  · rintro ⟨k, hk, hbound⟩ h
    have hnot :=
      (GrowthCriterion.not_exists_infinite_rpow_lt_iff_forall_le_const_mul_rpow
        (representationCount k)).mpr hbound
    exact hnot (h k (by omega))

/-- The quartic instance is exactly the primitive positive-power question
at targets not divisible by five. This is a reduction, not either alternative. -/
theorem erdos_322_quartic_primitive_reduction :
    (∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount 4 n}.Infinite) ↔
    (∃ c > (0 : ℝ),
      {n : ℕ | ¬ 5 ∣ n ∧ (n : ℝ) ^ c < primitiveCount n}.Infinite) := by
  exact quartic_power_spike_iff_primitive_unit_power_spike

/-- An exact moment formulation of the negation. The exponent two is uniform
in the moment order, while the constant may depend on that order. No such
moment estimates are asserted here. -/
theorem erdos_322_negation_iff_moments :
    (¬ ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite) ↔
    ∃ k : ℕ, 4 ≤ k ∧ ∀ q : ℕ, 0 < q → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
        GrowthCriterion.prefixMoment (representationCount k) q N ≤ C * (N : ℝ) ^ 2 := by
  rw [erdos_322_negation_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (GrowthCriterion.subpower_iff_quadratic_prefix_moments
      (representationCount k)).mp h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (GrowthCriterion.subpower_iff_quadratic_prefix_moments
      (representationCount k)).mpr h⟩

/--
Let $k\geq 3$ and $A\subset \mathbb{N}$ be the set of $k$th powers. What is the order of growth of $1_A^{(k)}(n)$, i.e. the number of representations of $n$ as the sum of $k$ many $k$th powers? Does there exist some $c>0$ and infinitely many $n$ such that $$1_A^{(k)}(n) >n^c?$$
-/
theorem erdos_322 : 
    ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite := by
  sorry

end Erdos322

theorem Erdos322.erdos_322.disproof : ¬ (type_of% @Erdos322.erdos_322) := sorry
