import FormalConjecturesUtil
import Submission.CubeReduction
import Submission.CubeBounds
import Submission.CubeLowerBound
import Submission.CubeMomentCriterion

/-!
# Erdős Problem 829

*References:*
- [erdosproblems.com/829](https://www.erdosproblems.com/829)
- [Er83] Erdős, P. and Dudley, U., _Some remarks and problems in number theory related to the
  work of Euler_. Math. Mag. (1983), 292-298.
-/

open AdditiveCombinatorics Asymptotics Filter

namespace Erdos829

/-- The set of perfect cubes in $\mathbb{N}$. -/
def cubes : Set ℕ := {n | ∃ k, k ^ 3 = n}

/--
**Erdős Problem 829 (open).**  Let $A \subseteq \mathbb{N}$ be the set of perfect cubes.  Is
it true that $(1_A \ast 1_A)(n) \ll (\log n)^{O(1)}$?  That is, does there exist a natural
number $C$ such that the number of representations of $n$ as a sum of two cubes is
$O((\log n)^C)$ as $n \to \infty$?
-/
theorem erdos_829 :
    
      ∃ C : ℕ, (fun n : ℕ => (sumRep cubes n : ℝ)) =O[atTop]
        (fun n : ℕ => (Real.log n) ^ C) := by
  sorry

namespace variants

/-- The unconditional subpower upper bound; this is weaker than the conjecture. -/
theorem subpower {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => (sumRep cubes n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ε) := by
  simpa only [CubeReduction.R, CubeReduction.cubes, cubes] using
    CubeBounds.R_isLittleO_rpow hε

/-- The representation count is unbounded, already along a fixed cube class. -/
theorem unbounded_count : ∀ M : ℕ, ∃ n : ℕ, M ≤ sumRep cubes n := by
  simpa only [CubeReduction.R, CubeReduction.cubes, cubes] using
    CubeLowerBound.R_unbounded

/-- A constant upper bound is impossible; positive logarithmic powers remain open here. -/
theorem no_constant_bound :
    ¬ ((fun n : ℕ => (sumRep cubes n : ℝ)) =O[atTop]
      (fun _ : ℕ => (1 : ℝ))) := by
  simpa only [CubeReduction.R, CubeReduction.cubes, cubes] using
    CubeLowerBound.R_not_isBigO_one

/-- Any exponent satisfying the conjectured estimate must be positive. -/
theorem polylog_exponent_pos {C : ℕ}
    (h : (fun n : ℕ => (sumRep cubes n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ C)) : 0 < C := by
  by_contra hc
  have hzero : C = 0 := by omega
  exact no_constant_bound (by simpa only [hzero, pow_zero] using h)

#print axioms subpower
#print axioms unbounded_count
#print axioms no_constant_bound
#print axioms polylog_exponent_pos

end variants

end Erdos829

theorem Erdos829.erdos_829.disproof : ¬ (type_of% @Erdos829.erdos_829) := sorry
