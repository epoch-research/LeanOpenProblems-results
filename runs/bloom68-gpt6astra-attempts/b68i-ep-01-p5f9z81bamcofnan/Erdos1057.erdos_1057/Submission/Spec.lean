import FormalConjecturesUtil
import Submission.CarmichaelCriteria
import Submission.CountingReduction
import Submission.PrimePool
import Submission.Quantitative
import Submission.UpperBounds
import Submission.FibreExtraction
import Submission.BiasedOlson

/-!
# Erdős Problem 1057

*References:*
- [erdosproblems.com/1057](https://www.erdosproblems.com/1057)
- [AGP94] Alford, W. R. and Granville, Andrew and Pomerance, Carl, There are infinitely many
  Carmichael numbers. Ann. of Math. (2) (1994), 703--722.
- [Er56c] Erdős, P., On pseudoprimes and Carmichael numbers. Publ. Math. Debrecen (1956),
  201--206.
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [Ha08] Harman, Glyn, Watt's mean value theorem and Carmichael numbers. Int. J. Number Theory
  (2008), 241--248.
- [Li22] J. D. Lichtman, Primes in arithmetic progressions to large moduli and shifted primes
  without large prime factors. arXiv:2211.09641 (2022).
- [Po89] Pomerance, Carl, Two methods in elementary analytic number theory. (1989), 135--161.
-/

open Nat Real Filter Set
open scoped Topology Asymptotics

namespace Erdos1057

/--
Let $C(x)$ count the number of Carmichael numbers in the interval $[1,x]$.
-/
noncomputable def carmichaelCounting (x : ℝ) : ℝ :=
  ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ)

lemma carmichael_gt_one {n : ℕ} (hn : IsCarmichael n) : 1 < n :=
  (hn 1 le_rfl (by simp)).2.2

lemma carmichael_not_prime {n : ℕ} (hn : IsCarmichael n) : ¬ n.Prime :=
  (hn 1 le_rfl (by simp)).2.1

lemma carmichaelCounting_set_finite (x : ℝ) :
    {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.Finite := by
  refine (Set.finite_Iic (Nat.floor x)).subset ?_
  intro n hn
  exact Nat.le_floor hn.2

lemma carmichaelCounting_nonneg (x : ℝ) : 0 ≤ carmichaelCounting x := Nat.cast_nonneg _

lemma carmichaelCounting_mono : Monotone carmichaelCounting := by
  intro x y hxy
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ (carmichaelCounting_set_finite y)
  intro n hn
  exact ⟨hn.1, hn.2.trans hxy⟩

lemma carmichaelCounting_le_floor (x : ℝ) : carmichaelCounting x ≤ (Nat.floor x : ℝ) := by
  have hsub : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} ⊆
      Set.Icc 1 (Nat.floor x) := by
    intro n hn
    exact ⟨(carmichael_gt_one hn.1).le, Nat.le_floor hn.2⟩
  have h := Set.ncard_le_ncard hsub (Set.finite_Icc _ _)
  simpa only [Set.ncard_Icc_nat, Nat.add_sub_cancel, carmichaelCounting, Nat.cast_le] using h

lemma carmichaelCounting_le (x : ℝ) (hx : 0 ≤ x) : carmichaelCounting x ≤ x :=
  (carmichaelCounting_le_floor x).trans (Nat.floor_le hx)

theorem carmichaelCounting_log_limit_iff :
    Tendsto (fun x ↦ Real.log (carmichaelCounting x) / Real.log x) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, x ^ (1 - ε) ≤ carmichaelCounting x := by
  apply Auxiliary.log_limit_iff_power_lower_bounds
  · exact Filter.Eventually.of_forall carmichaelCounting_nonneg
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact carmichaelCounting_le x hx

theorem carmichaelCounting_log_limit_iff_explicit_lower_bounds :
    Tendsto (fun x ↦ Real.log (carmichaelCounting x) / Real.log x) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → x ^ (1 - ε) ≤ carmichaelCounting x := by
  rw [carmichaelCounting_log_limit_iff]
  simp only [Filter.eventually_atTop]

/-- A disproof must give a fixed loss in exponent at arbitrarily large cutoffs. -/
theorem not_carmichaelCounting_log_limit_iff :
    ¬ Tendsto (fun x ↦ Real.log (carmichaelCounting x) / Real.log x) atTop (𝓝 1) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ carmichaelCounting x < x ^ (1 - ε) := by
  rw [carmichaelCounting_log_limit_iff_explicit_lower_bounds]
  push Not
  rfl

/-- Quantitative finite input for a potential lower-bound construction. The
product-one threshold remains an explicit hypothesis. -/
theorem carmichaelCounting_binomial_bound
    (P : Finset ℕ) (M D t Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hdiv : ∀ p ∈ P, p - 1 ∣ M)
    (hbound : ∀ p ∈ P, p ≤ Y)
    (hY : 1 ≤ Y)
    (hzero : ∀ S ⊆ P, D ≤ S.card →
      ∃ U ⊆ S, U.Nonempty ∧ M ∣ (∏ p ∈ U, p) - 1)
    (ht : D + 1 ≤ t) :
    (Nat.choose P.card t : ℝ) ≤ carmichaelCounting ((Y : ℝ) ^ t) *
      ((∑ j ∈ Finset.range D, Nat.choose P.card j : ℕ) : ℝ) := by
  unfold carmichaelCounting
  exact_mod_cast Auxiliary.choose_le_carmichael_count_mul P M D t Y
    hprime hdiv hbound hY hzero ht

/--
Is it true that $C(x)=x^{1-o(1)}$?

This is discussed in problem A13 of Guy's collection [Gu04].
-/
theorem erdos_1057 :
    Tendsto (fun x ↦ Real.log (carmichaelCounting x) / Real.log x) atTop (𝓝 1) := by
  sorry

end Erdos1057

theorem Erdos1057.erdos_1057.disproof : ¬ (type_of% @Erdos1057.erdos_1057) := sorry
