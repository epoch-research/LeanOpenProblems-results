import FormalConjecturesUtil
import Submission.LowerBoundConstruction
import Submission.UpperBoundExistence
import Submission.BinomialUpper
import Submission.ExactSmall

/-!
# Erdős Problem 107

*References:*
- [erdosproblems.com/107](https://www.erdosproblems.com/107)
- [Wikipedia](https://en.wikipedia.org/wiki/Happy_ending_problem)
-/

open Filter
open EuclideanGeometry

namespace Erdos107

/-- The set of $N$ such that any $N$ points in the plane, no three on a line,
contain a convex $n$-gon. -/
def cardSet (n : ℕ) := { N | ∀ (pts : Finset ℝ²), pts.card = N → NonTrilinear (pts : Set ℝ²) →
  HasConvexNGon n pts }

/-- The function $f(n)$ specified in `erdos_107`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf (cardSet n)

/-- Classical finite existence makes the defining set nonempty. -/
theorem cardSet_nonempty (n : ℕ) : (cardSet n).Nonempty :=
  UpperBound.classical_ES_cardSet_nonempty n

/-- The infimum in the definition of `f` is attained. -/
theorem f_mem_cardSet (n : ℕ) : f n ∈ cardSet n :=
  Nat.sInf_mem (cardSet_nonempty n)

/-- A forcing cardinality remains forcing when more points are supplied. -/
theorem cardSet_upward {n N M : ℕ} (hNM : N ≤ M) (hN : N ∈ cardSet n) :
    M ∈ cardSet n := by
  intro pts hcard hgen
  obtain ⟨sub, hsub, hsubcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hNM)
  have hsub' : (sub : Set ℝ²) ⊆ pts := Finset.coe_subset.mpr hsub
  obtain ⟨S, hSc, hS, hconv⟩ := hN sub hsubcard (Set.Triplewise.mono hsub' hgen)
  exact ⟨S, hSc, hS.trans hsub', hconv⟩

/-- The classical extremal construction proves the lower half of the formula. -/
theorem predecessor_not_mem (n : ℕ) (hn : 3 ≤ n) : 2 ^ (n - 2) ∉ cardSet n := by
  obtain ⟨pts, hcard, hgen, hno⟩ := LowerBound.classical_ES_lower n hn
  intro h
  exact hno (h pts hcard hgen)

/-- The sharp lower inequality, without assuming the conjectural upper bound. -/
theorem lower_bound (n : ℕ) (hn : 3 ≤ n) : 2 ^ (n - 2) + 1 ≤ f n := by
  by_contra h
  have hle : f n ≤ 2 ^ (n - 2) := by omega
  exact predecessor_not_mem n hn (cardSet_upward hle (f_mem_cardSet n))

/-- A proved finite, but non-sharp, upper bound. -/
theorem finite_upper_bound (n : ℕ) : f n ≤ UpperBound.upperBound n :=
  UpperBound.classical_ES_sInf_le n

/-- The classical cup–cap binomial upper bound. -/
theorem binomial_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    f n ≤ Nat.choose (2 * n - 4) (n - 2) + 1 :=
  BinomialUpper.classical_ES_binomial_sInf_le hn

/-- Five points in general position force a convex quadrilateral. -/
theorem five_mem_cardSet : 5 ∈ cardSet 4 :=
  ExactSmall.five_points_contain_convex_four

/-- The exact triangle threshold. -/
theorem f_three : f 3 = 3 := by
  have hlo := lower_bound 3 (by decide)
  have hhi := binomial_upper_bound 3 (by decide)
  norm_num at hlo hhi
  omega

/-- The exact quadrilateral threshold. -/
theorem f_four : f 4 = 5 := by
  have hlo := lower_bound 4 (by decide)
  have hhi : f 4 ≤ 5 := Nat.sInf_le five_mem_cardSet
  norm_num at hlo
  omega

/-- With existence and the lower construction proved, exactly the sharp
universal upper bound remains to establish the proposed equality. -/
theorem formula_iff_upper (n : ℕ) (hn : 3 ≤ n) :
    f n = 2 ^ (n - 2) + 1 ↔
      ∀ pts : Finset ℝ², pts.card = 2 ^ (n - 2) + 1 →
        NonTrilinear (pts : Set ℝ²) → HasConvexNGon n pts := by
  constructor
  · intro heq
    have h := f_mem_cardSet n
    rwa [heq] at h
  · intro h
    exact le_antisymm (Nat.sInf_le h) (lower_bound n hn)

/--
Let $f(n)$ be minimal such that any $f(n)$ points in $ℝ^2$, no three on a line,
contain $n$ points which form the vertices of a convex $n$-gon.
Prove that $f(n) = 2^{n-2} + 1$.
-/
theorem erdos_107 : ∀ n ≥ 3, f n = 2^(n - 2) + 1 := by
  sorry

namespace variants

end Erdos107.variants

theorem Erdos107.erdos_107.disproof : ¬ (type_of% @Erdos107.erdos_107) := sorry
