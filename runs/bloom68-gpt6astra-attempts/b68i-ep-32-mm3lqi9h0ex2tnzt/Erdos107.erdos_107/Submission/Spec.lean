import FormalConjecturesUtil
import Submission.Geometry
import Submission.FivePoints
import Submission.Coordinates
import Submission.Existence
import Submission.LowerBound
import Submission.UpperBound
import Submission.NinePoints
import Submission.ImprovedUpper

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

/-- The defining universal property is monotone in the number of input points. -/
theorem cardSet_upward_closed {n a b : ℕ} (hab : a ≤ b) (ha : a ∈ cardSet n) :
    b ∈ cardSet n := by
  intro pts hcard hgen
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq (hcard ▸ hab)
  exact hasConvexNGon_mono (Finset.coe_subset.mpr hs)
    (ha s hscard (Set.Triplewise.mono (Finset.coe_subset.mpr hs) hgen))

/-- The infimum specifies the sharp threshold, including the empty-set convention. -/
theorem f_eq_succ_iff (n k : ℕ) :
    f n = k + 1 ↔ k + 1 ∈ cardSet n ∧ k ∉ cardSet n := by
  exact Nat.sInf_upward_closed_eq_succ_iff
    (fun _ _ hab ha ↦ cardSet_upward_closed hab ha) k

/-- A configuration with no selected convex polygon refutes the proposed threshold. -/
theorem not_f_eq_succ_of_counterexample {n k : ℕ} (pts : Finset ℝ²)
    (hcard : pts.card = k + 1) (hgen : NonTrilinear (pts : Set ℝ²))
    (hno : ¬ HasConvexNGon n (pts : Set ℝ²)) : f n ≠ k + 1 := by
  intro h
  exact hno (((f_eq_succ_iff n k).mp h).1 pts hcard hgen)

/-- The existence theorem ensures that the infimum is attained. -/
theorem cardSet_nonempty (n : ℕ) : (cardSet n).Nonempty := by
  obtain ⟨N, hN⟩ := exists_polygon_threshold n
  exact ⟨N, fun pts hc hg ↦ hN pts (by omega) hg⟩

theorem f_mem_cardSet (n : ℕ) : f n ∈ cardSet n :=
  Nat.sInf_mem (cardSet_nonempty n)

/-- The universal property holds exactly at cardinalities at least the threshold. -/
theorem f_le_iff (n N : ℕ) : f n ≤ N ↔ N ∈ cardSet n := by
  constructor
  · intro h
    exact cardSet_upward_closed h (f_mem_cardSet n)
  · exact Nat.sInf_le

/-- Every counterexample gives a strict lower bound for the threshold. -/
theorem card_lt_f_of_counterexample {n : ℕ} (pts : Finset ℝ²)
    (hgen : NonTrilinear (pts : Set ℝ²)) (hno : ¬ HasConvexNGon n (pts : Set ℝ²)) :
    pts.card < f n := by
  by_contra h
  exact hno (((f_le_iff n pts.card).mp (Nat.le_of_not_gt h)) pts rfl hgen)

/-- At least `n` input points are needed for `n` selected vertices. -/
theorem n_le_f (n : ℕ) : n ≤ f n := by
  obtain ⟨s, hc, hg⟩ := exists_nonTrilinear_card (f n)
  have h := hasConvexNGon_card_le ((f_mem_cardSet n) s hc hg)
  rwa [hc] at h

/-- Requesting a larger convex polygon cannot lower the universal threshold. -/
theorem f_monotone : Monotone f := by
  intro m n hmn
  apply (f_le_iff m (f n)).mpr
  intro pts hc hg
  exact hasConvexNGon_le hmn ((f_mem_cardSet n) pts hc hg)

/-- The classical exponential lower bound, from actual planar configurations. -/
theorem exponential_lower (n : ℕ) (hn : 3 ≤ n) : 2 ^ (n - 2) + 1 ≤ f n := by
  obtain ⟨s, hcard, hgen, hno⟩ := exists_lower_counterexample n hn
  have hlt := card_lt_f_of_counterexample s hgen hno
  omega

/-- The classical binomial upper bound. -/
theorem binomial_upper (n : ℕ) (hn : 3 ≤ n) : f n ≤ (2 * n - 4).choose (n - 2) + 1 := by
  apply (f_le_iff n _).mpr
  intro pts hc hg
  exact classical_explicit_upper n hn pts (by omega) hg

/-- The projective normalization improves the classical binomial upper bound. -/
theorem refined_binomial_upper (n : ℕ) (hn : 3 ≤ n) :
    f n ≤ (2 * n - 5).choose (n - 3) + 2 := by
  apply (f_le_iff n _).mpr
  intro pts hc hg
  exact improved_explicit_upper n hn pts (by omega) hg

/-- The conjecture is precisely the sharp upper-bound assertion: the matching
lower bound no longer needs to be assumed. -/
theorem sharp_iff_upper :
    (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) ↔
      ∀ n ≥ 3, 2 ^ (n - 2) + 1 ∈ cardSet n := by
  constructor
  · intro h n hn
    exact (f_le_iff n _).mp (h n hn).le
  · intro h n hn
    exact Nat.le_antisymm ((f_le_iff n _).mpr (h n hn)) (exponential_lower n hn)

/-- With the lower bound proved, refuting the conjecture is equivalent to an
actual general-position counterexample at the proposed cardinality. -/
theorem not_sharp_iff_counterexample :
    (¬ ∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) ↔
      ∃ n ≥ 3, ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) + 1 ∧
        NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon n (pts : Set ℝ²) := by
  rw [sharp_iff_upper]
  simp only [cardSet, Set.mem_ofPred_eq]
  push Not
  rfl

/-- The triangular case of the sharp threshold. -/
theorem f_three : f 3 = 3 := by
  classical
  apply (f_eq_succ_iff 3 2).mpr
  constructor
  · intro pts hcard hgen
    exact hasConvexNGon_three (by omega) hgen
  · intro h
    let p : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hp : p ≠ 0 := by
      intro heq
      have heq0 := congrArg (fun q : ℝ² ↦ q 0) heq
      simp [p] at heq0
    have hcard : ({0, p} : Finset ℝ²).card = 2 := by simp [hp.symm]
    have hgen : NonTrilinear (({0, p} : Finset ℝ²) : Set ℝ²) := by
      simp only [NonTrilinear, Finset.coe_insert, Finset.coe_singleton]
      exact Set.triplewise_pair _
    have hle := hasConvexNGon_card_le (h {0, p} hcard hgen)
    omega

/-- The first nontrivial polygon case of the sharp threshold. -/
theorem f_four : f 4 = 5 := by
  apply (f_eq_succ_iff 4 4).mpr
  constructor
  · intro pts hc hg
    exact Erdos107FivePoints.five_points_hasConvexNGon_four hc hg
  · intro h
    exact Erdos107FivePoints.fourPointExample_not_hasConvexNGon_four
      (h _ Erdos107FivePoints.fourPointExample_card
        Erdos107FivePoints.fourPointExample_nonTrilinear)

/-- The exact threshold for convex pentagons. -/
theorem f_five : f 5 = 9 := by
  apply Nat.le_antisymm
  · apply (f_le_iff 5 9).mpr
    exact nine_points_hasConvexNGon_five
  · simpa using exponential_lower 5 (by decide)

/-- The conjectured formula holds for the three polygon sizes settled here exactly. -/
theorem sharp_up_to_five (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) :
    f n = 2 ^ (n - 2) + 1 := by
  interval_cases n <;> norm_num [f_three, f_four, f_five]

/-- After the verified small cases and general lower bound, only the sharp
upper bound for polygon sizes at least six remains. -/
theorem sharp_iff_upper_from_six :
    (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) ↔
      ∀ n ≥ 6, 2 ^ (n - 2) + 1 ∈ cardSet n := by
  constructor
  · intro h n hn
    exact (f_le_iff n _).mp (h n (by omega)).le
  · intro h n hn
    by_cases hsmall : n ≤ 5
    · exact sharp_up_to_five n hn hsmall
    · exact Nat.le_antisymm ((f_le_iff n _).mpr (h n (by omega)))
        (exponential_lower n hn)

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
