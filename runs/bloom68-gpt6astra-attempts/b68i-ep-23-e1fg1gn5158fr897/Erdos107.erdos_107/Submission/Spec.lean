import FormalConjecturesUtil
import Submission.LowerBound
import Submission.Existence
import Submission.ImprovedUpperBound
import Submission.Pentagon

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

/-- A threshold remains valid after increasing the number of input points. -/
lemma cardSet_upward (n : ℕ) :
    ∀ N M : ℕ, N ≤ M → N ∈ cardSet n → M ∈ cardSet n := by
  intro N M hNM hN pts hpts htri
  obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq (hpts ▸ hNM)
  obtain ⟨T, hTcard, hTsub, hTci⟩ :=
    hN S hcard (Set.Triplewise.mono (Finset.coe_subset.mpr hsub) htri)
  exact ⟨T, hTcard, hTsub.trans (Finset.coe_subset.mpr hsub), hTci⟩

/-- Classical Erdős–Szekeres existence makes the threshold set nonempty. -/
lemma cardSet_nonempty (n : ℕ) : (cardSet n).Nonempty := by
  obtain ⟨N, hN⟩ := ErdosSzekeresExistence.exists_convex_ngon n
  exact ⟨N, hN⟩

/-- The infimum is itself a valid threshold, rather than the empty-set default. -/
lemma f_mem_cardSet (n : ℕ) : f n ∈ cardSet n :=
  Nat.sInf_mem (cardSet_nonempty n)

/-- The natural-number infimum is characterized by two successive thresholds. -/
lemma f_eq_succ_iff (n k : ℕ) :
    f n = k + 1 ↔ k + 1 ∈ cardSet n ∧ k ∉ cardSet n :=
  Nat.sInf_upward_closed_eq_succ_iff (cardSet_upward n) k

/-- The classical construction rules out the conjectured threshold minus one. -/
lemma power_not_mem_cardSet (n : ℕ) (hn : 3 ≤ n) :
    2 ^ (n - 2) ∉ cardSet n := by
  obtain ⟨pts, hcard, hgp, hno⟩ := ErdosSzekeresLower.sharp_lower_bound n hn
  intro h
  exact hno (h pts hcard hgp)

/-- The sharp lower bound for the function in the conjecture. -/
lemma sharp_lower_bound (n : ℕ) (hn : 3 ≤ n) : 2 ^ (n - 2) + 1 ≤ f n := by
  by_contra h
  have hle : f n ≤ 2 ^ (n - 2) := by omega
  exact power_not_mem_cardSet n hn
    (cardSet_upward n (f n) (2 ^ (n - 2)) hle (f_mem_cardSet n))

/-- The classical upper bound obtained by a pointed projective chart. -/
lemma binomial_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    f n ≤ (2 * n - 5).choose (n - 2) + 2 := by
  apply Nat.sInf_le
  intro pts hcard hgp
  exact ErdosSzekeresUpper.pointed_upper_bound n hn pts (by omega) hgp

/-- The sharp value for triangles. -/
lemma f_three : f 3 = 3 := by
  have hl := sharp_lower_bound 3 (by omega)
  have hu := binomial_upper_bound 3 (by omega)
  norm_num at hl hu
  omega

/-- The sharp value for quadrilaterals. -/
lemma f_four : f 4 = 5 := by
  have hl := sharp_lower_bound 4 (by omega)
  have hu := binomial_upper_bound 4 (by omega)
  norm_num at hl hu
  omega

/-- The sharp value for pentagons. -/
lemma f_five : f 5 = 9 := by
  have hl := sharp_lower_bound 5 (by omega)
  have hu : f 5 ≤ 9 := by
    apply Nat.sInf_le
    intro pts hcard hgp
    exact ErdosSzekeresPentagon.pentagon_upper_bound pts (by omega) hgp
  norm_num at hl
  omega

/-- With the lower construction established, only the sharp upper bound remains. -/
lemma sharp_eq_iff_upper (n : ℕ) (hn : 3 ≤ n) :
    f n = 2 ^ (n - 2) + 1 ↔ 2 ^ (n - 2) + 1 ∈ cardSet n := by
  rw [f_eq_succ_iff]
  exact and_iff_left (power_not_mem_cardSet n hn)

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
