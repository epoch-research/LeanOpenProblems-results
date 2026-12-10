import FormalConjecturesUtil
import Submission.Lower
import Submission.Upper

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

/-- Taking subsets preserves the forcing property as the input size grows. -/
lemma cardSet_mono {n N M : ℕ} (hle : N ≤ M) (hN : N ∈ cardSet n) : M ∈ cardSet n := by
  intro P hM hgen
  obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq (s := P) (hM ▸ hle : N ≤ P.card)
  have hsub := Finset.coe_subset.mpr hQP
  obtain ⟨T, hT, hTQ, hconv⟩ := hN Q hQ (Set.Triplewise.mono hsub hgen)
  exact ⟨T, hT, hTQ.trans hsub, hconv⟩

lemma binomial_mem_cardSet {n : ℕ} (hn : 3 ≤ n) :
    Nat.choose (2 * n - 4) (n - 2) + 1 ∈ cardSet n := by
  intro P hcard hgen
  exact cups_caps_upper n hn P hgen (by omega)

lemma lower_not_mem_cardSet {n : ℕ} (hn : 3 ≤ n) : 2 ^ (n - 2) ∉ cardSet n := by
  obtain ⟨P, hc, hgen, hbad⟩ := lower_obstruction n hn
  exact fun h => hbad (h P hc hgen)

/-- The two classical estimates, for the same infimum as in `erdos_107`. -/
theorem f_bounds {n : ℕ} (hn : 3 ≤ n) :
    2 ^ (n - 2) + 1 ≤ f n ∧ f n ≤ Nat.choose (2 * n - 4) (n - 2) + 1 := by
  have hU := binomial_mem_cardSet hn
  have hmem : f n ∈ cardSet n := Nat.sInf_mem ⟨_, hU⟩
  constructor
  · by_contra! h
    exact lower_not_mem_cardSet hn (cardSet_mono (by omega : f n ≤ 2 ^ (n - 2)) hmem)
  · exact Nat.sInf_le hU

/-- The only remaining direction of the proposed equality is polygon forcing at
`2^(n-2)+1` itself. In particular, an avoiding set at *that* size refutes it. -/
theorem sharp_iff {n : ℕ} (hn : 3 ≤ n) :
    f n = 2 ^ (n - 2) + 1 ↔ 2 ^ (n - 2) + 1 ∈ cardSet n := by
  constructor
  · intro h
    rw [← h]
    exact Nat.sInf_mem ⟨_, binomial_mem_cardSet hn⟩
  · intro h
    exact le_antisymm (Nat.sInf_le h) (f_bounds hn).1

lemma f_three : f 3 = 3 := by
  have h := f_bounds (n := 3) (by decide)
  norm_num [Nat.choose] at h
  omega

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
