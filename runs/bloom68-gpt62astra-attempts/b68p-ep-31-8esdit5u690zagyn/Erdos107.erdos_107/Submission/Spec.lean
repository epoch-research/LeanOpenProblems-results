import FormalConjecturesUtil
import Submission.ESBounds
import Submission.ESInteger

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

/--
Let $f(n)$ be minimal such that any $f(n)$ points in $ℝ^2$, no three on a line,
contain $n$ points which form the vertices of a convex $n$-gon.
Prove that $f(n) = 2^{n-2} + 1$.
-/
theorem erdos_107 : ∀ n ≥ 3, f n = 2^(n - 2) + 1 := by
  sorry

namespace variants

/-- The lower construction matches the conjectured value from below. -/
theorem lower_bound (n : ℕ) (hn : 3 ≤ n) : 2^(n - 2) + 1 ≤ f n :=
  ES107Bounds.lower n hn

/-- A hull vertex can be adjoined to a positive chain in the radial ordering. -/
theorem upper_bound (n : ℕ) (hn : 3 ≤ n) :
    f n ≤ Nat.choose (2*n - 5) (n - 3) + 2 :=
  ES107Bounds.rooted_upper n hn

theorem sharp_iff (n : ℕ) (hn : 3 ≤ n) :
    f n = 2^(n - 2) + 1 ↔ 2^(n - 2) + 1 ∈ cardSet n :=
  ES107Bounds.sharp_iff_mem n hn

/-- A disproof would have an avoiding configuration at the proposed threshold,
not just at one less than that threshold. -/
theorem failure_iff :
    (¬ ∀ n ≥ 3, f n = 2^(n - 2) + 1) ↔
      ∃ n ≥ 3, ∃ P : Finset ℝ², P.card = 2^(n - 2) + 1 ∧
        NonTrilinear (P : Set ℝ²) ∧ ¬HasConvexNGon n P := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨n,hn,hne⟩ := h
    have hnot := mt (sharp_iff n hn).mpr hne
    change ¬ ∀ P : Finset ℝ², P.card = _ → NonTrilinear (P : Set ℝ²) → HasConvexNGon n P at hnot
    push Not at hnot
    exact ⟨n,hn,hnot⟩
  · rintro ⟨n,hn,P,hcard,hgp,hnot⟩ hall
    exact hnot ((sharp_iff n hn).mp (hall n hn) P hcard hgp)

theorem small_cases (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) : f n = 2^(n - 2) + 1 :=
  ES107Bounds.small_cases n hn hn'

open ES107Small

/-- The exact missing upper bound, with only integer arithmetic and finite
chain lengths in its test for a given configuration. -/
theorem sharp_iff_integer (n : ℕ) (hn : 4 ≤ n) :
    f n = 2^(n-2) + 1 ↔ ∀ q : Fin (2^(n-2)+1) → Fin 2 → ℤ, IntPosition q →
      Signotope (intSigns q) → Rooted (intSigns q) → LongPair (intSigns q) n :=
  (sharp_iff n (by omega)).trans (mem_iff_integer_lengths hn (Nat.zero_lt_succ _))

/-- Unlike an arbitrary Boolean table, an integer witness to this condition
would give a geometric counterexample. -/
theorem failure_iff_integer : (¬ ∀ n ≥ 3, f n = 2^(n-2) + 1) ↔
    ∃ n ≥ 6, ∃ q : Fin (2^(n-2)+1) → Fin 2 → ℤ, IntPosition q ∧
      Signotope (intSigns q) ∧ Rooted (intSigns q) ∧ ¬LongPair (intSigns q) n := by
  constructor
  · intro h
    push Not at h
    obtain ⟨n,hn,hne⟩ := h
    have hl : 6 ≤ n := by
      by_contra! h
      exact hne (small_cases n hn (by omega))
    have hc := mt (sharp_iff_integer n (by omega)).mpr hne
    push Not at hc
    exact ⟨n,hl,hc⟩
  · rintro ⟨n,hn,q,hq,hs,hr,hnone⟩ h
    exact hnone ((sharp_iff_integer n (by omega)).mp (h n (by omega)) q hq hs hr)

end Erdos107.variants

theorem Erdos107.erdos_107.disproof : ¬ (type_of% @Erdos107.erdos_107) := sorry
