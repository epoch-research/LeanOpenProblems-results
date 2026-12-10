import FormalConjecturesUtil
import Submission.LowerConstruction
import Submission.IntBridge
import Submission.IntegerTest
import Submission.CupsUpper
import Submission.Small
import Submission.Hexagon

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

/-- A guaranteed size stays guaranteed when more points are available. -/
theorem cardSet_mono {n L M : ℕ} (h : L ≤ M) (hL : L ∈ cardSet n) : M ∈ cardSet n := by
  intro P hP hgp
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (s := P) (n := L) (by omega)
  have hSP := Finset.coe_subset.mpr hS
  obtain ⟨T, hT, hTS, hconv⟩ := hL S hcard (Set.Triplewise.mono hSP hgp)
  exact ⟨T, hT, hTS.trans hSP, hconv⟩

/-- The projected cups--caps bound. -/
theorem upper_bound {n : ℕ} (hn : 3 ≤ n) : f n ≤ (2*n-5).choose (n-2) + 2 :=
  Nat.sInf_le (show (2*n-5).choose (n-2) + 2 ∈ cardSet n from cups_upper hn)

theorem f_mem_cardSet {n : ℕ} (hn : 3 ≤ n) : f n ∈ cardSet n :=
  Nat.sInf_mem ⟨_, cups_upper hn⟩

/-- The binomial-block configuration witnesses failure at one point below the
conjectured threshold. -/
theorem exists_bad_lower (n : ℕ) (hn : 3 ≤ n) : ∃ P : Finset ℝ²,
    P.card = 2^(n-2) ∧ NonTrilinear (P : Set ℝ²) ∧ ¬ HasConvexNGon n P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨S, hg, hc, hb⟩ := IntegerPlane.exists_lower k (by omega)
  obtain ⟨X, hX, hgX, hbad⟩ := IntegerPlane.real_bad_of_bounded hg hb
  exact ⟨X, hX.trans hc, hgX, hbad⟩

/-- The lower-bound direction of the conjecture, for all the stated indices. -/
theorem lower_bound {n : ℕ} (hn : 3 ≤ n) : 2^(n-2)+1 ≤ f n := by
  obtain ⟨P, hP, hgp, hbad⟩ := exists_bad_lower n hn
  by_contra! h
  exact hbad (cardSet_mono (Nat.le_of_lt_succ h) (f_mem_cardSet hn) P hP hgp)

/-- Thus only membership of the proposed threshold in the set of guaranteed sizes
is needed for equality. -/
theorem sharp_iff_good {n : ℕ} (hn : 3 ≤ n) : f n = 2^(n-2)+1 ↔ 2^(n-2)+1 ∈ cardSet n := by
  constructor
  · intro h
    simpa only [← h] using f_mem_cardSet hn
  · intro hg
    exact le_antisymm (Nat.sInf_le hg) (lower_bound hn)

/-- Sharpness at the first three polygon sizes. -/
theorem sharp_le_five {n : ℕ} (hn : 3 ≤ n) (h : n ≤ 5) : f n = 2^(n-2)+1 :=
  (sharp_iff_good hn).2 (small_good_card_le_five hn h)

/-- The Szekeres–Peters hexagon threshold. -/
theorem f_six : f 6 = 17 :=
  (sharp_iff_good (by decide : 3 ≤ 6)).2 hexagon_of_card_seventeen

/-- Exact agreement with the conjectured value for all cases up to six. -/
theorem sharp_le_six {n : ℕ} (hn : 3 ≤ n) (h : n ≤ 6) : f n = 2^(n-2)+1 := by
  rcases h.lt_or_eq with h' | rfl
  · exact sharp_le_five hn (by omega)
  · exact f_six

/-- At the proposed threshold, failure of sharpness is equivalent to a finite
integer order type with no positive cycle of the target length. -/
theorem not_sharp_iff_badTuple {n : ℕ} (hn : 3 ≤ n) :
    f n ≠ 2^(n-2)+1 ↔ IntegerPlane.BadTuple n (2^(n-2)+1) := by
  classical
  rw [ne_eq, sharp_iff_good hn, IntegerPlane.badTuple_iff hn]
  change (¬ ∀ P : Finset ℝ², P.card = 2^(n-2)+1 → NonTrilinear (P : Set ℝ²) →
            HasConvexNGon n P) ↔ _
  push Not
  rfl

/-- An exact integer counterexample criterion for the full conjecture. The
already settled cases through the hexagon threshold can be omitted. -/
theorem counterexample_iff : (¬ ∀ n ≥ 3, f n = 2^(n-2)+1) ↔
    ∃ n ≥ 7, IntegerPlane.BadTuple n (2^(n-2)+1) := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨n,hn,h⟩ := h
    refine ⟨n, ?_, (not_sharp_iff_badTuple hn).mp h⟩
    by_contra! h₆
    exact h (sharp_le_six hn (by omega))
  · rintro ⟨n,hn,hb⟩ h
    exact (not_sharp_iff_badTuple (by omega : 3 ≤ n)).mpr hb (h n (by omega))

/-- A sufficient counterexample certificate with only cubic many fan ranks
and tests involving at most four input points at a time. -/
theorem not_sharp_of_ranks {n : ℕ} (hn : 3 ≤ n) (q : Fin (2^(n-2)+1) ↪ IntegerPlane.Pt)
    (hg : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → IntegerPlane.turn (q i) (q j) (q k) ≠ 0)
    (r : Fin (2^(n-2)+1) → Fin (2^(n-2)+1) → Fin (2^(n-2)+1) → Fin (n-3))
    (hr : IntegerPlane.FanRanks (n:=n) q r) : f n ≠ 2^(n-2)+1 :=
  (not_sharp_iff_badTuple hn).2 ⟨q, hg, IntegerPlane.no_cycle_of_fanRanks hn q r hr⟩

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
