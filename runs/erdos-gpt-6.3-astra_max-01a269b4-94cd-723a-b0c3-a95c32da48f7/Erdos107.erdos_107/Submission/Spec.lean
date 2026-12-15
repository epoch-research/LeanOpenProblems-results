import FormalConjecturesUtil
import Submission.Lower
import Submission.Paths
import Submission.Five
import Submission.Hook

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

/-- A coordinate version of an upper bound produces an element of `cardSet`. -/
theorem mem_of_bound {n N : ℕ} (h : ∀ x y : Fin N → ℝ,
    StrictMono x → UpperGeo.NoFlat x y → UpperGeo.HasCupCap x y n) : N ∈ cardSet n :=
  UpperGeo.hasConvexNGon_of_bound h

/-- In particular the set in the infimum is nonempty. -/
theorem binomial_mem (m : ℕ) : (m + m).choose m + 1 ∈ cardSet (m + 2) := by
  apply mem_of_bound
  intro x y _ hxy
  by_contra h
  have := Paths.classical_bound hxy h Finset.univ
  simp at this

theorem classical_upper (m : ℕ) : f (m + 2) ≤ (m + m).choose m + 1 :=
  Nat.sInf_le (binomial_mem m)

/-- Every cardinality up to `2^m` fails the defining property. -/
theorem lower_of_mem {m N : ℕ} (h : N ∈ cardSet (m + 2)) : 2^m + 1 ≤ N := by
  by_contra! hN
  obtain ⟨P, hp, hnt, hbad⟩ := Lower.example_set m
  obtain ⟨S, hs, hs'⟩ := Finset.exists_subset_card_eq (s := P) (show N ≤ P.card by omega)
  have hsub : (S : Set ℝ²) ⊆ P := Finset.coe_subset.mpr hs
  obtain ⟨T, ht, ht', hconv⟩ := h S hs' (Set.Triplewise.mono hsub hnt)
  exact hbad ⟨T, ht, ht'.trans hsub, hconv⟩

theorem sharp_lower (m : ℕ) : 2^m + 1 ≤ f (m + 2) :=
  lower_of_mem (Nat.sInf_mem ⟨_, binomial_mem m⟩)

/-- Reduction to the sharp bound for paths with common endpoints. -/
theorem of_joint_bound (bound : ∀ (m : ℕ), 1 ≤ m →
    ∀ x y : Fin (2^m + 1) → ℝ, StrictMono x → UpperGeo.NoFlat x y →
    Paths.Joint (UpperGeo.Cup3 x y) (UpperGeo.Cap3 x y) Finset.univ (m + 1) → False) :
    ∀ n ≥ 3, f n = 2^(n - 2) + 1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  apply (sharp_lower m).antisymm'
  apply Nat.sInf_le
  apply mem_of_bound
  intro x y hx hxy
  by_contra h
  exact bound m (by omega) x y hx hxy (Paths.joint_of_avoid h)

/-- Contrapositive form of the hull-vertex reduction. In this chart the
maximal cup length in edges is at most `m - 1`, one better than previously. -/
theorem anchored_avoid {m N : ℕ} {S : Finset ℝ²} (hc : S.card = N + 1)
    (hs : NonTrilinear (↑S : Set ℝ²)) (ha : ¬HasConvexNGon (m + 2) (↑S : Set ℝ²)) :
    ∃ x y : Fin N → ℝ, StrictMono x ∧ UpperGeo.NoFlat x y ∧
      Paths.Joint (UpperGeo.Cup3 x y) (UpperGeo.Cap3 x y) Finset.univ (m + 1) ∧
      Paths.Short (UpperGeo.Cup3 x y) Finset.univ (m - 1) := by
  obtain ⟨_, _, x, y, h⟩ := UpperGeo.exists_anchor S hc hs
  refine ⟨x, y, h.inc, h.generic, Paths.joint_of_avoid (mt h.polygon ha), ?_⟩
  intro i j n g
  obtain ⟨l, heq, _, hi, hg⟩ := g
  by_contra! hn
  apply ha
  refine h.cup (l := i :: (l ++ [j])) ⟨hi, hg⟩ (by simp) ?_
  simp only [List.length_cons, List.length_append]
  omega

theorem anchored_upper (m : ℕ) : f (m + 2) ≤ (m - 1 + m).choose (m - 1) + 2 := by
  apply Nat.sInf_le
  intro S hc hs
  by_contra h
  obtain ⟨x, y, _, hxy, joint, hu⟩ := anchored_avoid hc hs h
  have := Paths.binomial (fun _ _ _ ha hb => hxy.cup_or_cap ha hb) hu joint.symm.short
  simp at this

/-- It suffices to establish a one-sided bound for configurations of `2^m`
points, with a reduced cup bound. -/
theorem of_anchored_bound (bound : ∀ (m : ℕ), 1 ≤ m →
    ∀ x y : Fin (2^m) → ℝ, StrictMono x → UpperGeo.NoFlat x y →
    Paths.Joint (UpperGeo.Cup3 x y) (UpperGeo.Cap3 x y) Finset.univ (m + 1) →
    Paths.Short (UpperGeo.Cup3 x y) Finset.univ (m - 1) → False) :
    ∀ n ≥ 3, f n = 2^(n - 2) + 1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  apply (sharp_lower m).antisymm'
  apply Nat.sInf_le
  intro S hc hs
  by_contra h
  obtain ⟨x, y, hx, hxy, joint, hu⟩ := anchored_avoid hc hs h
  exact bound m (by omega) x y hx hxy joint hu

/-- The anchored estimate with the triangle of forbidden hooks removed. -/
theorem hook_upper (m : ℕ) :
    f (m + 2) ≤ (m - 1 + m).choose (m - 1) - (m - 1).choose 2 + 2 := by
  apply Nat.sInf_le
  intro S hc hs
  by_contra h
  obtain ⟨x, y, _, hxy, g, hu⟩ := anchored_avoid hc hs h
  have := Hooks.saving (fun _ _ _ a b => hxy.cup_or_cap a b) g hu
  rw [Fintype.card_fin] at this
  omega

/-- The sharp bound for pentagons via the eight-point obstruction. -/
theorem five : f 5 = 9 := by
  refine (show 9 ≤ f 5 from sharp_lower 3).antisymm' ?_
  apply Nat.sInf_le
  intro S hc hs
  by_contra h
  obtain ⟨x, y, _, hxy, g, hu⟩ := anchored_avoid (N := 8) (m := 3) hc hs h
  exact Paths.eight_obstruction (fun _ _ _ a b => hxy.cup_or_cap a b) g hu

theorem through_five (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) : f n = 2^(n-2) + 1 := by
  interval_cases n
  · exact (sharp_lower 1).antisymm' (anchored_upper 1)
  · exact (sharp_lower 2).antisymm' (anchored_upper 2)
  · exact five

/-- A counterexample at the first failing size must have a maximum polygon
in every subset of strictly more than half its vertices. -/
theorem critical_configuration (bad : ¬ (∀ n ≥ 3, f n = 2^(n - 2) + 1)) :
    ∃ m ≥ 4, ∃ S : Finset ℝ², S.card = 2^m + 1 ∧ NonTrilinear (S : Set ℝ²) ∧
      ¬HasConvexNGon (m + 2) (S : Set ℝ²) ∧
      ∀ T : Finset ℝ², T ⊆ S → 2^(m-1) < T.card → HasConvexNGon (m + 1) (T : Set ℝ²) := by
  classical
  let P (m : ℕ) := 1 ≤ m ∧ 2^m + 1 ∉ cardSet (m + 2)
  have ex : ∃ m, P m := by
    by_contra h
    apply bad
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [Nat.add_sub_cancel]
    exact (sharp_lower m).antisymm' (Nat.sInf_le (by by_contra hh; exact h ⟨m, by omega, hh⟩))
  let m := Nat.find ex
  obtain ⟨hm, hn⟩ : P m := Nat.find_spec ex
  have h4 : 4 ≤ m := by
    by_contra! hl
    apply hn
    have he := through_five (m+2) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at he
    rw [← he]
    exact Nat.sInf_mem ⟨_, binomial_mem m⟩
  have prev : 2^(m-1) + 1 ∈ cardSet (m + 1) := by
    rw [show m + 1 = m - 1 + 2 by omega]
    by_contra hh
    have le : m ≤ m - 1 := Nat.find_min' ex ⟨by omega, hh⟩
    omega
  unfold cardSet at hn
  simp only [Set.mem_setOf_eq] at hn
  push Not at hn
  obtain ⟨S, hc, hs, hb⟩ := hn
  refine ⟨m, h4, S, hc, hs, hb, ?_⟩
  intro T ht ht'
  obtain ⟨U, hu, hu'⟩ := Finset.exists_subset_card_eq (show 2^(m-1) + 1 ≤ T.card from ht')
  obtain ⟨V, hv, hv', hconv⟩ := prev U hu'
    (Set.Triplewise.mono (Finset.coe_subset.mpr (hu.trans ht)) hs)
  exact ⟨V, hv, hv'.trans (Finset.coe_subset.mpr hu), hconv⟩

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
