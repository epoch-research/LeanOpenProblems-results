module
public import Submission.HypergraphRamsey
public import Submission.UpperGeometry
public import Submission.LowerBound

@[expose] public section

/-!
# Existence of the Erdős–Szekeres threshold, and its numerical lower bound

This file proves a deliberately nonsharp upper bound under the original
`NonTrilinear`, `ConvexIndep`, and `HasConvexNGon` definitions.  Color the
four-subsets by convex independence and use finite hypergraph Ramsey.  A
homogeneous set of at least five points cannot have the nonconvex color, by
`BaseCases.five_mem_cardSet`.  Carathéodory then makes the entire homogeneous
set convex independent.

In particular `Threshold.cardSet n` is nonempty for every `n`, so its infimum
is an actual threshold.  The verified lower construction now gives the
numerical inequality `2^(n-2)+1 ≤ Threshold.f n` for `n ≥ 3`.

Neither a sharp general upper bound nor the full original target is asserted.
-/

open EuclideanGeometry

namespace Erdos107Certificate.UpperExistence

/-- Explicit, very nonsharp upper bound: a two-color four-uniform Ramsey bound
with both target sizes `max n 5`.  See `FiniteRamsey.bound` for its recursion. -/
def upperBound (n : ℕ) : ℕ := FiniteRamsey.bound 4 (max n 5) (max n 5)

/-- Every sufficiently large general-position set contains a convex `n`-gon. -/
theorem hasConvexNGon_of_upperBound_le_card {n : ℕ} {P : Finset ℝ²}
    (hcard : upperBound n ≤ P.card) (hGP : NonTrilinear (P : Set ℝ²)) :
    HasConvexNGon n (P : Set ℝ²) := by
  classical
  let c : Finset ℝ² → Bool := fun Q => decide (ConvexIndep (Q : Set ℝ²))
  obtain ⟨S, hSP, hS, color, hmono⟩ :=
    FiniteRamsey.exists_homogeneous 4 (max n 5) c P hcard
  have hfive : 5 ≤ S.card := by
    rw [hS]
    exact le_max_right _ _
  obtain ⟨U, hUS, hU⟩ := Finset.exists_subset_card_eq hfive
  have hUGP : NonTrilinear (U : Set ℝ²) := Set.Triplewise.mono (hUS.trans hSP) hGP
  obtain ⟨Q, hQ, hQU, hQconv⟩ := BaseCases.five_mem_cardSet U hU hUGP
  have hQU' : Q ⊆ U := hQU
  have hcQ : c Q = true := by simp only [c, decide_eq_true_eq, hQconv]
  have hcolor : color = true := (hmono Q (hQU'.trans hUS) hQ).symm.trans hcQ
  have hSconv : ConvexIndep (S : Set ℝ²) := by
    apply convexIndep_of_all_four (by omega)
    intro T hTS hT
    have ht := hmono T hTS hT
    rw [hcolor] at ht
    exact of_decide_eq_true ht
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq
    (show n ≤ S.card by rw [hS]; exact le_max_left _ _)
  exact ⟨T, hT, hTS.trans hSP, convexIndep_mono hSconv hTS⟩

/-- The explicit nonsharp bound is an actual universal forcing cardinality. -/
theorem upperBound_mem_cardSet (n : ℕ) : upperBound n ∈ Threshold.cardSet n := by
  intro P hP hGP
  exact hasConvexNGon_of_upperBound_le_card hP.symm.le hGP

/-- The upper-threshold set is nonempty for every natural number, including
zero and the small degenerate target sizes. -/
theorem cardSet_nonempty (n : ℕ) : (Threshold.cardSet n).Nonempty :=
  ⟨upperBound n, upperBound_mem_cardSet n⟩

/-- The infimum in the problem's definition is itself a forcing threshold. -/
theorem f_mem_cardSet (n : ℕ) : Threshold.f n ∈ Threshold.cardSet n :=
  Nat.sInf_mem (cardSet_nonempty n)

/-- Thus the definition really gives a least threshold, not an empty-infimum default. -/
theorem f_isLeast (n : ℕ) : IsLeast (Threshold.cardSet n) (Threshold.f n) :=
  ⟨f_mem_cardSet n, fun _ h => Nat.sInf_le h⟩

/-- A numerical, nonsharp upper bound for the original threshold function. -/
theorem f_le_upperBound (n : ℕ) : Threshold.f n ≤ upperBound n :=
  Nat.sInf_le (upperBound_mem_cardSet n)

/-- The classical lower construction gives the actual numerical lower bound
once nonemptiness has been established. -/
theorem power_add_one_le_f (n : ℕ) (hn : 3 ≤ n) :
    2 ^ (n - 2) + 1 ≤ Threshold.f n :=
  Nat.succ_le_of_lt (LowerBound.power_lt_of_mem_cardSet hn (f_mem_cardSet n))

/-- The proved range; its upper endpoint is not claimed to be sharp. -/
theorem f_bounds (n : ℕ) (hn : 3 ≤ n) :
    2 ^ (n - 2) + 1 ≤ Threshold.f n ∧ Threshold.f n ≤ upperBound n :=
  ⟨power_add_one_le_f n hn, f_le_upperBound n⟩

end Erdos107Certificate.UpperExistence
