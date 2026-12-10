import FormalConjecturesUtil
import Submission.B3Packing
import Submission.AsymptoticCriteria
import Submission.BoseChowla
import Submission.TauberianBoseChowla
import Submission.SharpCriterion

/-!
# Erdős Problem 241

*References:*
- [erdosproblems.com/30](https://www.erdosproblems.com/30)
- [erdosproblems.com/241](https://www.erdosproblems.com/241)
- [BoCh62] Bose, R. C. and Chowla, S., Theorems in the additive theory of numbers. Comment. Math.
  Helv. (1962/63), 141-147.
- [Gr01] Green, Ben, The number of squares and {$B_h[g]$} sets. Acta Arith. (2001), 365-390.
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [Wh24] White, Ethan Patrick, An optimal $L^2$ autoconvolution inequality. Canad. Math. Bull.
  67 (2024), 108-121. [doi:10.4153/S0008439523000565](https://doi.org/10.4153/S0008439523000565)
-/

open Filter Finset
open scoped Asymptotics

namespace Erdos241

/--
Is it true that $f(N)\sim N^{1/3}$?

Originally asked to Erdős by Bose.

This is discussed in problem C11 of Guy's collection [Gu04].
-/
theorem erdos_241 :
    (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  sorry

/--
The conjecture that the size of the set $A\subseteq \{1,\ldots,N\}$ is asymptotically $N^{1/r}$.
-/
def BoseChowlaConjecture (r : ℕ) : Prop :=
  (fun N ↦ (f N r : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / r))

/-- A uniform cubic-density improvement along unbounded interval sizes would
refute the conjecture. This criterion does not use `erdos_241`. -/
theorem not_boseChowla_of_dense_family {c : ℝ} (hc : 1 < c)
    (hfamily : ∀ K : ℕ, ∃ N : ℕ, K ≤ N ∧ ∃ A : Finset ℕ,
      A ⊆ Icc 1 N ∧ B3Packing.StrongB3 A ∧ c * (N : ℝ) ≤ (A.card : ℝ) ^ 3) :
    ¬ BoseChowlaConjecture 3 := by
  unfold BoseChowlaConjecture
  apply B3Packing.not_equivalent_of_frequent_cubic_lower hc
  apply Filter.frequently_atTop.mpr
  intro K
  obtain ⟨N, hKN, A, hAN, hA, hlarge⟩ := hfamily K
  refine ⟨N, hKN, hlarge.trans ?_⟩
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
    exact_mod_cast card_le_f_three hAN hA) 3

end Erdos241

theorem Erdos241.erdos_241.disproof : ¬ (type_of% @Erdos241.erdos_241) := sorry
