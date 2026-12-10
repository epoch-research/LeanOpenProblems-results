import Submission.PrimeDistribution
import Submission.SignedSums
import FormalConjecturesUtil

/-!
# Exact reductions for the strong B₃ asymptotic

The unconditional Bose–Chowla lower estimate reduces the original asymptotic
assertion to its sharp upper estimate. Its negation is consequently equivalent
to admissible sets exceeding the conjectured size by a fixed factor at
arbitrarily large indices. Neither of these remaining assertions is assumed.
This module is independent of the conjecture placeholders in `Submission.Spec`.
-/

open Filter Finset
open scoped Asymptotics Topology

namespace Erdos241.AsymptoticReduction

open Extremal BoseChowla PrimeDistribution

private lemma eventually_root_pos :
    ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  apply Real.rpow_pos_of_pos
  exact_mod_cast (show 0 < N by omega)

/-- Given the proved lower bound, only the upper half of ratio convergence remains. -/
theorem ratio_limit_iff_eventual_upper_ratio :
    Tendsto (fun N : ℕ => (maxCard N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3))
      atTop (𝓝 1) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (maxCard N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 + ε := by
  constructor
  · intro h ε hε
    exact ((tendsto_order.mp h).2 (1 + ε) (by linarith)).mono fun _ hN => hN.le
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [eventually_one_sub_le_ratio ((1 - a) / 2) (by linarith)]
        with N hN
      linarith
    · intro b hb
      filter_upwards [h ((b - 1) / 2) (by linarith)] with N hN
      linarith

/-- The requested asymptotic is equivalent to the sharp eventual upper estimate. -/
theorem equivalent_iff_eventual_upper :
    ((fun N : ℕ => (maxCard N : ℝ)) ~[atTop]
      (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (maxCard N : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [target_iff_ratio_limit, ratio_limit_iff_eventual_upper_ratio]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε, eventually_root_pos] with N hN hpos
    exact (div_le_iff₀ hpos).mp hN
  · intro h ε hε
    filter_upwards [h ε hε, eventually_root_pos] with N hN hpos
    exact (div_le_iff₀ hpos).mpr hN

/-- Failure of the asymptotic must be a frequent fixed-factor improvement,
not an occasional smaller value or a vanishing improvement. -/
theorem not_equivalent_iff_frequent_gain :
    (¬ ((fun N : ℕ => (maxCard N : ℝ)) ~[atTop]
      (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3)))) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ N : ℕ in atTop,
      (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) < (maxCard N : ℝ) := by
  rw [equivalent_iff_eventual_upper]
  simp only [not_forall, exists_prop, not_eventually, not_le]

/-- An equivalent counterexample formulation with actual finite sets, without
any reference to the admitted original theorem. -/
theorem not_equivalent_iff_arbitrarily_large_sets :
    (¬ ((fun N : ℕ => (maxCard N : ℝ)) ~[atTop]
      (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3)))) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
      ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ StrongB3 A ∧
        (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) < (A.card : ℝ) := by
  rw [not_equivalent_iff_frequent_gain]
  constructor
  · rintro ⟨ε, hε, hfreq⟩
    refine ⟨ε, hε, fun M => ?_⟩
    obtain ⟨N, hMN, hN⟩ := frequently_atTop.mp hfreq M
    obtain ⟨A, hA, hB, hcard⟩ := maxCard_attained N
    exact ⟨N, hMN, A, hA, hB, by simpa only [hcard] using hN⟩
  · rintro ⟨ε, hε, hsets⟩
    refine ⟨ε, hε, frequently_atTop.mpr fun M => ?_⟩
    obtain ⟨N, hMN, A, hA, hB, hgain⟩ := hsets M
    refine ⟨N, hMN, hgain.trans_le ?_⟩
    exact_mod_cast card_le_maxCard hA hB

/-- The unconditional bounds currently available in these modules. The two
leading coefficients differ; this does not assert the conjectured equivalence. -/
theorem eventually_ratio_bounds (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      1 - ε ≤ (maxCard N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ∧
      (maxCard N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤
        (6 : ℝ) ^ ((1 : ℝ) / 3) + ε :=
  (eventually_one_sub_le_ratio ε hε).and (SignedSums.eventually_ratio_le ε hε)

end Erdos241.AsymptoticReduction
