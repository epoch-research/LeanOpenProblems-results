import Submission.FoldedConditionalUpper
import Submission.BoseNinetyLowerBound

/-!
# Explicit conditional reduction of Erdős problem 241

Both assumptions below are unproved in this submission. The second is an
explicit one-sided folded-difference tail bound for an extremal set. The
results in this file use neither admitted theorem from `Submission.Spec`.
-/

open Filter Topology
open scoped Asymptotics

namespace Erdos241ConditionalResolution

/-- Relative prime-power gaps and the extremal folded-tail estimate together
imply convergence of the normalized extremal function. Both are explicit
hypotheses. -/
theorem ratio_tendsto_of_prime_power_gaps_and_tail
    (hgap : PrimePowerGap.RelativePrimePowerGaps)
    (htail : IndependentUpperConditional.ExistsGoodExtremizerTail) :
    Tendsto (fun N : ℕ => (Erdos241.f N 3 : ℝ) /
      (N : ℝ)^((1 : ℝ) / 3)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε / 2 := by linarith
  have hlo : ∀ᶠ N : ℕ in atTop,
      1 - ε / 2 ≤ (Erdos241.f N 3 : ℝ) / BoseAsymptotic.scale 3 N := by
    filter_upwards [PrimePowerGap.eventually_lower_of_prime_power_gaps hgap
      (r := 3) (by decide) (ε / 2) hε', eventually_ge_atTop 1] with N hN hpos
    exact (le_div_iff₀ (BoseAsymptotic.scale_pos (r := 3) (by omega))).2 hN
  obtain ⟨N₀, hN₀⟩ :=
    IndependentUpperConditional.upper_coefficient_of_tail htail (ε / 2) hε'
  filter_upwards [hlo, eventually_ge_atTop N₀, eventually_ge_atTop 1]
    with N hlow hN hNpos
  have hroot : 0 < BoseAsymptotic.scale 3 N :=
    BoseAsymptotic.scale_pos (by omega)
  have hup : (Erdos241.f N 3 : ℝ) / BoseAsymptotic.scale 3 N ≤ 1 + ε / 2 := by
    apply (div_le_iff₀ hroot).2
    simpa only [BoseAsymptotic.scale, Nat.cast_ofNat] using hN₀ N hN
  change 1 - ε / 2 ≤ (Erdos241.f N 3 : ℝ) /
    (N : ℝ)^((1 : ℝ) / 3) at hlow
  change (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ) / 3) ≤ 1 + ε / 2 at hup
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The exact asymptotic statement follows from the two indicated hypotheses;
this theorem does not assert either hypothesis. -/
theorem asymptotic_of_prime_power_gaps_and_tail
    (hgap : PrimePowerGap.RelativePrimePowerGaps)
    (htail : IndependentUpperConditional.ExistsGoodExtremizerTail) :
    (fun N ↦ (Erdos241.f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ)^((1 : ℝ) / 3)) := by
  have hne : ∀ᶠ N : ℕ in atTop, (N : ℝ)^((1 : ℝ) / 3) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).2
    (ratio_tendsto_of_prime_power_gaps_and_tail hgap htail)

/-- Ordinary relative prime gaps are a sufficient, stronger hypothesis. -/
theorem asymptotic_of_prime_gaps_and_tail
    (hgap : BoseAsymptotic.RelativePrimeGaps)
    (htail : IndependentUpperConditional.ExistsGoodExtremizerTail) :
    (fun N ↦ (Erdos241.f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ)^((1 : ℝ) / 3)) :=
  asymptotic_of_prime_power_gaps_and_tail (PrimePowerGap.of_relative_prime_gaps hgap) htail

/-- The checked Chebyshev estimates cover smaller factors unconditionally,
so the remaining prime-power input can be restricted to the explicitly defined
high-factor ψ increments. This hypothesis is not proved in the submission. -/
theorem asymptotic_of_high_psi_increments_and_tail
    (hψ : BoseNinetyLowerBound.HighPsiIncrements)
    (htail : IndependentUpperConditional.ExistsGoodExtremizerTail) :
    (fun N ↦ (Erdos241.f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ)^((1 : ℝ) / 3)) :=
  asymptotic_of_prime_power_gaps_and_tail
    (BoseNinetyLowerBound.high_psi_increments_iff_prime_power_gaps.mp hψ) htail

/-- A standard prime-number-theorem premise can replace the explicit
relative-gap hypothesis; the folded-tail hypothesis is still required. -/
theorem asymptotic_of_psi_and_tail
    (hψ : Chebyshev.psi ~[atTop] (id : ℝ → ℝ))
    (htail : IndependentUpperConditional.ExistsGoodExtremizerTail) :
    (fun N ↦ (Erdos241.f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ)^((1 : ℝ) / 3)) := by
  apply asymptotic_of_prime_gaps_and_tail _ htail
  exact BosePrimeGap.relative_prime_gaps_of_theta_equiv
    (BosePrimeGap.theta_equiv_of_psi_equiv hψ)

/-- An unbounded family of repetition-aware B₃ sets with a fixed positive
surplus would refute the asymptotic statement. The construction hypothesis is
not asserted here. -/
theorem not_asymptotic_of_unbounded_constructions (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ B : ℕ, ∃ N ≥ B, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ BoseCounting.IsBr A 3 ∧
      (1 + δ) * (N : ℝ)^((1 : ℝ) / 3) ≤ (A.card : ℝ)) :
    ¬ ((fun N ↦ (Erdos241.f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ)^((1 : ℝ) / 3))) := by
  intro hc
  have ht : Tendsto
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ) / 3))
      atTop (𝓝 1) := by
    apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hc
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with N hN
    exact ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hdist := (Metric.tendsto_nhds.mp ht) δ hδ
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hdist
  obtain ⟨N, hN, A, hsub, hBA, hlarge⟩ := h (max B 1)
  have hB_le : B ≤ N := (le_max_left _ _).trans hN
  have hNpos : 0 < N := by omega
  have hp : 0 < (N : ℝ)^((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNpos) _
  have hcard : (A.card : ℝ) ≤ (Erdos241.f N 3 : ℝ) := by
    have hnat : A.card ≤ Erdos241.f N 3 := by
      classical
      unfold Erdos241.f
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hBA⟩)
    exact_mod_cast hnat
  have hratio : 1 + δ ≤
      (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ) / 3) := by
    apply (le_div_iff₀ hp).2
    exact hlarge.trans hcard
  have hd : |(Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ) / 3) - 1| < δ := by
    simpa [Real.dist_eq] using hB N hB_le
  have := abs_lt.mp hd
  linarith

#print axioms not_asymptotic_of_unbounded_constructions
#print axioms ratio_tendsto_of_prime_power_gaps_and_tail
#print axioms asymptotic_of_prime_power_gaps_and_tail
#print axioms asymptotic_of_prime_gaps_and_tail
#print axioms asymptotic_of_high_psi_increments_and_tail
#print axioms asymptotic_of_psi_and_tail

end Erdos241ConditionalResolution
