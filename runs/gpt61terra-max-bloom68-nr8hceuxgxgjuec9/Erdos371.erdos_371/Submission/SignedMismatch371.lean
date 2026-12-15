import Submission.Truncated371

/-!
# Signed versus unsigned errors of a periodic predictor

The absolute mismatch count need not be small for the predictor to have the
correct *aggregate* density.  This module checks the exact distinction: for
any fixed cutoff at least two, the ordinary-density target is equivalent to
cancellation between missed rises and false rises.  It does not prove that
cancellation and does not import the specification.
-/

open Filter Finset
open scoped BigOperators Topology

noncomputable section

namespace Erdos371SignedMismatch

/-- Actual rises which the cutoff predictor calls falls. -/
def missedRiseCount (B N : ℕ) : ℝ :=
  (((Finset.range N).filter fun n =>
    Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ∧
      ¬ Erdos371Truncated.truncatedPrimeFactor B n <
        Erdos371Truncated.truncatedPrimeFactor B (n + 1)).card : ℝ)

/-- Predicted rises which are actually falls. -/
def falseRiseCount (B N : ℕ) : ℝ :=
  (((Finset.range N).filter fun n =>
    ¬ Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ∧
      Erdos371Truncated.truncatedPrimeFactor B n <
        Erdos371Truncated.truncatedPrimeFactor B (n + 1)).card : ℝ)

/-- The two error directions exactly account for the difference of rise
counts, at every finite cutoff. -/
theorem rise_difference_eq_signed_errors (B N : ℕ) :
    Erdos371Aux.rise N - Erdos371Truncated.riseCount B N =
      missedRiseCount B N - falseRiseCount B N := by
  have hp (n : ℕ) :
      (if Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) then (1 : ℝ) else 0) -
        (if Erdos371Truncated.truncatedPrimeFactor B n <
          Erdos371Truncated.truncatedPrimeFactor B (n + 1) then 1 else 0) =
      (if Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ∧
          ¬ Erdos371Truncated.truncatedPrimeFactor B n <
            Erdos371Truncated.truncatedPrimeFactor B (n + 1) then 1 else 0) -
        (if ¬ Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ∧
          Erdos371Truncated.truncatedPrimeFactor B n <
            Erdos371Truncated.truncatedPrimeFactor B (n + 1) then 1 else 0) := by
    by_cases ha : Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) <;>
      by_cases hb : Erdos371Truncated.truncatedPrimeFactor B n <
        Erdos371Truncated.truncatedPrimeFactor B (n + 1) <;>
      simp [ha, hb]
  have hs := Finset.sum_congr rfl (fun n (_ : n ∈ Finset.range N) => hp n)
  simp only [Finset.sum_sub_distrib, Finset.sum_boole] at hs
  exact hs

/-- The two directional error counts sum to the ordinary number of
actual/proxy sign mismatches. -/
theorem error_counts_sum_to_mismatches (B N : ℕ) :
    missedRiseCount B N + falseRiseCount B N =
      (Erdos371Truncated.signMismatchCount B N : ℝ) := by
  have hp (n : ℕ) :
      (if Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ∧
          ¬ Erdos371Truncated.truncatedPrimeFactor B n <
            Erdos371Truncated.truncatedPrimeFactor B (n + 1) then (1 : ℝ) else 0) +
      (if ¬ Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ∧
          Erdos371Truncated.truncatedPrimeFactor B n <
            Erdos371Truncated.truncatedPrimeFactor B (n + 1) then 1 else 0) =
      (if Erdos371Truncated.actualSign n ≠ Erdos371Truncated.sign B n then 1 else 0) := by
    by_cases ha : Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) <;>
      by_cases hb : Erdos371Truncated.truncatedPrimeFactor B n <
        Erdos371Truncated.truncatedPrimeFactor B (n + 1) <;>
      norm_num [Erdos371Truncated.actualSign, Erdos371Truncated.sign, ha, hb]
  have hs := Finset.sum_congr rfl (fun n (_ : n ∈ Finset.range N) => hp n)
  simp only [Finset.sum_add_distrib, Finset.sum_boole] at hs
  exact hs

/-- The target density is exactly the limiting actual rise proportion. -/
lemma actual_density_iff_rise_mean :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) ↔
      Tendsto (fun N : ℕ => Erdos371Aux.rise N / (N : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hcard (N : ℕ) :
      (({n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)} ∩ Set.Iio N).ncard : ℝ) =
        Erdos371Aux.rise N := by
    unfold Erdos371Aux.rise
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  unfold Set.HasDensity Set.partialDensity
  simp only [Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, hcard]

/-- The fixed-cutoff proxy rise proportion has limit one half. -/
lemma proxy_rise_mean (B : ℕ) (hB : 2 ≤ B) :
    Tendsto (fun N : ℕ => Erdos371Truncated.riseCount B N / (N : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h := Erdos371Truncated.truncated_rise_hasDensity B hB
  have hcard (N : ℕ) :
      (({n : ℕ | Erdos371Truncated.truncatedPrimeFactor B n <
          Erdos371Truncated.truncatedPrimeFactor B (n + 1)} ∩ Set.Iio N).ncard : ℝ) =
        Erdos371Truncated.riseCount B N := by
    unfold Erdos371Truncated.riseCount
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  unfold Set.HasDensity Set.partialDensity at h
  simpa only [Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, hcard] using h

/-- For each fixed proxy, the exact ordinary-density statement holds if and
only if the two directional mismatch counts differ by `o(N)`.  This does
not assert cancellation, nor that the unsigned mismatch proportion vanishes. -/
theorem target_iff_signed_error_cancellation (B : ℕ) (hB : 2 ≤ B) :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) ↔
      Tendsto (fun N : ℕ => (missedRiseCount B N - falseRiseCount B N) / (N : ℝ))
        atTop (𝓝 0) := by
  rw [actual_density_iff_rise_mean]
  have hproxy := proxy_rise_mean B hB
  have heq (N : ℕ) : (missedRiseCount B N - falseRiseCount B N) / (N : ℝ) =
      Erdos371Aux.rise N / N - Erdos371Truncated.riseCount B N / N := by
    rw [← rise_difference_eq_signed_errors B N, sub_div]
  constructor
  · intro h
    have hh := h.sub hproxy
    simp only [sub_self] at hh
    exact hh.congr (fun N => (heq N).symm)
  · intro h
    have hh := h.add hproxy
    simp only [zero_add] at hh
    apply hh.congr
    intro N
    rw [heq]
    ring

/-- If the target holds and the total mismatch fraction has an eventual
lower bound, then each of the two opposite-direction mismatch fractions has
approximately half of that lower bound.  The total-error bound and the target
are explicit hypotheses. -/
theorem directional_errors_of_target (B : ℕ) (hB : 2 ≤ B) (κ ε : ℝ) (hε : 0 < ε)
    (htarget : {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2))
    (hmismatch : ∀ᶠ N : ℕ in atTop,
      κ ≤ (Erdos371Truncated.signMismatchCount B N : ℝ) / N) :
    ∀ᶠ N : ℕ in atTop,
      (κ - ε) / 2 ≤ missedRiseCount B N / N ∧
      (κ - ε) / 2 ≤ falseRiseCount B N / N := by
  have hcancel := (target_iff_signed_error_cancellation B hB).mp htarget
  have hsmall : ∀ᶠ N : ℕ in atTop,
      |(missedRiseCount B N - falseRiseCount B N) / N| < ε := by
    simpa only [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.mp hcancel) ε hε
  filter_upwards [hmismatch, hsmall] with N hm hs
  have hs' := abs_lt.mp hs
  rw [← error_counts_sum_to_mismatches B N, add_div] at hm
  rw [sub_div] at hs'
  constructor <;> linarith [hs'.1, hs'.2]

end Erdos371SignedMismatch

#print axioms Erdos371SignedMismatch.rise_difference_eq_signed_errors
#print axioms Erdos371SignedMismatch.error_counts_sum_to_mismatches
#print axioms Erdos371SignedMismatch.target_iff_signed_error_cancellation
#print axioms Erdos371SignedMismatch.directional_errors_of_target
