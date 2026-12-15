import Submission.Erdos975SharpUpper975
import Submission.Erdos975TwoSidedWeak975
import Submission.Erdos975LowDegreeFromRoots
import Submission.Erdos975MiddleExistenceReduction
import Mathlib.Topology.Sequences

/-!
# A partial status for Erdős 975

Under exactly the hypotheses of `Erdos975.erdos_975`, the normalized
specification sum is eventually bounded above and bounded away from zero.
Compactness consequently gives a positive subsequential limit at increasing
natural cutoffs.  This does **not** assert convergence at all real cutoffs.
The final theorem also records the proved degree-at-most-two case and the
higher-degree equivalence with convergence of the normalized middle term.
-/

open Polynomial Filter
open scoped Topology

namespace Erdos975PartialStatus975

/-- All degrees: the exact real-cutoff normalized sum is eventually trapped
between two ordered positive constants. -/
theorem normalized_two_sided (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ᶠ x : ℝ in atTop,
        a ≤ Erdos975.Erdos975Sum f x / (x * Real.log x) ∧
          Erdos975.Erdos975Sum f x / (x * Real.log x) ≤ b := by
  obtain ⟨a, ha, hlo⟩ := Erdos975TwoSidedWeak975.erdos975_lower_log f hfdeg hirr hpos
  obtain ⟨b, _, hhi⟩ := Erdos975SharpUpper975.erdos975_sharp_upper f hfdeg hirr
  have hbound : ∀ᶠ x : ℝ in atTop,
      a ≤ Erdos975.Erdos975Sum f x / (x * Real.log x) ∧
        Erdos975.Erdos975Sum f x / (x * Real.log x) ≤ b := by
    filter_upwards [hlo, hhi, eventually_ge_atTop (2 : ℝ)] with x hloX hhiX hx
    have hden : 0 < x * Real.log x :=
      mul_pos (by linarith) (Real.log_pos (by linarith))
    exact ⟨(le_div_iff₀ hden).2 (by simpa only [mul_assoc] using hloX),
      (div_le_iff₀ hden).2 (by simpa only [mul_assoc] using hhiX)⟩
  obtain ⟨x, hx⟩ := hbound.exists
  exact ⟨a, b, ha, hx.1.trans hx.2, hbound⟩

/-- All degrees: some increasing sequence of natural cutoffs tends to infinity,
and the normalized specification sum along it converges to a positive real.
No assertion is made about uniqueness of the subsequential limit. -/
theorem positive_subsequence (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∃ c > (0 : ℝ), ∃ N : ℕ → ℕ,
      StrictMono N ∧ Tendsto N atTop atTop ∧
        Tendsto (fun k : ℕ ↦ Erdos975.Erdos975Sum f (N k : ℝ) /
          ((N k : ℝ) * Real.log (N k : ℝ))) atTop (𝓝 c) := by
  obtain ⟨a, b, ha, _, hbound⟩ := normalized_two_sided f hfdeg hirr hpos
  let u : ℕ → ℝ := fun n ↦ Erdos975.Erdos975Sum f (n : ℝ) /
    ((n : ℝ) * Real.log (n : ℝ))
  have hu : ∀ᶠ n : ℕ in atTop, u n ∈ Set.Icc a b := by
    simpa only [u, Set.mem_Icc] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hbound
  obtain ⟨c, hc, N, hN, hlim⟩ := isCompact_Icc.tendsto_subseq' hu.frequently
  refine ⟨c, lt_of_lt_of_le ha hc.1, N, hN, hN.tendsto_atTop, ?_⟩
  simpa only [u, Function.comp_def] using hlim

/-- A compact status statement: all degrees have the bounds and a positive
subsequential limit; degree at most two has the full limit; in degree at
least three the full limit exists exactly when the displayed middle term has
a finite nonnegative limit.  The latter convergence is not asserted. -/
theorem partial_status (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ᶠ x : ℝ in atTop,
        a ≤ Erdos975.Erdos975Sum f x / (x * Real.log x) ∧
          Erdos975.Erdos975Sum f x / (x * Real.log x) ≤ b) ∧
    (∃ c > (0 : ℝ), ∃ N : ℕ → ℕ,
      StrictMono N ∧ Tendsto N atTop atTop ∧
        Tendsto (fun k : ℕ ↦ Erdos975.Erdos975Sum f (N k : ℝ) /
          ((N k : ℝ) * Real.log (N k : ℝ))) atTop (𝓝 c)) ∧
    (f.natDegree ≤ 2 → ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c)) ∧
    (3 ≤ f.natDegree →
      ((∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
          Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c)) ↔
       (∃ v ≥ (0 : ℝ), Tendsto (fun N : ℕ ↦
          Erdos975MiddlePairingReduction.diagonalMiddleSum f N /
            ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 v)))) := by
  exact ⟨normalized_two_sided f hfdeg hirr hpos,
    positive_subsequence f hfdeg hirr hpos,
    fun hd ↦ Erdos975LowDegreeFromRoots.erdos_975_degree_le_two f hfdeg hd hirr hpos,
    fun hd ↦ Erdos975MiddleExistenceReduction.higher_degree_existence_only_reduction
      f hd hirr hpos⟩

#print axioms normalized_two_sided
#print axioms positive_subsequence
#print axioms partial_status

end Erdos975PartialStatus975
