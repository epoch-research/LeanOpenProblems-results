import Submission.Erdos975GoodPrimeTailBound
import Submission.Erdos975ConditionalHarmonic

/-!
# Real-cutoff and harmonic forms of the positive root mean

These are standard consequences of the ordinary root mean.  In particular,
the harmonic statement is useful for small-divisor decompositions, but does
not settle the middle-divisor range for higher-degree polynomials.
-/

open Polynomial Filter Finset Topology
namespace Erdos975RootMeanConsequences

open Erdos975SourceAudit Erdos975RootPositiveMean

lemma Ioc_zero_eq_Icc_one (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
  ext q
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- Any natural-cutoff arithmetic mean also converges with a real cutoff. -/
theorem real_cutoff_mean_of_nat (a : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun N : ℕ ↦ (∑ q ∈ Finset.Ioc 0 N, a q) / (N : ℝ))
      atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ (∑ q ∈ Finset.Ioc 0 ⌊x⌋₊, a q) / x) atTop (𝓝 c) := by
  have h₁ := h.comp (tendsto_nat_floor_atTop (α := ℝ))
  have h₂ := tendsto_nat_floor_div_atTop (R := ℝ)
  have hmul : Tendsto (fun x : ℝ ↦
      ((∑ q ∈ Finset.Ioc 0 ⌊x⌋₊, a q) / (⌊x⌋₊ : ℝ)) * ((⌊x⌋₊ : ℝ) / x))
      atTop (𝓝 c) := by simpa using h₁.mul h₂
  apply hmul.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hne : (⌊x⌋₊ : ℝ) ≠ 0 := by
    have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    exact Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- The same positive constant governs the ordinary natural-cutoff mean,
the real-cutoff mean, and the logarithmically normalized harmonic root sum. -/
theorem positive_root_mean_and_harmonic_of_irreducible (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ c > (0 : ℝ),
      Tendsto (fun N : ℕ ↦ (∑ q ∈ Finset.Ioc 0 N, polynomialRootCoeff f q) / (N : ℝ))
        atTop (𝓝 c) ∧
      Tendsto (fun x : ℝ ↦ (∑ q ∈ Finset.Ioc 0 ⌊x⌋₊, polynomialRootCoeff f q) / x)
        atTop (𝓝 c) ∧
      Tendsto (fun N : ℕ ↦ (∑ q ∈ Finset.Ioc 0 N,
        polynomialRootCoeff f q / (q : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 c) := by
  obtain ⟨c, hc, hmean⟩ := rootCoeff_positive_mean_of_irreducible f hfdeg hirr
  have hmean' : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 c) := by
    simpa only [Ioc_zero_eq_Icc_one] using hmean
  have hhar := Erdos975ConditionalHarmonic.mean_to_harmonic
    (fun q ↦ polynomialRootCoeff f q) c hmean'
  exact ⟨c, hc, hmean, real_cutoff_mean_of_nat _ c hmean,
    by simpa only [Ioc_zero_eq_Icc_one] using hhar⟩

/-- Primitive irreducibility suffices, with no explicit degree hypothesis. -/
theorem positive_root_mean_and_harmonic_of_primitive_irreducible (f : ℤ[X])
    (hprim : f.IsPrimitive) (hirr : Irreducible f) :
    ∃ c > (0 : ℝ),
      Tendsto (fun N : ℕ ↦ (∑ q ∈ Finset.Ioc 0 N, polynomialRootCoeff f q) / (N : ℝ))
        atTop (𝓝 c) ∧
      Tendsto (fun x : ℝ ↦ (∑ q ∈ Finset.Ioc 0 ⌊x⌋₊, polynomialRootCoeff f q) / x)
        atTop (𝓝 c) ∧
      Tendsto (fun N : ℕ ↦ (∑ q ∈ Finset.Ioc 0 N,
        polynomialRootCoeff f q / (q : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 c) :=
  positive_root_mean_and_harmonic_of_irreducible f
    (natDegree_ne_zero_of_primitive_irreducible f hprim hirr) hirr

#print axioms real_cutoff_mean_of_nat
#print axioms positive_root_mean_and_harmonic_of_irreducible
#print axioms positive_root_mean_and_harmonic_of_primitive_irreducible

end Erdos975RootMeanConsequences
