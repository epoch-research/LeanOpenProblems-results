import Submission.GPY.LargeConductors
import Submission.GPY.Reduction

/-!
# Explicit Vaughan / Siegel–Walfisz reduction of the GPY zero-gap theorem

The theorems below prove that the concrete maximal BV proposition follows
from two explicit analytic propositions: the primitive Vaughan maximal mean
and small-conductor Siegel–Walfisz.  They are parameters, not axioms, in this
file.  `GPY.VaughanMean` subsequently proves the Vaughan input unconditionally;
`GPY.BVFromSW` composes that proof with the results here.  The
Siegel–Walfisz input is proved later in `GPY.UnconditionalDistribution`;
the final high-smoothing route avoids assuming the two original GPY
local-divisor propositions.
-/

open Filter Finset
open scoped BigOperators Topology

namespace GPY.BVViaVaughan

open GPY.ScaleBounds GPY.ConductorDecomposition GPY.BVViaPrimitive GPY.BVStandard
open GPY.VaughanReduction GPY.SmallConductors GPY.LargeConductors
open GPY.LocalUniformInput GPY.Reduction

/-- Split a nonnegative sum at any threshold, allowing the threshold to
exceed the upper endpoint. -/
theorem sum_Icc_le_small_add_tail (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (J Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, f n) ≤
      (∑ n ∈ Finset.Icc 1 J, f n) + ∑ n ∈ Finset.Ioc J Q, f n := by
  classical
  have hsub : Finset.Icc 1 Q ⊆ Finset.Icc 1 J ∪ Finset.Ioc J Q := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    by_cases h : n ≤ J
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn'.1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge h, hn'.2⟩)
  have hdisj : Disjoint (Finset.Icc 1 J) (Finset.Ioc J Q) := by
    apply Finset.disjoint_left.mpr
    intro n hsmall hlarge
    have h1 := (Finset.mem_Icc.mp hsmall).2
    have h2 := (Finset.mem_Ioc.mp hlarge).1
    omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn hnot => hf n)
  simpa only [Finset.sum_union hdisj] using h

/-- The primitive power-level mean follows from the explicit Vaughan and
Siegel–Walfisz inputs. -/
theorem primitiveMean_of_vaughan_and_SW
    (hV : VaughanPrimitiveMaximalMean) (hSW : SmallConductorSiegelWalfisz) :
    PrimitivePowerLevelPsiMean := by
  intro α hα hα' B
  obtain ⟨D, C, hC, hlarge⟩ := large_primitive_mean_of_vaughan hV α hα hα' B
  obtain ⟨E, hE, hsmall⟩ := small_primitive_mean_of_SW hSW D B
  refine ⟨E + C, by linarith, ?_⟩
  filter_upwards [hsmall, hlarge] with T hsmallT hlargeT
  let J := ⌊logScale T ^ D⌋₊
  let Q := ⌊(T : ℝ) ^ α⌋₊
  calc
    _ ≤ (∑ n ∈ Finset.Icc 1 J, primitiveWeighted T n) +
        ∑ n ∈ Finset.Ioc J Q, primitiveWeighted T n :=
      sum_Icc_le_small_add_tail (primitiveWeighted T) (primitiveWeighted_nonneg T) J Q
    _ ≤ E * (T : ℝ) / logScale T ^ B + C * (T : ℝ) / logScale T ^ B :=
      add_le_add hsmallT hlargeT
    _ = _ := by ring

/-- The two explicit analytic inputs imply power-level maximal BV. -/
theorem powerBV_of_vaughan_and_SW
    (hV : VaughanPrimitiveMaximalMean) (hSW : SmallConductorSiegelWalfisz) :
    PowerLevelEndpointBV :=
  powerBV_of_primitiveMean (primitiveMean_of_vaughan_and_SW hV hSW)

/-- The actual cofinal `C = 0` small-gap assertion, conditional on four
explicit analytic propositions; the Vaughan proposition is proved later. -/
theorem small_gap_of_vaughan_SW_and_uniform_local
    (hV : VaughanPrimitiveMaximalMean) (hSW : SmallConductorSiegelWalfisz)
    (hmass : UniformLocalMassEvaluation) (hprime : UniformLocalPrimeEvaluations) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_powerBV_and_uniform_local (powerBV_of_vaughan_and_SW hV hSW) hmass hprime

/-- Under the same four inputs, a strictly increasing subsequence of the
normalized gaps converges to the specified value `0`. -/
theorem zero_subsequence_of_vaughan_SW_and_uniform_local
    (hV : VaughanPrimitiveMaximalMean) (hSW : SmallConductorSiegelWalfisz)
    (hmass : UniformLocalMassEvaluation) (hprime : UniformLocalPrimeEvaluations) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  zero_subsequence_of_powerBV_and_uniform_local (powerBV_of_vaughan_and_SW hV hSW) hmass hprime

#print axioms sum_Icc_le_small_add_tail
#print axioms primitiveMean_of_vaughan_and_SW
#print axioms powerBV_of_vaughan_and_SW
#print axioms small_gap_of_vaughan_SW_and_uniform_local
#print axioms zero_subsequence_of_vaughan_SW_and_uniform_local

end GPY.BVViaVaughan
