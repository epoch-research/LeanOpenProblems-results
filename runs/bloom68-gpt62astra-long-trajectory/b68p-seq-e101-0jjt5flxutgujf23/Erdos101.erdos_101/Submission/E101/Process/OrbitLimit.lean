import Submission.E101.Process.OrbitLimitStationary
import Submission.E101.Process.OrbitLimitWindow
import Submission.E101.Process.Encode

/-!
# Stationary weak limits of uniformly translated finite diagrams

* `exists_orbitLimit` (in `OrbitLimitCompact`) is independent of the encoder:
  arbitrary additive group, continuous shifts, varying states in a compact
  metrizable Borel space, nonempty finite windows with `VanishingBoundary`.
* `exists_rootWindow_orbitLimit` uses the checked centered integer squares;
  `exists_code_orbitLimit` takes arbitrary states of `Code`.
* For actual finite samples use `exists_rootLaw_limit`. Its `IsRootLawLimit`
  witness reads the encoder's `rootLaw` itself, retains the `c/49` live score
  and the `B*(M+1)` strip budget, and approximates support points with actual
  finite sources. Nothing here assumes a previously constructed process.
* `IsOrbitLimit.integral_ge`, `.lintegral_le`, `.integrable_integral_le` apply
  to other scores and counts, on exactly the same subsequence. `.pairInvariant`
  feeds `E101.Stationary`; `.exists_pairErgodic` is a separate selection, not
  a claim that an orbit limit must be ergodic.

With `Encode`, `StableAverage`, and `ErgComponent` already compiled, from `kernel/`:
```
./build.sh E101/Process/OrbitLimit{Average,Moments,Compact,Window,Stationary} E101/Process/OrbitLimit{,Audit}
```
-/

namespace E101.Process
open MeasureTheory Topology Filter TopologicalSpace
open scoped ENNReal

/-- Growing centered integer squares (`rootWindow r = [-r-2,r+2]² ∩ ℤ²`). -/
theorem exists_rootWindow_orbitLimit {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (shift : Cell → X → X)
    (hc : ∀ g, Continuous (shift g)) (hadd : ∀ g k z, shift (g + k) z = shift g (shift k z))
    (x : ℕ → X) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    ∃ s μ, IsOrbitLimit shift (fun n ↦ rootWindow (r n)) (fun n ↦ rootWindow_nonempty (r n)) x s μ :=
  exists_orbitLimit shift hc hadd _ _ (rootWindow_vanishingBoundary hr) x

/-- The genuine `Code.shift` action, with its given product topology and product σ-algebra. -/
theorem exists_code_orbitLimit (x : ℕ → Code) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    ∃ s μ, IsOrbitLimit Code.shift (fun n ↦ rootWindow (r n)) (fun n ↦ rootWindow_nonempty (r n)) x s μ :=
  exists_rootWindow_orbitLimit Code.shift Code.continuous_shift (fun g k z ↦ Code.shift_add z g k) x hr

variable {gap c B : ℝ}

/-- Specialization of the generic limit, not a new stationarity assumption. -/
abbrev IsRootLawLimit (S : ℕ → Restart.Sample gap c B) (s : ℕ → ℕ) (μ : ProbabilityMeasure Code) :=
  IsOrbitLimit Code.shift (fun n ↦ rootWindow (S n).L) (fun n ↦ rootWindow_nonempty (S n).L)
    (fun n ↦ encode (S n)) s μ

theorem exists_rootLaw_limit (S : ℕ → Restart.Sample gap c B) (hL : Tendsto (fun n ↦ (S n).L) atTop atTop) :
    ∃ s μ, IsRootLawLimit S s μ := exists_code_orbitLimit _ hL

namespace IsRootLawLimit
variable {S : ℕ → Restart.Sample gap c B} {s : ℕ → ℕ} {μ : ProbabilityMeasure Code} (h : IsRootLawLimit S s μ)
include h

theorem tendsto_rootLaw : Tendsto (fun j ↦ rootLaw (S (s j))) atTop (𝓝 μ) := h.weak

theorem live_lower : c / 49 ≤ ∫ z, liveAtZero z ∂(μ : Measure Code) :=
  h.integral_ge continuous_liveAtZero (.of_forall fun n ↦ integral_rootLaw_live_lower (S n))

/-- For every strip width and finite test window, not just a preselected list. -/
theorem integrable_distinct_le {M : ℝ} (hM : 0 ≤ M) (F : Finset Flag) :
    Integrable (fun z ↦ (distinct z M F : ℝ)) (μ : Measure Code) ∧
      (∫ z, (distinct z M F : ℝ) ∂(μ : Measure Code)) ≤ B * (M + 1) :=
  h.integrable_integral_le (lowerSemicontinuous_real_distinct M F) (fun _ ↦ Nat.cast_nonneg _)
    (.of_forall fun n ↦ integral_rootLaw_distinct_le (S n) hM F)

/-- Even the supremum over *all* finite flag windows has the same mean budget.
The finite tests form a countable directed family (combine two windows by union). -/
theorem lintegral_iSup_distinct_le {M : ℝ} (hM : 0 ≤ M) :
    (∫⁻ z, ⨆ F : Finset Flag, (distinct z M F : ℝ≥0∞) ∂(μ : Measure Code)) ≤ ENNReal.ofReal (B * (M + 1)) := by
  rw [lintegral_iSup_directed_of_measurable]
  · refine iSup_le fun F ↦ ?_
    obtain ⟨hi, hbd⟩ := h.integrable_distinct_le hM F
    have he := ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z ↦ Nat.cast_nonneg (distinct z M F))
    simp only [ENNReal.ofReal_natCast] at he
    exact he.symm.trans_le (ENNReal.ofReal_le_ofReal hbd)
  · exact fun F ↦ (continuous_of_discreteTopology : Continuous (Nat.cast : ℕ → ℝ≥0∞)).measurable.comp
      (lowerSemicontinuous_distinct M F).measurable
  · exact fun F H ↦ ⟨F ∪ H, fun _ ↦ Nat.cast_le.mpr (distinct_mono Finset.subset_union_left),
      fun _ ↦ Nat.cast_le.mpr (distinct_mono Finset.subset_union_right)⟩

/-- Every neighborhood of a support point is realized in an actual late finite
sample, by a root in the exact empirical window. In particular finite metric
and name tests can be imposed *jointly* by taking one product neighborhood. -/
theorem exists_rootCode_mem {z : Code} (hz : z ∈ (μ : Measure Code).support) (N : ℕ) {U : Set Code}
    (hU : U ∈ 𝓝 z) : ∃ n ≥ N, ∃ g ∈ rootWindow (S n).L, rootCode (S n) g ∈ U :=
  h.exists_translate_mem hz N hU

end IsRootLawLimit
end E101.Process
