import Submission.E101.Process.OrbitLimitAverage
import Submission.E101.Process.OrbitLimitMoments

/-!
# Weak limits of finite-window orbit probabilities

The seed is allowed to change at every index. Compactness chooses the subsequence
once, before any translation, score, or count is tested.
-/

namespace E101.Process

open MeasureTheory Filter Topology TopologicalSpace Set
open scoped Pointwise symmDiff BoundedContinuousFunction ENNReal

variable {X G : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- One weakly converging subsequence of the given empirical laws, invariant under *all*
translations. No claim that its limit is ergodic. -/
structure IsOrbitLimit (shift : G → X → X) (W : ℕ → Finset G) (hW : ∀ n, (W n).Nonempty)
    (x : ℕ → X) (s : ℕ → ℕ) (μ : ProbabilityMeasure X) : Prop where
  strictMono : StrictMono s
  weak : Tendsto (fun j ↦ orbitLaw shift (W (s j)) (hW (s j)) (x (s j))) atTop (𝓝 μ)
  invariant : ∀ g, MeasurePreserving (shift g) (μ : Measure X) μ

section Extraction
variable [AddGroup G] [DecidableEq G] [MetrizableSpace X] (shift : G → X → X)
  (hc : ∀ g, Continuous (shift g)) (hadd : ∀ g k z, shift (g + k) z = shift g (shift k z))
  (W : ℕ → Finset G) (hW : ∀ n, (W n).Nonempty) (hboundary : VanishingBoundary W) (x : ℕ → X)

include hc hadd hboundary

/-- In fact *any* weak subsequential limit is invariant. The group need not be
countable. Only the composition part of the action law is used. -/
theorem isOrbitLimit_of_tendsto {s : ℕ → ℕ} {μ : ProbabilityMeasure X} (hs : StrictMono s)
    (hw : Tendsto (fun j ↦ orbitLaw shift (W (s j)) (hW (s j)) (x (s j))) atTop (𝓝 μ)) :
    IsOrbitLimit shift W hW x s μ := by
  refine ⟨hs, hw, fun g ↦ ⟨(hc g).measurable, ?_⟩⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (hc g).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw
  let fg := f.compContinuous ⟨shift g, hc g⟩
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ((ht fg).sub (ht f)) (squeeze_zero_norm'
    (a := fun j ↦ (((g +ᵥ W (s j)) ∆ W (s j)).card / ((W (s j)).card : ℝ)) * ‖f‖) ?_ ?_)
  · exact .of_forall fun j ↦ norm_integral_shift_sub_le shift hadd (W (s j)) (hW (s j))
      (x (s j)) g f f.norm_coe_le_norm
  · simpa only [Function.comp_apply, zero_mul] using ((hboundary g).comp hs.tendsto_atTop).mul_const ‖f‖

/-- Compact metrizable Borel state space, arbitrary nonempty finite Følner windows,
and varying deterministic seeds. No invariant probability is assumed. -/
theorem exists_orbitLimit [CompactSpace X] :
    ∃ s μ, IsOrbitLimit shift W hW x s μ := by
  obtain ⟨μ, s, hs, hw⟩ := CompactSpace.tendsto_subseq (fun n ↦ orbitLaw shift (W n) (hW n) (x n))
  exact ⟨s, μ, isOrbitLimit_of_tendsto shift hc hadd W hW hboundary x hs hw⟩

end Extraction

/-- Closure of the actually sampled translates, discarding all samples before `N`.
At `N = 0` this is the closed union-of-orbits hull (restricted to the windows). -/
def orbitTailClosure (shift : G → X → X) (W : ℕ → Finset G) (x : ℕ → X) (N : ℕ) : Set X :=
  closure {z | ∃ n ≥ N, ∃ g ∈ W n, shift g (x n) = z}

namespace IsOrbitLimit

variable {shift : G → X → X} {W : ℕ → Finset G} {hW : ∀ n, (W n).Nonempty}
  {x : ℕ → X} {s : ℕ → ℕ} {μ : ProbabilityMeasure X} (h : IsOrbitLimit shift W hW x s μ)

include h

section Support
variable [MetrizableSpace X]

/-- The complement is an open null event for all sufficiently late empirical laws. -/
theorem ae_mem_orbitTailClosure (N : ℕ) : ∀ᵐ z ∂(μ : Measure X), z ∈ orbitTailClosure shift W x N := by
  classical
  apply mem_ae_iff.mpr
  let C := orbitTailClosure shift W x N
  have ho : IsOpen Cᶜ := isClosed_closure.isOpen_compl
  have hzero : ∀ᶠ j in atTop,
      (orbitLaw shift (W (s j)) (hW (s j)) (x (s j)) : Measure X) Cᶜ = 0 := by
    filter_upwards [h.strictMono.tendsto_atTop.eventually_ge_atTop N] with j hj
    exact orbitLaw_apply_eq_zero _ _ _ _ fun g hg hn ↦ hn (subset_closure ⟨s j, hj, g, hg, rfl⟩)
  exact nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.weak ho).trans_eq
    ((liminf_congr hzero).trans (liminf_const _)))

/-- Support, not merely validity of a list of closed local axioms: every support
point can be approximated by translates of the given sources at arbitrarily late indices. -/
theorem support_subset_orbitTailClosure (N : ℕ) :
    (μ : Measure X).support ⊆ orbitTailClosure shift W x N :=
  Measure.support_subset_of_isClosed isClosed_closure (h.ae_mem_orbitTailClosure N)

theorem exists_translate_mem {z : X} (hz : z ∈ (μ : Measure X).support) (N : ℕ) {U : Set X}
    (hU : U ∈ 𝓝 z) : ∃ n ≥ N, ∃ g ∈ W n, shift g (x n) ∈ U := by
  obtain ⟨a, ha, n, hn, g, hg, rfl⟩ := mem_closure_iff_nhds.mp (h.support_subset_orbitTailClosure N hz) U hU
  exact ⟨n, hn, g, hg, ha⟩

end Support

/-- Weak convergence reads every fixed continuous score on this one subsequence. -/
theorem tendsto_integral [CompactSpace X] {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun j ↦ ∫ z, f z ∂(orbitLaw shift (W (s j)) (hW (s j)) (x (s j)) : Measure X))
      atTop (𝓝 (∫ z, f z ∂(μ : Measure X))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.weak (.mkOfCompact ⟨f, hf⟩)

/-- An eventual live-score lower bound passes without any loss. -/
theorem integral_ge [CompactSpace X] {f : X → ℝ} (hf : Continuous f) {b : ℝ}
    (hb : ∀ᶠ n in atTop, b ≤ ∫ z, f z ∂(orbitLaw shift (W n) (hW n) (x n) : Measure X)) :
    b ≤ ∫ z, f z ∂(μ : Measure X) :=
  ge_of_tendsto (h.tendsto_integral hf) (h.strictMono.tendsto_atTop.eventually hb)

/-- Upper bounds for arbitrarily many fixed lower semicontinuous counts hold on
this *same* limit. The count may take the value `∞`. -/
theorem lintegral_le [MetrizableSpace X] {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) {b : ℝ≥0∞}
    (hb : ∀ᶠ n in atTop, (∫⁻ z, f z ∂(orbitLaw shift (W n) (hW n) (x n) : Measure X)) ≤ b) :
    (∫⁻ z, f z ∂(μ : Measure X)) ≤ b := by
  have hsub : ∀ᶠ j in atTop, (∫⁻ z, f z ∂(orbitLaw shift (W (s j)) (hW (s j)) (x (s j)) : Measure X)) ≤ b :=
    h.strictMono.tendsto_atTop.eventually hb
  exact (weak_lintegral_le_liminf h.weak hf).trans ((liminf_le_liminf hsub).trans_eq (liminf_const _))

/-- Real-valued nonnegative counts with a finite budget remain integrable. -/
theorem integrable_integral_le [MetrizableSpace X] {f : X → ℝ} (hf : LowerSemicontinuous f)
    (hn : ∀ z, 0 ≤ f z) {b : ℝ}
    (hb : ∀ᶠ n in atTop, (∫ z, f z ∂(orbitLaw shift (W n) (hW n) (x n) : Measure X)) ≤ b) :
    Integrable f (μ : Measure X) ∧ (∫ z, f z ∂(μ : Measure X)) ≤ b :=
  weak_integrable_integral_le h.weak hf hn (fun j ↦ integrable_orbitLaw shift (W (s j)) _ _ f)
    (h.strictMono.tendsto_atTop.eventually hb)

end IsOrbitLimit
end E101.Process
