import Mathlib
import Submission.E101.Stationary.ErgComponentExtract
import Submission.E101.Stationary.ErgComponentFactor
import Submission.E101.Stationary.ErgComponentZ2

/-!
# Stationary ergodic component extraction

For time and height translations on a standard Borel space, form
`hμ : PairInvariant t y μ` from the two measure-preservation proofs. For
commuting measurable equivalences just coerce both to functions; the proof
works even for two noncommuting, noninvertible endomorphisms. For an already
bundled lattice action see `pairInvariant_iff_z2` and `pairErgodic_iff_z2`.

* `hμ.componentKernel_barycenter`, `hμ.ae_component_ergodic`: actual
  Markov-kernel decomposition, not an assumption of decomposition.
* `hμ.exists_component` selects a label preserving two countable lists and at
  least the original integral of a score. `hμ.exists_positive_component` is
  the bounded nonnegative case; the score bounds may hold only a.e.
* `hμ.exists_component_over` selects on an extension, keeping the **exact**
  ergodic base law. It also applies to unbounded integrable scores.
* `hμ.exists_component_with` admits additional conull label tests, e.g.
  `hμ.ae_component_lintegral_lt_top` for extended nonnegative local counts.

No compact support, continuity, or pointwise/mean ergodic hypothesis. Local
counts remain integrable; their individual means need not all equal their
original means. A single score (of either sign) can be made no smaller.
-/

namespace E101.Stationary

open MeasureTheory Set Filter Function

variable {X E ι κ : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {t y : X → X} {μ ν : Measure X} {P : ι → X → Prop} {count : κ → X → E} {f : X → ℝ}

/-- Output contract for a selected component. The measure witnessing this
contract in the theorems below is a value of the disintegration kernel. -/
structure ComponentSelection (t y : X → X) (μ ν : Measure X) (P : ι → X → Prop)
    (count : κ → X → E) (f : X → ℝ) : Prop where
  probability : IsProbabilityMeasure ν
  ergodic : PairErgodic t y ν
  properties : ∀ i, ∀ᵐ x ∂ν, P i x
  counts : ∀ j, Integrable (count j) ν
  score_integrable : Integrable f ν
  score_ge : (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν

theorem ComponentSelection.score_pos (h : ComponentSelection t y μ ν P count f)
    (hpos : 0 < ∫ x, f x ∂μ) : 0 < ∫ x, f x ∂ν := hpos.trans_le h.score_ge

namespace PairInvariant

variable [StandardBorelSpace X] [IsProbabilityMeasure μ] [Countable ι] [Countable κ]
  (hμ : PairInvariant t y μ)

/-- Select on a further conull set of component labels. -/
theorem exists_component_with (hP : ∀ i, ∀ᵐ x ∂μ, P i x) (hcount : ∀ j, Integrable (count j) μ)
    (hf : Integrable f μ) {Q : ComponentLabel → Prop} (hQ : ∀ᵐ c ∂hμ.componentMix, Q c) :
    ∃ c, ComponentSelection t y μ (hμ.componentKernel c) P count f ∧ Q c := by
  obtain ⟨c, ⟨⟨he, hp, hn⟩, hq⟩, hi, hge⟩ :=
    hμ.exists_component_ge_of_ae hf ((hμ.ae_component_data hP hcount).and hQ)
  exact ⟨c, ⟨inferInstance, he, hp, hn, hi, hge⟩, hq⟩

/-- **Ergodic extraction** with a countable list of a.e. properties and a
countable list of integrable local counts. The selected score dominates its
original mean, so strict positivity passes with no quantitative loss. -/
theorem exists_component (hP : ∀ i, ∀ᵐ x ∂μ, P i x) (hcount : ∀ j, Integrable (count j) μ)
    (hf : Integrable f μ) : ∃ c, ComponentSelection t y μ (hμ.componentKernel c) P count f := by
  obtain ⟨c, hc, -⟩ := hμ.exists_component_with hP hcount hf (ae_of_all _ fun _ => True.intro)
  exact ⟨c, hc⟩

/-- Positive bounded observable, stated with a.e. rather than global bounds. -/
theorem exists_positive_component (hP : ∀ i, ∀ᵐ x ∂μ, P i x) (hcount : ∀ j, Integrable (count j) μ)
    (hm : AEMeasurable f μ) {M : ℝ} (hb : ∀ᵐ x ∂μ, f x ∈ Icc 0 M) (hpos : 0 < ∫ x, f x ∂μ) :
    ∃ c, ComponentSelection t y μ (hμ.componentKernel c) P count f ∧
      (∀ᵐ x ∂hμ.componentKernel c, f x ∈ Icc 0 M) ∧ 0 < ∫ x, f x ∂hμ.componentKernel c := by
  have hf : Integrable f μ := memLp_one_iff_integrable.mp (MemLp.of_bound hm.aestronglyMeasurable M
    (hb.mono fun _ hx => (Real.norm_of_nonneg hx.1).le.trans hx.2))
  obtain ⟨c, hc, hb'⟩ := hμ.exists_component_with hP hcount hf (hμ.ae_component_of_ae hb)
  exact ⟨c, hc, hb', hc.score_pos hpos⟩

/-- **Relative extraction** over an ergodic base. In addition to all the
selection data the chosen component projects by `π` to `β`, not just a law
with the same null sets. For a positive score use `ComponentSelection.score_pos`. -/
theorem exists_component_over {B : Type*} [MeasurableSpace B] [MeasurableSpace.CountablyGenerated B]
    {T Y : B → B} {β : Measure B} [IsProbabilityMeasure β] (hβ : PairErgodic T Y β)
    {π : X → B} (hπ : MeasurePreserving π μ β) (ht : π ∘ t =ᵐ[μ] T ∘ π) (hy : π ∘ y =ᵐ[μ] Y ∘ π)
    (hP : ∀ i, ∀ᵐ x ∂μ, P i x) (hcount : ∀ j, Integrable (count j) μ) (hf : Integrable f μ) :
    ∃ c, ComponentSelection t y μ (hμ.componentKernel c) P count f ∧ MeasurePreserving π (hμ.componentKernel c) β :=
  hμ.exists_component_with hP hcount hf (hμ.ae_component_factor hβ hπ ht hy)

end PairInvariant
end E101.Stationary
