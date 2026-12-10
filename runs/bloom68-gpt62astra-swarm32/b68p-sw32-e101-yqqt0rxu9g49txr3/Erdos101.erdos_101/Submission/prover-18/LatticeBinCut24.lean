import Submission.MaskedCut24

/-! # Transfer of closed real slab profiles to a lattice cut on the same names

The profile provider is used at a single genuine full-plane model, the ordinary suspension.
The rational bins are selected *before* invoking it.  All covariance is on live names,
per time a.e., and the cuts downstairs are on the original names (not on tag values).
-/

noncomputable section
namespace E101LatticeBinCut24
open Set Filter MeasureTheory Erdos101.Ordinary29 E101Ord24 E101CrossUI24 E101MaskedCut24
open E101Susp24 (Phase phase)
open scoped ENNReal Topology E101Ord24

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- What is returned downstairs. `Good` and the cost use the same two raw masked rosters. -/
abbrev Cut (μ : Measure X) (L : Layout X) (A B : X → ℕ → Prop) : Prop :=
  ∃ c Λ : ℝ, 0 < c ∧ 0 < Λ ∧
    Tendsto (fun n => μ.real {x | ¬ Good (cnt L A) (cnt L B) c Λ n x}) atTop (𝓝 0) ∧
    ∀ E : ℕ → Set X, (∀ n, MeasurableSet (E n)) →
      Tendsto (fun n => μ.real (E n)) atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ x in E n,
        1 + ENNReal.ofReal (normProduct (cnt L A) (cnt L B) (2*n+2) x) ∂μ) atTop (𝓝 0)

variable [AddAction Site X] (O : OrdinaryModel lattice μ) {P Q : X → ℕ → Prop}

/-- The selected closed halves contain genuine slopes, even if the original masks did not
come with any angular support or positive intensity information. -/
lemma bin_bounds {q r : ℚ} (hc : ∃ᵐ x ∂μ, Cooccur O (lowerMask O P q) (upperMask O Q r) x) :
    -O.M ≤ (q : ℝ) ∧ (r : ℝ) ≤ O.M := by
  obtain ⟨x, ⟨i, hi, _, hq⟩, j, hj, _, hr⟩ := hc.exists
  exact ⟨((abs_le.mp (O.bound x i hi)).1).trans hq,
    hr.trans (abs_le.mp (O.bound x j hj)).2⟩

/-- Co-occurrence on a frequent lattice sample stays frequent under the *actual* phase law;
this uses positive-measure phases, never the zero phase. -/
lemma frequent_up {A B : X → ℕ → Prop} (hc : ∃ᵐ x ∂μ, Cooccur O A B x) :
    ∃ᵐ z ∂(phase.prod μ),
      (∃ i ∈ (model O).layout.line z, up A z i) ∧ ∃ j ∈ (model O).layout.line z, up B z j := by
  intro hn
  obtain ⟨p,hp⟩ := (Measure.ae_ae_of_ae_prod hn).exists
  exact hc hp

/-- Public transfer with an arbitrary real-profile proof. Only the selected suspended bins
are requested. In particular no global probability or positivity of either mask is input.
The provider receives witnesses that the clamped slope ranges are nonempty if it uses them. -/
theorem select_and_cut
    (mP : ∀ i, MeasurableSet {x | P x i}) (mQ : ∀ i, MeasurableSet {x | Q x i})
    (h : ∃ᵐ x ∂μ, ∃ i ∈ O.layout.line x, P x i ∧
         ∃ j ∈ O.layout.line x, Q x j ∧ O.layout.m x i < O.layout.m x j)
    (solve : ∀ q r : ℚ, q < r → -O.M ≤ (q : ℝ) → (r : ℝ) ≤ O.M →
      (∃ᵐ x ∂μ, Cooccur O (lowerMask O P q) (upperMask O Q r) x) →
      ∃ a b : ℝ, Profiles (phase.prod μ)
        (cnt (model O).layout (up (lowerMask O P q)))
        (cnt (model O).layout (up (upperMask O Q r))) a b) :
    ∃ q r : ℚ, q < r ∧
      (∃ᵐ x ∂μ, Cooccur O (lowerMask O P q) (upperMask O Q r) x) ∧
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Profiles (phase.prod μ)
        (cnt (model O).layout (up (lowerMask O P q)))
        (cnt (model O).layout (up (upperMask O Q r))) a b) ∧
      Cut μ O.layout (lowerMask O P q) (upperMask O Q r) := by
  obtain ⟨q,r,hqr,hc⟩ := exists_bins O h
  obtain ⟨hq,hr⟩ := bin_bounds O hc
  obtain ⟨a,b,H⟩ := solve q r hqr hq hr hc
  obtain ⟨ha,hb⟩ := positive_profiles O H hc
  exact ⟨q,r,hqr,hc,⟨a,b,ha,hb,H⟩,cut_inputs O (lower_meas O mP q) (upper_meas O mQ r) H hc⟩

/-- Literal upper/lower mask inputs to the real producer, after phase lifting. -/
lemma bin_inputs {q r : ℚ} (mP : ∀ i, MeasurableSet {x | P x i})
    (mQ : ∀ i, MeasurableSet {x | Q x i}) (cP : Cov O P) (cQ : Cov O Q) :
    let A := up (lowerMask O P q); let B := up (upperMask O Q r)
    (∀ i, MeasurableSet {z | A z i}) ∧ (∀ i, MeasurableSet {z | B z i}) ∧
    Cov (model O) A ∧ Cov (model O) B ∧
    (∀ z i, i ∈ (model O).layout.line z → A z i → (model O).layout.m z i ≤ q) ∧
    (∀ z j, j ∈ (model O).layout.line z → B z j → (r : ℝ) ≤ (model O).layout.m z j) := by
  exact ⟨fun i => measurable_snd (lower_meas O mP q i), fun i => measurable_snd (upper_meas O mQ r i),
    cov_up O (cov_lower O cP q), cov_up O (cov_upper O cQ r),
    fun _ _ _ hi => hi.2, fun _ _ _ hj => hj.2⟩

end E101LatticeBinCut24
