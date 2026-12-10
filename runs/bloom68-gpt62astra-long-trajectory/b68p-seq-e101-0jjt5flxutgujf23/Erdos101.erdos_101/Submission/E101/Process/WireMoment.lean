import Submission.E101.Process.WireCount

/-! # First moments of marked wire observations

These results also apply when the sample is not just a code: `X` is its
measurable factor map to the lab code. In particular no marking is required
to descend to the factor. Name validity may hold only almost everywhere.
-/

namespace E101.Process
open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Code} {μ : Measure Ω}

/-- Integrate a sampler by summing over fixed Borel representative events. -/
theorem lintegral_wireSum (hX : Measurable X) {w : Ω → Flag → ℝ≥0∞} (hw : ∀ i, Measurable fun z ↦ w z i) :
    ∫⁻ z, wireSum (X z) (w z) ∂μ = ∑' i, ∫⁻ z in {z | isRep (X z) i}, w z i ∂μ := by
  simp only [wireSum_eq_tsum]
  have hs (i : Flag) : MeasurableSet {z | isRep (X z) i} := (measurableSet_isRep i).preimage hX
  rw [lintegral_tsum (fun i ↦ (Measurable.ite (hs i) (hw i) measurable_const).aemeasurable)]
  apply tsum_congr; intro i; rw [← lintegral_indicator (hs i)]; apply lintegral_congr
  intro z; by_cases hi : isRep (X z) i <;> simp [hi]

theorem lintegral_stripCount_eq (h : ∀ᵐ z ∂μ, NameLaw (X z)) (M : ℝ) :
    ∫⁻ z, stripCount (X z) M ∂μ = ∫⁻ z, ⨆ F : Finset Flag, (distinct (X z) M F : ℝ≥0∞) ∂μ :=
  lintegral_congr_ae (h.mono fun _ hz ↦ stripCount_eq_iSup_distinct hz M)

/-- Countably many budgets give simultaneous, actual local finiteness (not
a `toReal` convention at infinity). There is no uniform-in-radius bound. -/
theorem ae_locallyFinite_reps (hX : Measurable X)
    (hb : ∀ n : ℕ, ∫⁻ z, stripCount (X z) (n : ℝ) ∂μ < ∞) :
    ∀ᵐ z ∂μ, ∀ M : ℝ, {i : Flag | isRep (X z) i ∧ |(X z).off i| < M}.Finite := by
  have hn (n : ℕ) := ae_lt_top ((measurable_stripCount (n : ℝ)).comp hX) (hb n).ne
  filter_upwards [ae_all_iff.mpr hn] with z hz M
  obtain ⟨n, lt⟩ := exists_nat_gt M
  exact ((stripCount_lt_top_iff (X z) n).mp (hz n)).subset fun _ ⟨hr, hm⟩ ↦ ⟨hr, hm.trans lt⟩

variable {s : Set ℝ} {M : ℝ} {C : ℝ≥0∞} {w : Ω → Flag → ℝ≥0∞}

theorem lintegral_wireStrip_le (hX : Measurable X) (hs : s ⊆ {r | |r| < M})
    (hw : ∀ᵐ z ∂μ, ∀ i : Rep (X z), (X z).off i ∈ s → w z i ≤ C) :
    ∫⁻ z, wireStrip (X z) s (w z) ∂μ ≤ C * ∫⁻ z, stripCount (X z) M ∂μ :=
  (lintegral_mono_ae <| hw.mono fun _ hz ↦ wireStrip_le_mul_stripCount hs hz).trans_eq
    (lintegral_const_mul C ((measurable_stripCount M).comp hX))

/-- The real observable for a box mean is genuinely `L¹`. The extended mass
is finite a.e.; using `toReal` has not silently discarded infinite samples. -/
theorem wireStrip_firstMoment (hX : Measurable X) (hs : MeasurableSet s) (sub : s ⊆ {r | |r| < M})
    (hm : ∀ i, Measurable fun z ↦ w z i) (hw : ∀ᵐ z ∂μ, ∀ i : Rep (X z), (X z).off i ∈ s → w z i ≤ C)
    (hC : C < ∞) (hb : ∫⁻ z, stripCount (X z) M ∂μ < ∞) :
    (∀ᵐ z ∂μ, wireStrip (X z) s (w z) < ∞) ∧ Integrable (fun z ↦ (wireStrip (X z) s (w z)).toReal) μ := by
  have hfin := (lintegral_wireStrip_le hX sub hw).trans_lt (ENNReal.mul_lt_top hC hb)
  have meas := measurable_wireStrip hX hs hm
  exact ⟨ae_lt_top meas hfin.ne, integrable_toReal_of_lintegral_ne_top meas.aemeasurable hfin.ne⟩

theorem unitStrip_firstMoment (hX : Measurable X) (k : ℤ) (hm : ∀ i, Measurable fun z ↦ w z i)
    (hw : ∀ᵐ z ∂μ, ∀ i : Rep (X z), w z i ≤ C) (hC : C < ∞)
    (hb : ∫⁻ z, stripCount (X z) (|(k : ℝ)| + 1) ∂μ < ∞) :
    (∀ᵐ z ∂μ, unitStrip (X z) k (w z) < ∞) ∧ Integrable (fun z ↦ (unitStrip (X z) k (w z)).toReal) μ := by
  refine wireStrip_firstMoment hX measurableSet_Ico ?_ hm (hw.mono fun z hz i _ ↦ hz i) hC hb
  intro r ⟨hl, hr⟩; change |r| < |(k : ℝ)| + 1
  rw [abs_lt]; constructor <;> linarith [le_abs_self (k : ℝ), neg_le_abs (k : ℝ)]

end
end E101.Process
