import Submission.E101.Process.Wire
import Submission.E101.Process.Valid
import Submission.E101.Process.OrbitLimit

/-! # Optional finite-source and limit-law clients of the wire API

`Wire` itself needs neither validity nor an orbit construction. Here the four
actual validity fields suffice; even the numerical source budget passes to
the root-law limit. For a subsequent ergodic selection retain finiteness of
the countably many integer-radius moments, not necessarily their values.
-/

namespace E101.Process
open MeasureTheory
open scoped ENNReal

theorem Valid.nameLaw {gap : ℝ} {x : Code} (h : Valid gap x) : NameLaw x :=
  ⟨h.refl_iff, h.symm, h.trans, h.same_data⟩

variable {gap c B : ℝ}

theorem root_nameLaw (S : Restart.Sample gap c B) (g : Cell) : NameLaw (rootCode S g) :=
  ⟨root_same_refl_iff S g, root_same_symm S g, root_same_trans S g, root_same_data S g⟩

/-- In the actual drawing the sampler counts exactly the geometric strip's
used source names, not the number of flags at live sites. -/
theorem root_stripCount_eq (S : Restart.Sample gap c B) (g : Cell) (M : ℝ) :
    stripCount (rootCode S g) M = ((stripWires S g M).card : ℝ≥0∞) := by
  rw [stripCount_eq_iSup_distinct (root_nameLaw S g)]; apply le_antisymm
  · exact iSup_le fun F ↦ Nat.cast_le.mpr (distinct_le_stripWires S g M F)
  · refine le_trans ?_ (le_iSup _ (sampleFlags S g))
    rw [distinct_eq_card_seen, seenStripWires_sampleFlags]

namespace IsRootLawLimit
variable {S : ℕ → Restart.Sample gap c B} {s : ℕ → ℕ} {μ : ProbabilityMeasure Code} (h : IsRootLawLimit S s μ)
include h

theorem lintegral_stripCount_le {M : ℝ} (hM : 0 ≤ M) :
    ∫⁻ x, stripCount x M ∂(μ : Measure Code) ≤ ENNReal.ofReal (B * (M + 1)) :=
  (lintegral_stripCount_eq (X := id) (h.ae_valid_patchLiftable.mono fun _ hx ↦ hx.1.nameLaw) M).trans_le
    (h.lintegral_iSup_distinct_le hM)

theorem ae_locallyFinite_wires : ∀ᵐ x ∂(μ : Measure Code), ∀ M : ℝ,
    {i : Flag | isRep x i ∧ |x.off i| < M}.Finite :=
  ae_locallyFinite_reps (X := id) measurable_id fun n ↦
    (h.lintegral_stripCount_le (Nat.cast_nonneg n)).trans_lt ENNReal.ofReal_lt_top

/-- Keep the score and *finite* strip first moments on one jointly ergodic
component. The source mean budget is not asserted on that component. -/
theorem exists_pairErgodic_wireMoments {score : Code → ℝ} (hi : Integrable score (μ : Measure Code)) :
    ∃ ν : ProbabilityMeasure Code,
      Stationary.PairErgodic (Code.shift (1,0)) (Code.shift (0,1)) (ν : Measure Code) ∧
      (∫ x, score x ∂(μ : Measure Code)) ≤ ∫ x, score x ∂(ν : Measure Code) ∧
      (∀ x ∈ (ν : Measure Code).support, Valid gap x ∧ PatchLiftable x) ∧
      (∀ M : ℝ, ∫⁻ x, stripCount x M ∂(ν : Measure Code) < ∞) := by
  obtain ⟨ν, he, hs, hull, hc⟩ := h.exists_pairErgodic
    (fun n : ℕ ↦ measurable_stripCount (n : ℝ))
    (fun n ↦ (h.lintegral_stripCount_le (Nat.cast_nonneg n)).trans_lt ENNReal.ofReal_lt_top) hi
  refine ⟨ν, he, hs, fun _ hx ↦ valid_patchLiftable_of_mem_orbitTailClosure (hull 0 hx), fun M ↦ ?_⟩
  obtain ⟨n, lt⟩ := exists_nat_gt M
  exact (lintegral_mono fun x ↦ stripCount_mono x lt.le).trans_lt (hc n)

end IsRootLawLimit
end E101.Process
