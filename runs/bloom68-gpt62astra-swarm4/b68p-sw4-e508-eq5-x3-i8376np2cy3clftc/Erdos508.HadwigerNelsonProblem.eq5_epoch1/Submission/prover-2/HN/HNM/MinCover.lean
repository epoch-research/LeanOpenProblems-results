import Submission.HN.HNM.MinProfile

/-! # Closedness of the finite-label covering inequality -/
open Set MeasureTheory Filter Topology

namespace HNM.Profiles
noncomputable section

theorem covers_iff {k : ℕ} (w : Profile k) : Covers w ↔
    ∀ (s : Set ℂ) (hs : MeasurableSet s), weight.real s ≤ ∑ i, mass (w i).1 hs := by
  have ih : Integrable (fun x => ∑ i, (w i).field x) weight :=
    integrable_finsetSum _ fun i _ => (w i).integrable_field
  have eqn (s : Set ℂ) (hs : MeasurableSet s) :
      (∫ x in s, ∑ i, (w i).field x ∂weight) = ∑ i, mass (w i).1 hs := by
    rw [integral_finsetSum _ fun i _ => (w i).integrable_field.integrableOn]
    exact Finset.sum_congr rfl fun i _ => ((w i).mass_field hs).symm
  change (∀ᵐ x ∂(volume : Measure ℂ), 1 ≤ ∑ i, (w i).field x) ↔ _
  rw [← ae_toFinite (μ := (volume : Measure ℂ))]
  refine ⟨fun h s hs => ?_, fun h => ?_⟩
  · simpa only [setIntegral_const, smul_eq_mul, mul_one, eqn s hs] using setIntegral_mono_ae (s := s)
      (integrable_const (μ := weight) (1 : ℝ)).integrableOn ih.integrableOn h
  · apply ae_le_of_forall_setIntegral_le (integrable_const (μ := weight) (1 : ℝ)) ih
    intro s hs _; simpa only [setIntegral_const, smul_eq_mul, mul_one, eqn s hs] using h s hs

theorem isClosed_covers (k : ℕ) : IsClosed {w : Profile k | Covers w} := by
  simp_rw [covers_iff, ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun hs => isClosed_le continuous_const ?_
  exact continuous_finsetSum _ fun i _ => ((continuous_mass hs).comp continuous_subtype_val).comp (continuous_apply i)

end
end HNM.Profiles
