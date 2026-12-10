import Submission.E101.Linear.BundleField
import Submission.E101.Process.Record

/-! # Constant rank and a strict common domain

Only the *pair* of coordinate shifts is ergodic. We use invariant rank
strata and intersect a Borel conull set over the entire countable orbit;
none of the resulting exceptional sets depend on a vector or a chart.
-/
namespace E101.Bundle
open Process Stationary MeasureTheory Set Filter Module
noncomputable section
variable {Ω I : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω}

abbrev ErgodicLaw (μ : Measure Ω) := PairErgodic (((1,0) : Cell) +ᵥ ·) (((0,1) : Cell) +ᵥ ·) μ

omit [MeasurableConstVAdd Cell Ω] in
/-- Bounded finite-dimensionality a.e. and linear isomorphisms over the two
a.e. shifts suffice. In particular the input need not have constant rank. -/
theorem BorelField.exists_dim [IsProbabilityMeasure μ] (V : BorelField Ω I) (erg : ErgodicLaw μ) (b : ℕ)
    (bound : ∀ᵐ z ∂μ, FiniteDimensional ℝ (V.space z) ∧ finrank ℝ (V.space z) ≤ b)
    (cov : ∀ g : Cell, ∀ᵐ z ∂μ, Nonempty (V.space z ≃ₗ[ℝ] V.space (g +ᵥ z))) :
    ∃ r ≤ b, ∀ᵐ z ∂μ, HasDim (V.space z) r := by
  classical
  let S r := {z | HasDim (V.space z) r}
  have inv r (g : Cell) : (g +ᵥ ·) ⁻¹' S r =ᵐ[μ] S r := by
    filter_upwards [cov g] with z ⟨e⟩
    apply propext; change HasDim _ _ ↔ HasDim _ _
    constructor
    · rintro ⟨_,h⟩; exact ⟨Module.Finite.equiv e.symm,e.finrank_eq.trans h⟩
    · rintro ⟨_,h⟩; exact ⟨Module.Finite.equiv e,e.finrank_eq.symm.trans h⟩
  by_contra hn
  have no (r) : ∀ᵐ z ∂μ, r ≤ b → z ∉ S r := by
    by_cases hr : r ≤ b
    · rcases erg.trivial _ (V.stratum r) (inv r _) (inv r _) with h | h
      · exact (show ∀ᵐ z ∂μ, z ∉ S r from by simpa only [ae_iff,not_not,Set.ofPred_mem_eq,S] using h).mono fun _ hz _ => hz
      · exact False.elim (hn ⟨r,hr,mem_ae_iff.mpr h⟩)
    · exact .of_forall fun _ h => (hr h).elim
  obtain ⟨z,⟨hfd,hb⟩,hz⟩ := (bound.and (ae_all_iff.mpr no)).exists
  exact hz _ hb ⟨hfd,rfl⟩

/-- Make an a.e. hypothesis pointwise on an invariant Borel conull set. The
hypothesis itself need not have been presented as a Borel predicate. -/
theorem exists_invariant_good (erg : ErgodicLaw μ) {p : Ω → Prop} (hp : ∀ᵐ z ∂μ, p z) :
    ∃ s : Set Ω, MeasurableSet s ∧ (∀ᵐ z ∂μ, z ∈ s) ∧ (∀ g : Cell, ∀ z, g +ᵥ z ∈ s ↔ z ∈ s) ∧ ∀ z ∈ s, p z := by
  let _ := (pairInvariant_iff_z2 μ).mp erg.toPairInvariant
  obtain ⟨N,hN,mN,nN⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let s := {z : Ω | ∀ g : Cell, g +ᵥ z ∉ N}
  have hN' : ∀ᵐ z ∂μ, z ∉ N := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using nN
  refine ⟨s, (Measurable.forall fun g => (mN.mem.comp (measurable_const_vadd g)).not).setOf,
    ae_all_iff.mpr (fun g => (measurePreserving_vadd g μ).quasiMeasurePreserving.tendsto_ae hN'), ?_, ?_⟩
  · intro g z; constructor
    · intro h a; simpa only [← add_vadd,sub_add_cancel] using h (a-g)
    · intro h a; simpa only [← add_vadd] using h (a+g)
  · intro z hz; by_contra h; exact (hz 0) (by simpa only [zero_vadd] using hN h)

end
end E101.Bundle
