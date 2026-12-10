import Submission.E101.Topology.RadialRecurrence
import Submission.E101.Stationary.ErgComponentFactor
import Mathlib.Dynamics.Ergodic.Extreme

/-! # The fixed polynomial parameter over an ergodic microscopic base

This is a deterministic-coefficient statement. It does **not** assert
independence for a general base-dependent linear cocycle. After two
deterministic unipotent transports are fixed on the fiber marginal, the
joining is a product: restrict to a mark event and apply joint ergodicity
to the Radon–Nikodym derivative of the projected submeasure.
-/
namespace E101.Radial
open Stationary MeasureTheory Measure Set Filter Function
noncomputable section
variable {X K V : Type*} [MeasurableSpace X] [MeasurableSpace K]

private theorem fixed_joining {t y : X → X} (ρ : Measure (X × K)) [IsProbabilityMeasure ρ]
    (erg : PairErgodic t y ρ.fst) (h : PairInvariant (Prod.map t id) (Prod.map y id) ρ) :
    ρ = ρ.fst.prod ρ.snd := by
  apply Measure.ext_prod; intro s u hs hu
  let ν := (ρ.restrict (Prod.snd ⁻¹' u)).fst
  have inv : PairInvariant t y ν := by
    have h' : PairInvariant (Prod.map t id) (Prod.map y id) (ρ.restrict (Prod.snd ⁻¹' u)) :=
      ⟨h.time.restrict_preimage (measurable_snd hu), h.space.restrict_preimage (measurable_snd hu)⟩
    exact h'.map_of_ae measurable_fst erg.time.measurable erg.space.measurable .rfl .rfl
  have hac : ν ≪ ρ.fst := absolutelyContinuous_of_le (Measure.fst_mono restrict_le_self)
  obtain ⟨c, hc⟩ := erg.ae_eq_const (measurable_rnDeriv ν ρ.fst) (inv.time.rnDeriv_comp_aeEq erg.time)
    (inv.space.rnDeriv_comp_aeEq erg.space)
  have he : ν = c • ρ.fst := by
    ext S hS
    calc ν S = ∫⁻ z in S, ν.rnDeriv ρ.fst z ∂ρ.fst := (setLIntegral_rnDeriv hac _).symm
      _ = ∫⁻ _ in S, c ∂ρ.fst := lintegral_congr_ae (hc.filter_mono (ae_mono restrict_le_self))
      _ = _ := by simp
  have mass : c = ρ.snd u := by
    calc c = ν univ := by rw [he]; simp
      _ = ρ.snd u := by dsimp only [ν]; rw [Measure.fst_univ, Measure.restrict_apply_univ, Measure.snd_apply hu]
  calc ρ (s ×ˢ u) = ν s := by dsimp only [ν]; rw [Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs)]; rfl
    _ = _ := by rw [he, Measure.smul_apply, Measure.prod_prod, mass, smul_eq_mul, mul_comm]

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- For deterministic unipotent shifts over a **jointly** ergodic base,
independence follows, not merely constancy of the first marginal. -/
theorem unipotent_joining {t y : X → X} (A B : V ≃ₗ[ℝ] V)
    (hA : IsNilpotent (delta A)) (hB : IsNilpotent (delta B))
    (ρ : Measure (X × Fiber V)) [IsProbabilityMeasure ρ] (erg : PairErgodic t y ρ.fst)
    (h : PairInvariant (Prod.map t (transport A)) (Prod.map y (transport B)) ρ) :
    ρ = ρ.fst.prod ρ.snd ∧ ∀ᵐ x ∂ρ.snd, A x.val = x.val ∧ B x.val = x.val := by
  have hm : PairInvariant (transport A) (transport B) ρ.snd := h.map_of_ae measurable_snd
    (transport A).continuous.measurable (transport B).continuous.measurable .rfl .rfl
  have fa := ae_fixed A hA ρ.snd hm.time.map_eq
  have fb := ae_fixed B hB ρ.snd hm.space.map_eq
  refine ⟨fixed_joining ρ erg ⟨?_, ?_⟩, fa.and fb⟩
  all_goals
    have proj : MeasurePreserving Prod.snd ρ ρ.snd := ⟨measurable_snd, rfl⟩
  · refine ⟨erg.time.measurable.prodMap measurable_id, (Measure.map_congr ?_).trans h.time.map_eq⟩
    filter_upwards [proj.quasiMeasurePreserving.ae fa] with z hz
    exact Prod.ext rfl (Subtype.ext (by simp [denom, height, hz]))
  · refine ⟨erg.space.measurable.prodMap measurable_id, (Measure.map_congr ?_).trans h.space.map_eq⟩
    filter_upwards [proj.quasiMeasurePreserving.ae fb] with z hz
    exact Prod.ext rfl (Subtype.ext (by simp [denom, height, hz]))

end
end E101.Radial
