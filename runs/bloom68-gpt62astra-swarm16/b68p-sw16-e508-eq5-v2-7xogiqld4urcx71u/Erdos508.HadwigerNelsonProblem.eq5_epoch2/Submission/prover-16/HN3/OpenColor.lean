import Submission.R16ExactMask
import Submission.P2Analytic.Repair
import Submission.P2Analytic.Transfer

/-!
# Three colors on an open set of mixed rim sums

`E` is in displacement coordinates about the rim center `x`: the five-coloring sampled
at `z` is `c (x + z)`. Angular exceptional sets can spoil particular decompositions, but
for area-a.e. sum *all* decompositions avoid those exceptions. This gives the three-hue
palette a.e. on `E`; open-set repair makes the unit-edge conclusion pointwise on `E`.
-/

namespace HN3
open Set MeasureTheory Measure

variable [MeasurableSpace Circle] [BorelSpace Circle]
variable {μ : Measure Circle} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
variable {b : Circle → Bool} {U V : Set Circle} {E : Set ℂ}

/-- Ordered `U,V` decompositions land in the actual opposite-sign sum set for area-a.e.
`z` in `E`, even when the angular sets agree with the sign classes only modulo null sets. -/
theorem ae_mem_oppositeSums_of_decompositions
    (hU : {u | b u = false} =ᵐ[μ] U) (hV : {u | b u = true} =ᵐ[μ] V)
    (hdec : ∀ z ∈ E, ∃ u ∈ U, ∃ v ∈ V, z = (u : ℂ) + (v : ℂ)) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ E → z ∈ R16Mask.oppositeSums b := by
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ U → p.2 ∈ V → b p.1 ≠ b p.2 := by
    filter_upwards [quasiMeasurePreserving_fst.tendsto_ae hU.mem_iff,
      quasiMeasurePreserving_snd.tendsto_ae hV.mem_iff] with p h₁ h₂ hu hv
    have hu' : b p.1 = false := h₁.mpr hu
    have hv' : b p.2 = true := h₂.mpr hv
    simp [hu', hv']
  filter_upwards [R16Mask.ae_all_sum_decompositions μ hpair] with z hz hE
  obtain ⟨u, hu, v, hv, hsum⟩ := hdec z hE
  exact ⟨u, v, hsum.symm, hz u v hsum.symm hu hv⟩

/-- An open set of ordered mixed sums admits an a.e.-measurable coloring proper on
**every** internal unit edge. The angular sets `U,V` may be open, but only `E` needs to be
open here. Measurability of the selector `b` is already a field of `H`. -/
theorem exists_proper3_on_open {g : Bool → Circle → ℝ} {c : ℂ → Fin 5}
    {hue : Bool → Fin 5} {x : ℂ} (H : R16Mask.BinaryRim μ g c hue x b)
    (hinj : Function.Injective hue) (hc : AEMeasurable c volume)
    (hp : ∀ z w : ℂ, dist z w = 1 → c z ≠ c w)
    (hU : {u | b u = false} =ᵐ[μ] U) (hV : {u | b u = true} =ᵐ[μ] V)
    (hE : IsOpen E) (hdec : ∀ z ∈ E, ∃ u ∈ U, ∃ v ∈ V, z = (u : ℂ) + (v : ℂ)) :
    ∃ d : ℂ → Fin 3, AEMeasurable d volume ∧
      ∀ z ∈ E, ∀ w ∈ E, dist z w = 1 → d z ≠ d w := by
  obtain ⟨N, e, d₀, _, hN, _, _, hread, _⟩ := H.conull_threeColor hinj hc hp
  have hpalette : ∀ᵐ z ∂volume.restrict E, c (x + z) ∈ range e := by
    apply (ae_restrict_iff' hE.measurableSet).2
    filter_upwards [ae_mem_oppositeSums_of_decompositions hU hV hdec,
      measure_eq_zero_iff_ae_notMem.mp hN] with z hz hzN hzE
    exact ⟨d₀ z, hread z ⟨hz hzE, hzN⟩⟩
  have hc' : AEMeasurable (fun z ↦ c (x + z)) volume :=
    hc.comp_quasiMeasurePreserving (measurePreserving_add_left volume x).quasiMeasurePreserving
  have hp' : ∀ z ∈ E, ∀ w ∈ E, ‖z - w‖ = 1 → c (x + z) ≠ c (x + w) := by
    intro z _ w _ hzw
    exact hp _ _ (by simpa only [dist_eq_norm, add_sub_add_left_eq_sub] using hzw)
  obtain ⟨d, hd, hproper, _⟩ :=
    P2Analytic.exists_relabel_proper_on_open _ hc' hE hp' e hpalette
  exact ⟨d, hd, fun z hz w hw hzw ↦ hproper z hz w hw (by simpa only [dist_eq_norm] using hzw)⟩

end HN3
