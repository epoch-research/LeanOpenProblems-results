import Submission.HN.HN8.Sections

/-! Window form of the two-label bound. No periodicity is required of the input
forbidden-color lists, since we only periodize their *second* angular argument. -/
namespace HN8
open Set Filter MeasureTheory MeasureTheory.Measure Real
open scoped ENNReal Topology
noncomputable section
abbrev turn : Set ℝ := Ioc (-π) π
abbrev win : Measure ℝ := volume.restrict turn

/-- An almost everywhere incidence statement on one angular turn can use all
real lifts of its second argument, while keeping the first argument in the turn. -/
theorem unwrap_second {G : ℝ → ℂ → Prop}
    (hG : ∀ᵐ p ∂win.prod win, G p.1 (phase p.2)) :
    ∀ᵐ p : ℝ × ℝ, p.1 ∈ turn → G p.1 (phase p.2) := by
  have hb : ∀ᵐ p : ℝ × ℝ, p ∈ turn ×ˢ turn → G p.1 (phase p.2) := by
    rw [win, prod_restrict] at hG
    exact (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mp hG
  have hN (n : ℤ) : ∀ᵐ p : ℝ × ℝ, p.1 ∈ turn → p.2 - n • (2*π) ∈ turn →
      G p.1 (phase (p.2 - n • (2*π))) := by
    have H := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (measurePreserving_sub_right (volume : Measure ℝ) (n • (2*π)))
    exact (H.quasiMeasurePreserving.tendsto_ae.eventually hb).mono fun p hp h₁ h₂ ↦ hp ⟨h₁,h₂⟩
  have hper : Function.Periodic phase (2*π) := fun a ↦ by simp [phase,Circle.exp_add,Circle.exp_two_pi]
  filter_upwards [ae_all_iff.mpr hN] with p hp h₁
  let n := toIocDiv Real.two_pi_pos (-π) p.2
  have h₂ : p.2-n • (2*π) ∈ turn := by
    simpa only [show -(π:ℝ)+2*π=π by ring] using sub_toIocDiv_zsmul_mem_Ioc Real.two_pi_pos (-π) p.2
  simpa only [hper.sub_zsmul_eq n] using hp n h₁ h₂

/-- Concrete cap on a finite list field in the root-circle angular convention. -/
theorem window_rim_card_le_two (x : ℂ) (C : ℂ → Fin 5)
    (hC : ∀ z z', ‖z-z'‖ = 1 → C z ≠ C z') (L : ℝ → Finset (Fin 5))
    (hL : AEMeasurable L win)
    (he : ∀ᵐ p ∂win.prod win, C (x + phase p.1 + phase p.2) ∉ L p.1) :
    ∀ᵐ θ ∂win, (L θ).card ≤ 2 := by
  classical
  have H := unwrap_second (G := fun a v ↦ C (x + phase a + v) ∉ L a) he
  have haux (T : Finset (Fin 5)) (hT : 3 ≤ T.card) : ∀ᵐ θ ∂win, L θ ≠ T := by
    let M := (L ⁻¹' {T}) ∩ turn
    have hM : NullMeasurableSet M volume := (nullMeasurableSet_restrict measurableSet_Ioc.nullMeasurableSet).mp
      (hL.nullMeasurable (measurableSet_singleton T))
    have hn : volume M = 0 := null_fixed_forbidden_palette unit_section_property x C hC T hT hM
      (ne_top_of_le_ne_top (show volume turn ≠ ⊤ by simp [turn,Real.volume_Ioc])
        (measure_mono inter_subset_right)) (H.mono fun p hp hv ↦ by
        have hl : L p.1 = T := hv.1
        simpa only [angleSum,← add_assoc,hl] using hp hv.2)
    apply ae_iff.mpr
    simpa only [M,preimage,mem_singleton_iff,not_not,win,restrict_apply' measurableSet_Ioc] using hn
  have hev : ∀ T : Finset (Fin 5), ∀ᵐ θ ∂win, 3 ≤ T.card → L θ ≠ T := fun T ↦ by
    by_cases hT : 3 ≤ T.card
    · exact (haux T hT).mono fun _ hu _ ↦ hu
    · exact .of_forall fun _ h' ↦ False.elim (hT h')
  filter_upwards [ae_all_iff.mpr hev] with θ ht
  by_contra! hh
  exact ht (L θ) hh rfl
end
end HN8
