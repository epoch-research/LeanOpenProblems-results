import Submission.E101.Stationary.SceneryGrid

/-! # A deterministic good scale subsequence for the microscopic base -/
namespace E101.Stationary.Scenery
open MeasureTheory Filter Topology Function Finset
open scoped ENNReal
noncomputable section

/-- Total corner mass tends to the actual Lebesgue area, not to one. -/
theorem tendsto_mass_card (W : Window) :
    Tendsto (fun R => (mass R : ℝ) * ((W.width R : ℝ) * W.height R)) atTop (𝓝 (volume.real W.region)) := by
  refine (tendsto_real_rounded W 0).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  let z (_ : Site) := ()
  have he := map_cell_rounded W 0 R hR z
  have hi := congrArg (fun m : Measure Unit => ∫ _, (1:ℝ) ∂m) he
  change (∫ _, (1:ℝ) ∂(volume.restrict (W.rounded 0 R)).map (z ∘ cell R)) = _ at hi
  rw [integral_areaLaw, integral_map (show Measurable (z ∘ cell R) from measurable_const).aemeasurable
    (aestronglyMeasurable_const (b := (1:ℝ)))] at hi
  simpa only [setIntegral_const, smul_eq_mul, mul_one, sum_const, nsmul_eq_mul, card_range] using hi

variable {X I : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [AddAction Site X] [MeasurableConstVAdd Site X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Only countably many *specified* scalar base observations, in all rational
rectangles, on a single conull set. Any input sequence of diverging real
scales may be thinned. -/
theorem exists_good_base [Countable I] (h : PairErgodic (((1,0):Site) +ᵥ ·) (((0,1):Site) +ᵥ ·) μ)
    (D : I → X → ℝ) (hD : ∀ i, Integrable (D i) μ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ (W : Window) i,
      Tendsto (fun n => ∫ y, D i y ∂areaLaw W (R (k n)) (· +ᵥ x)) atTop
        (𝓝 (volume.real W.region * ∫ y, D i y ∂μ)) := by
  let A (i : Window × I) n := latticeBoxMean (D i.2) (i.1.start (R n)) (i.1.width (R n)) (i.1.height (R n))
  have hi (i : Window × I) n := h.toPairInvariant.integrable_latticeBoxMean (hD i.2) (i.1.start (R n)) (i.1.width (R n)) (i.1.height (R n))
  have ht (i : Window × I) := h.tendsto_latticeBoxMean (hD i.2) (fun n => i.1.start (R n))
    ((tendsto_sideAt i.1.1).comp hR) ((tendsto_sideAt i.1.2).comp hR)
  obtain ⟨k,hk,he⟩ := exists_subseq_ae_countable_of_integral_abs (F := A) (g := fun i _ => ∫ y, D i.2 y ∂μ) hi (fun _ => integrable_const _) ht
  refine ⟨k,hk,he.mono fun x hx W i => ?_⟩
  have hn := hR.comp hk.tendsto_atTop
  have hw := (tendsto_sideAt W.1).comp hn
  have hd := (tendsto_sideAt W.2).comp hn
  apply (((tendsto_mass_card W).comp hn).mul (hx (W,i))).congr'
  filter_upwards [hw.eventually_gt_atTop 0, hd.eventually_gt_atTop 0] with n hw' hd'
  let r := R (k n)
  have ew : (W.width r : ℝ) ≠ 0 := by exact_mod_cast (show 0 < W.width r from hw').ne'
  have ed : (W.height r : ℝ) ≠ 0 := by exact_mod_cast (show 0 < W.height r from hd').ne'
  simp only [comp_apply, A, latticeBoxMean_eq_sum, integral_areaLaw, Window.site]
  change (mass r : ℝ) * (_ * _) * (((W.width r : ℝ) * W.height r)⁻¹ * _) = _
  field_simp; dsimp only [r]; ring

end
end E101.Stationary.Scenery
