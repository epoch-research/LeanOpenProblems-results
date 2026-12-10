import Submission.E101.Process.EncodeBoundary
import Submission.E101.Stationary.StableAverage

/-!
# Uniformly rerooted keep bits

The shift reads `g + p` in the old lab. A finite choice need not itself be
stationary: `windowLaw` translates the base and the *same* choice together,
with one summand per origin (not per distinct marked sample).
-/

namespace E101.Stationary.Keep

open E101.Process MeasureTheory Finset Filter Function
open scoped Topology

abbrev Bits := Cell → Bool

def shift (g : Cell) (b : Bits) : Bits := fun p => b (g + p)

@[simp] theorem shift_apply (g : Cell) (b : Bits) (p : Cell) : shift g b p = b (g + p) := rfl

@[fun_prop] theorem continuous_shift (g : Cell) : Continuous (shift g) :=
  continuous_pi fun p => continuous_apply (g + p)

instance : AddAction Cell Bits where
  vadd := shift
  zero_vadd b := by funext p; change b (0 + p) = b p; rw [zero_add]
  add_vadd g h b := by funext p; change b (g + h + p) = b (h + (g + p)); rw [add_assoc, add_left_comm]

@[simp] theorem vadd_bits_apply (g : Cell) (b : Bits) (p : Cell) : (g +ᵥ b) p = b (g + p) := rfl

instance : MeasurableConstVAdd Cell Bits := ⟨fun g => (continuous_shift g).measurable⟩

variable {Ω : Type*}

/-- The clopen event that every entry of a specified finite list is kept. -/
def cylinder (P : List Cell) : Set Bits := {b | ∀ p ∈ P, b p = true}

@[simp] theorem mem_cylinder {P : List Cell} {b : Bits} : b ∈ cylinder P ↔ ∀ p ∈ P, b p = true := Iff.rfl

theorem isClopen_cylinder (P : List Cell) : IsClopen (cylinder P) := by
  induction P with
  | nil => simpa [cylinder] using (isClopen_univ : IsClopen (Set.univ : Set Bits))
  | cons p P ih =>
    have h : cylinder (p :: P) = (fun b : Bits => b p) ⁻¹' {true} ∩ cylinder P := by
      ext b; simp
    rw [h]; exact ((isClopen_discrete _).preimage (continuous_apply p)).inter ih

/-- Real local score at the root. -/
def score (b : Bits) : ℝ := if b 0 = true then 1 else 0

@[fun_prop] theorem continuous_score : Continuous score :=
  (continuous_of_discreteTopology (f := fun t : Bool => if t = true then (1 : ℝ) else 0)).comp
    (continuous_apply (0 : Cell))

/-- Number of kept cells in the *actual* rooting window. No support condition outside `W`. -/
def count (W : Finset Cell) (b : Bits) : ℕ := (W.filter fun p => b p = true).card

/-- Samplewise double-count: each kept cell gives exactly one origin scoring one. -/
theorem sum_score_shift (W : Finset Cell) (b : Bits) :
    (∑ g ∈ W, score (shift g b)) = (count W b : ℝ) := by simp [score, count]

/-- Fraction retained in `W` (zero by convention for the empty window). -/
noncomputable def density (W : Finset Cell) (b : Bits) : ℝ := (count W b : ℝ) / W.card

/-- The normalized samplewise identity in the standard rooting-window notation. -/
theorem rootMean_score (r : ℕ) (b : Bits) :
    rootMean r (fun g => score (shift g b)) = density (rootWindow r) b := by
  rw [rootMean, sum_score_shift, density]

theorem continuous_density (W : Finset Cell) : Continuous (density W) := by
  change Continuous (fun b : Bits => (count W b : ℝ) / W.card)
  simp_rw [← sum_score_shift]
  exact (continuous_finsetSum _ fun g _ => continuous_score.comp (continuous_shift g)).div_const _

theorem density_nonneg (W : Finset Cell) (b : Bits) : 0 ≤ density W b := by
  unfold density; positivity

theorem density_le_one (W : Finset Cell) (b : Bits) : density W b ≤ 1 := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [density]
  · rw [density, div_le_one (by exact_mod_cast hW.card_pos)]
    exact_mod_cast card_le_card (filter_subset _ _)

variable [MeasurableSpace Ω] {μ : Measure Ω} {k : Ω → Bits}

theorem integrable_score [IsFiniteMeasure μ] (hk : Measurable k) : Integrable (fun ω => score (k ω)) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_score.measurable.comp hk).aestronglyMeasurable
    (.of_forall fun ω => by by_cases h : k ω 0 = true <;> simp [score, h])

theorem integrable_density [IsFiniteMeasure μ] (hk : Measurable k) (W : Finset Cell) :
    Integrable (fun ω => density W (k ω)) μ :=
  (integrable_const (1 : ℝ)).mono' ((continuous_density W).measurable.comp hk).aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (density_nonneg _ _)]; exact density_le_one _ _)

/-- The score is literally the probability that the bit at zero is true. -/
theorem integral_score_eq_real (hk : Measurable k) :
    (∫ ω, score (k ω) ∂μ) = μ.real {ω | k ω 0 = true} := by
  have hm : MeasurableSet {ω | k ω 0 = true} :=
    measurableSet_eq_fun ((measurable_pi_apply (0 : Cell)).comp hk) measurable_const
  rw [← integral_indicator_one hm]; apply integral_congr_ae
  exact .of_forall fun ω => by by_cases h : k ω 0 = true <;> simp [score, Set.indicator, h]

variable [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]

instance : MeasurableConstVAdd Cell (Ω × Bits) where
  measurable_const_vadd g := ((measurable_const_vadd g).comp measurable_fst).prodMk
    ((continuous_shift g).measurable.comp measurable_snd)

/-- The translated source at one origin; neither the law nor the choice is conditioned on passing. -/
def sample (k : Ω → Bits) (g : Cell) (ω : Ω) : Ω × Bits := (g +ᵥ ω, shift g (k ω))

@[fun_prop] theorem measurable_sample (hk : Measurable k) (g : Cell) : Measurable (sample k g) :=
  (measurable_const_vadd g).prodMk ((continuous_shift g).measurable.comp hk)

noncomputable def windowLaw (μ : Measure Ω) (W : Finset Cell) (k : Ω → Bits) : Measure (Ω × Bits) :=
  finsetLawAverage W fun g => μ.map (sample k g)

/-- Even *before* taking a limit, the uniform experiment has exactly the prescribed base law. -/
theorem projection_windowLaw [VAddInvariantMeasure Cell Ω μ] {W : Finset Cell} (hW : W.Nonempty)
    (hk : Measurable k) : MeasurePreserving Prod.fst (windowLaw μ W k) μ := by
  refine ⟨measurable_fst, ?_⟩
  have he (g : Cell) : (μ.map (sample k g)).map Prod.fst = μ :=
    (Measure.fst_map_prodMk (X := (g +ᵥ ·)) ((continuous_shift g).measurable.comp hk)).trans
      (measurePreserving_vadd g μ).map_eq
  rw [windowLaw, map_finsetLawAverage _ _ measurable_fst]
  simp only [he, finsetLawAverage_const _ hW]

/-- Integrate an observation by first translating the source sample and then averaging over origins. -/
theorem integral_windowLaw (W : Finset Cell) (hk : Measurable k) {f : Ω × Bits → ℝ} (hf : Measurable f)
    (hi : ∀ g ∈ W, Integrable (f ∘ sample k g) μ) :
    (∫ z, f z ∂windowLaw μ W k) = (∑ g ∈ W, ∫ ω, f (sample k g ω) ∂μ) / W.card := by
  rw [windowLaw, integral_finsetLawAverage _ _ (fun g hg =>
    (integrable_map_measure hf.aestronglyMeasurable (measurable_sample hk g).aemeasurable).2 (hi g hg)),
    div_eq_inv_mul]
  simp only [integral_map (measurable_sample hk _).aemeasurable hf.aestronglyMeasurable]

/-- The expected root score is the expected number kept divided by window area. -/
theorem integral_score_windowLaw [IsFiniteMeasure μ] (W : Finset Cell) (hk : Measurable k) :
    (∫ z, score z.2 ∂windowLaw μ W k) = ∫ ω, density W (k ω) ∂μ := by
  have hi (g : Cell) : Integrable (fun ω => score (shift g (k ω))) μ :=
    integrable_score ((continuous_shift g).measurable.comp hk)
  rw [integral_windowLaw W hk (f := fun z => score z.2) (continuous_score.measurable.comp measurable_snd) (fun g _ => hi g)]
  simp_rw [density, ← sum_score_shift]
  rw [integral_div, integral_finsetSum W (fun g _ => hi g)]; rfl

/-- Actual average failure probability for the list implication. The predicate `A` is read
on the **translated base**, and the list is read on the translated bits. -/
noncomputable def defect (μ : Measure Ω) (W : Finset Cell) (k : Ω → Bits) (P : List Cell) (A : Set Ω) : ℝ :=
  (∑ g ∈ W, μ.real {ω | g +ᵥ ω ∉ A ∧ ∀ p ∈ P, k ω (g + p) = true}) / W.card

theorem real_windowLaw_violation [IsFiniteMeasure μ] (W : Finset Cell) (hk : Measurable k)
    (P : List Cell) {A : Set Ω} (hA : MeasurableSet A) :
    (windowLaw μ W k).real (Aᶜ ×ˢ cylinder P) = defect μ W k P A := by
  let D := Aᶜ ×ˢ cylinder P
  have hD : MeasurableSet D := hA.compl.prod (isClopen_cylinder P).isOpen.measurableSet
  have he (g : Cell) : (D.indicator (1 : Ω × Bits → ℝ)) ∘ sample k g =
      ((sample k g) ⁻¹' D).indicator 1 := by
    funext ω; by_cases h : sample k g ω ∈ D <;> simp [comp_apply, Set.indicator, h]
  rw [← integral_indicator_one hD, integral_windowLaw W hk (f := D.indicator 1) (measurable_const.indicator hD)]
  · unfold defect; congr 1; apply sum_congr rfl; intro g _
    change (∫ ω, (D.indicator 1 ∘ sample k g) ω ∂μ) = _
    rw [he, integral_indicator_one (hD.preimage (measurable_sample hk g))]; rfl
  · intro g _; rw [he]; exact (integrable_const _).indicator (hD.preimage (measurable_sample hk g))

omit [MeasurableConstVAdd Cell Ω] in
theorem defect_eq_zero (W : Finset Cell) (P : List Cell) {A : Set Ω}
    (h : ∀ g ∈ W, ∀ᵐ ω ∂μ, (∀ p ∈ P, k ω (g + p) = true) → g +ᵥ ω ∈ A) :
    defect μ W k P A = 0 := by
  have hz (g : Cell) (hg : g ∈ W) : μ {ω | g +ᵥ ω ∉ A ∧ ∀ p ∈ P, k ω (g + p) = true} = 0 := by
    apply measure_mono_null _ (ae_iff.1 (h g hg))
    rintro ω ⟨ha, hb⟩ hi; exact ha (hi hb)
  unfold defect
  rw [sum_eq_zero (fun g hg => by rw [measureReal_def, hz g hg, ENNReal.toReal_zero]), zero_div]

end E101.Stationary.Keep
