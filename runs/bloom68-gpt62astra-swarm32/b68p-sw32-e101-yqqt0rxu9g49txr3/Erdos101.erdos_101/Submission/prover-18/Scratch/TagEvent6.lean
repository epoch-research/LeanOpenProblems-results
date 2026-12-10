import Submission.OrdinaryRosterAPI29

/-!
# The tag law of the actual four-events

One unit of mass is counted for each event name in the ordinary model's half-open
unit cell, even when several events have the same tag tuple. The result is a finite
positive intensity measure, not a probability measure and not a law of all pair
crossings. Only the null-set characterization on the *whole* plane uses transport.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Erdos101.Ordinary29.OrdinaryModel

variable {Ω Γ A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω] {v : Γ →+ Plane}
  {P : Measure Ω} [IsProbabilityMeasure P] (D : OrdinaryModel v P)

/-- The four reads in the layout's own slot order. Only actual event names will be counted. -/
def eventTuple (g : Ω → ℕ → A) (x : Ω) (e : ℕ) : Fin 4 → A :=
  fun k ↦ g x (D.layout.edge x e k)

variable [MeasurableSpace A] {g : Ω → ℕ → A}

/-- Read a coordinate selected by a measurable countable index (also used for `Finset ℕ`). -/
private theorem measurable_read {X I B : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [MeasurableSpace B] [Countable I] [MeasurableSingletonClass I] {f : X → I → B}
    (hf : ∀ i, Measurable (f · i)) {j : X → I} (hj : Measurable j) :
    Measurable fun x ↦ f x (j x) :=
  (measurable_from_prod_countable_left (f := fun z : X × I ↦ f z.1 z.2) hf).comp
    (measurable_id.prodMk hj)

theorem measurable_eventTuple (hg : ∀ i, Measurable (g · i)) (e : ℕ) :
    Measurable (fun x ↦ D.eventTuple g x e) :=
  measurable_pi_lambda _ fun k ↦ measurable_read hg (D.layout.hedge e k)

/-- Both the event name and its incident line names may vary with the sample. -/
theorem measurable_eventTuple_at (hg : ∀ i, Measurable (g · i)) {e : Ω → ℕ} (he : Measurable e) :
    Measurable (fun x ↦ D.eventTuple g x (e x)) :=
  measurable_read (D.measurable_eventTuple hg) he

/-- Testing a measurable predicate at *all* true event names is a measurable sample property. -/
theorem measurableSet_all_eventTuple (hg : ∀ i, Measurable (g · i)) {q : (Fin 4 → A) → Prop}
    (hq : MeasurableSet {w | q w}) : MeasurableSet {x | ∀ e ∈ D.layout.event x, q (D.eventTuple g x e)} :=
  measurableSet_setOfPred.2 <| Measurable.forall fun e ↦
    (measurableSet_setOfPred.1 (D.layout.hevent e)).imp
      (measurableSet_setOfPred.1 (D.measurable_eventTuple hg e hq))

/-- The set of samples displaying a tuple in `E` somewhere in the actual layout is measurable. -/
theorem measurableSet_exists_eventTuple_mem (hg : ∀ i, Measurable (g · i)) {E : Set (Fin 4 → A)}
    (hE : MeasurableSet E) : MeasurableSet {x | ∃ e ∈ D.layout.event x, D.eventTuple g x e ∈ E} :=
  measurableSet_setOfPred.2 <| Measurable.exists fun e ↦
    (measurableSet_setOfPred.1 (D.layout.hevent e)).and (hE.mem.comp (D.measurable_eventTuple hg e))

/-- Sample measure: a sum over the literal finite cell, not over the range of the tuple map. -/
def cellEventMeasure (g : Ω → ℕ → A) (x : Ω) : Measure (Fin 4 → A) :=
  ∑ e ∈ D.layout.cell x, Measure.dirac (D.eventTuple g x e)

theorem measurable_cellEventMeasure (hg : ∀ i, Measurable (g · i)) :
    Measurable (D.cellEventMeasure g) :=
  measurable_read (f := fun x (s : Finset ℕ) ↦ ∑ e ∈ s, Measure.dirac (D.eventTuple g x e))
    (fun s ↦ Finset.measurable_sum s fun e _ ↦ Measure.measurable_dirac.comp (D.measurable_eventTuple hg e))
    D.layout.measurable_cell

theorem measurable_cellEventMeasure_apply (hg : ∀ i, Measurable (g · i)) {E : Set (Fin 4 → A)}
    (hE : MeasurableSet E) : Measurable (fun x ↦ D.cellEventMeasure g x E) :=
  (Measure.measurable_coe hE).comp (D.measurable_cellEventMeasure hg)

open Classical in
theorem cellEventMeasure_apply (g : Ω → ℕ → A) (x : Ω) {E : Set (Fin 4 → A)} (hE : MeasurableSet E) :
    D.cellEventMeasure g x E = ((D.layout.cell x).filter fun e ↦ D.eventTuple g x e ∈ E).card := by
  classical
  simp [cellEventMeasure, Measure.finsetSum_apply, Measure.dirac_apply' _ hE, Set.indicator]

/-- The unnormalized intensity measure of the four-tag tuple. No proof arguments enter the law. -/
def eventLaw (g : Ω → ℕ → A) : Measure (Fin 4 → A) := P.bind (D.cellEventMeasure g)

open Classical in
/-- Evaluation on a measurable set counts cell event names with multiplicity. -/
theorem eventLaw_apply (hg : ∀ i, Measurable (g · i)) {E : Set (Fin 4 → A)} (hE : MeasurableSet E) :
    D.eventLaw g E = ∫⁻ x, (((D.layout.cell x).filter fun e ↦ D.eventTuple g x e ∈ E).card : ℝ≥0∞) ∂P := by
  rw [eventLaw, Measure.bind_apply hE (D.measurable_cellEventMeasure hg).aemeasurable]
  exact lintegral_congr fun x ↦ D.cellEventMeasure_apply g x hE

theorem lintegral_eventLaw (hg : ∀ i, Measurable (g · i)) {f : (Fin 4 → A) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂D.eventLaw g = ∫⁻ x, ∑ e ∈ D.layout.cell x, f (D.eventTuple g x e) ∂P := by
  rw [eventLaw, Measure.lintegral_bind (D.measurable_cellEventMeasure hg).aemeasurable hf.aemeasurable]
  simp only [cellEventMeasure, lintegral_finsetSum_measure, lintegral_dirac' _ hf]

theorem eventLaw_univ (hg : ∀ i, Measurable (g · i)) :
    D.eventLaw g univ = ∫⁻ x, ((D.layout.cell x).card : ℝ≥0∞) ∂P := by
  simp [D.eventLaw_apply hg MeasurableSet.univ]

/-- In particular the total mass is the finite ordinary first moment supplied by the model. -/
theorem eventLaw_univ_eq_ofReal (hg : ∀ i, Measurable (g · i)) :
    D.eventLaw g univ = ENNReal.ofReal (∫ x, ((D.layout.cell x).card : ℝ) ∂P) := by
  rw [D.eventLaw_univ hg, ofReal_integral_eq_lintegral_ofReal D.integrable_cell
    (ae_of_all _ fun x ↦ Nat.cast_nonneg (D.layout.cell x).card)]
  simp only [ENNReal.ofReal_natCast]

theorem eventLaw_isFiniteMeasure (hg : ∀ i, Measurable (g · i)) : IsFiniteMeasure (D.eventLaw g) :=
  ⟨(D.eventLaw_univ_eq_ofReal hg).trans_lt ENNReal.ofReal_lt_top⟩

theorem eventLaw_univ_pos (hg : ∀ i, Measurable (g · i)) : 0 < D.eventLaw g univ := by
  rw [D.eventLaw_univ_eq_ofReal hg]
  exact ENNReal.ofReal_pos.mpr D.positive_cell

/-- The local null test does not use covariance, stationarity or a lattice lift. -/
theorem eventLaw_null_iff_cell (hg : ∀ i, Measurable (g · i)) {E : Set (Fin 4 → A)} (hE : MeasurableSet E) :
    D.eventLaw g E = 0 ↔ ∀ᵐ x ∂P, ∀ e ∈ D.layout.cell x, D.eventTuple g x e ∉ E := by
  rw [eventLaw, Measure.bind_apply hE (D.measurable_cellEventMeasure hg).aemeasurable,
    lintegral_eq_zero_iff (D.measurable_cellEventMeasure_apply hg hE)]
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun x ↦ by
    simp [D.cellEventMeasure_apply g x hE, Finset.filter_eq_empty_iff]

section Transport

omit [MeasurableSpace A]

/-- Old-to-new covariance of the tag at one observer change, only on actual line names. -/
def EventTagCovAt (g : Ω → ℕ → A) (t : Γ) (x : Ω) : Prop :=
  ∀ i ∈ D.layout.line x, g (t +ᵥ x) (D.lineMove.perm t x i) = g x i

theorem eventTuple_cov {t : Γ} {x : Ω} (hg : D.EventTagCovAt g t x) {e : ℕ} (he : e ∈ D.layout.event x) :
    D.eventTuple g (t +ᵥ x) (D.eventMove.perm t x e) = D.eventTuple g x e := by
  funext k
  change g _ (D.layout.edge _ _ k) = _
  rw [D.edge_cov t x e he k]
  exact hg _ (D.layout.live x e he k)

/-- Moving the observer to the coordinatewise integer floor sends this event to `[0,1)²`.
This includes lattice-boundary events and positions with negative coordinates. -/
theorem eventMove_mem_cell_of_floor {x : Ω} {e : ℕ} (he : e ∈ D.layout.event x) {t : Γ}
    (ht : v t = lattice (⌊(D.layout.pos x e).1⌋, ⌊(D.layout.pos x e).2⌋)) :
    D.eventMove.perm t x e ∈ D.layout.cell (t +ᵥ x) := by
  apply D.layout.mem_cell.mpr ⟨(D.eventMove.live t x e).2 he, ?_⟩
  rw [D.pos_cov t x e he, ht]
  exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

/-- Only countably many per-shift AE transport statements are intersected. In particular `ι`
need not be a measurable section or a homomorphism, and `Γ` need not be countable. -/
theorem ae_cell_iff_all_events (ι : Site → Γ) (hι : ∀ s, v (ι s) = lattice s)
    (hcov : ∀ s, ∀ᵐ x ∂P, D.EventTagCovAt g (ι s) x) {q : (Fin 4 → A) → Prop} :
    (∀ᵐ x ∂P, ∀ e ∈ D.layout.cell x, q (D.eventTuple g x e)) ↔
      ∀ᵐ x ∂P, ∀ e ∈ D.layout.event x, q (D.eventTuple g x e) := by
  constructor
  · intro hc
    have moved (s : Site) : ∀ᵐ x ∂P, ∀ e ∈ D.layout.cell (ι s +ᵥ x),
        q (D.eventTuple g (ι s +ᵥ x) e) := (D.preserving (ι s)).quasiMeasurePreserving.ae hc
    filter_upwards [ae_all_iff.2 moved, ae_all_iff.2 hcov] with x hcell htag
    intro e he
    let s : Site := (⌊(D.layout.pos x e).1⌋, ⌊(D.layout.pos x e).2⌋)
    rw [← D.eventTuple_cov (htag s) he]
    exact hcell s _ (D.eventMove_mem_cell_of_floor he (hι s))
  · exact fun h ↦ h.mono fun _ hx e he ↦ hx e (D.layout.mem_cell.mp he).1

end Transport

/-- Global null test with covariance required only for chosen lifts of integer shifts. -/
theorem eventLaw_ae_all_of_lifts (hg : ∀ i, Measurable (g · i)) (ι : Site → Γ)
    (hι : ∀ s, v (ι s) = lattice s) (hcov : ∀ s, ∀ᵐ x ∂P, D.EventTagCovAt g (ι s) x)
    {E : Set (Fin 4 → A)} (hE : MeasurableSet E) :
    D.eventLaw g E = 0 ↔ ∀ᵐ x ∂P, ∀ e ∈ D.layout.event x, D.eventTuple g x e ∉ E :=
  (D.eventLaw_null_iff_cell hg hE).trans (D.ae_cell_iff_all_events ι hι hcov (q := fun w ↦ w ∉ E))

/-- A measurable tag set is null exactly when almost surely *no actual event anywhere* has
such a tuple. For `v := AddMonoidHom.id Plane`, take `hlift := ⟨lattice, fun _ ↦ rfl⟩`;
for `v := lattice`, take `⟨id, fun _ ↦ rfl⟩`. Strict transport `h` gives the displayed
per-shift hypothesis by `fun t ↦ ae_of_all _ (h t)`. -/
theorem eventLaw_ae_all (hg : ∀ i, Measurable (g · i)) (hlift : ∃ ι : Site → Γ, ∀ s, v (ι s) = lattice s)
    (hcov : ∀ t, ∀ᵐ x ∂P, D.EventTagCovAt g t x) {E : Set (Fin 4 → A)} (hE : MeasurableSet E) :
    D.eventLaw g E = 0 ↔ ∀ᵐ x ∂P, ∀ e ∈ D.layout.event x, D.eventTuple g x e ∉ E := by
  obtain ⟨ι, hι⟩ := hlift
  exact D.eventLaw_ae_all_of_lifts hg ι hι (fun s ↦ hcov (ι s)) hE

/-- AE under the type law means the measurable property holds at all true events in an
ordinary sample, almost surely (one conull set for all its events). -/
theorem ae_eventLaw_iff_all (hg : ∀ i, Measurable (g · i)) (hlift : ∃ ι : Site → Γ, ∀ s, v (ι s) = lattice s)
    (hcov : ∀ t, ∀ᵐ x ∂P, D.EventTagCovAt g t x) {q : (Fin 4 → A) → Prop} (hq : MeasurableSet {w | q w}) :
    (∀ᵐ w ∂D.eventLaw g, q w) ↔ ∀ᵐ x ∂P, ∀ e ∈ D.layout.event x, q (D.eventTuple g x e) := by
  apply ae_iff.trans
  simpa only [compl_ofPred, mem_ofPred_eq, not_not] using D.eventLaw_ae_all hg hlift hcov hq.compl

end Erdos101.Ordinary29.OrdinaryModel
