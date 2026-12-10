import Submission.HNSix.LeafKernel

/-! Translation continuity in symmetric-difference measure, including simultaneous
contacts for a finite collection of possibly dependent displacements. -/
noncomputable section
namespace HNSix.LeafArc
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal symmDiff

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

private theorem tendsto_ac {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : ν ≪ volume)
    {α : Type*} {l : Filter α} {s : α → Set ℂ} (h : Tendsto (volume ∘ s) l (𝓝 0)) :
    Tendsto (ν ∘ s) l (𝓝 0) := by
  have ht := tendsto_setLIntegral_zero
    (f := ν.rnDeriv volume) (by rw [Measure.lintegral_rnDeriv hν]; exact measure_ne_top _ _) h
  simpa only [Measure.setLIntegral_rnDeriv hν, Function.comp_def] using ht

private theorem translate_finite {D : Set ℂ} (hD : MeasurableSet D) (hfin : volume D ≠ ∞)
    {w : Ω → ℂ} (hw : Measure.QuasiMeasurePreserving w P volume) (s : ℂ) :
    Tendsto (fun x : ℂ => P ({ω | x+w ω ∈ D} ∆ {ω | s+w ω ∈ D})) (𝓝 s) (𝓝 0) := by
  let f (x : ℂ) : C(ℂ,ℂ) := ⟨fun z => x+z, continuous_const.add continuous_id⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _ continuous_add
  have hfm (x : ℂ) : MeasurePreserving (f x) volume volume := measurePreserving_add_left volume x
  let T (x : ℂ) := (f x ⁻¹' D) ∆ (f s ⁻¹' D)
  have hT : Tendsto (volume ∘ T) (𝓝 s) (𝓝 0) :=
    tendsto_measure_symmDiff_preimage_nhds_zero (hf.tendsto s) (.of_forall hfm) (hfm s) hD.nullMeasurableSet hfin
  have hm (x : ℂ) : MeasurableSet (T x) := ((hfm x).measurable hD).symmDiff ((hfm s).measurable hD)
  have h := tendsto_ac hw.absolutelyContinuous hT
  apply h.congr
  intro x
  change P.map w (T x) = _
  rw [Measure.map_apply hw.measurable (hm x)]
  dsimp only [T]; rw [preimage_symmDiff]
  rfl

/-- A bounded random displacement with absolutely continuous law smooths translations
of *every* Borel indicator, including indicators not in global `L¹(volume)`. -/
theorem translate_indicator {D : Set ℂ} (hD : MeasurableSet D) {w : Ω → ℂ}
    (hw : Measure.QuasiMeasurePreserving w P volume) {R : ℝ} (hR : ∀ ω, ‖w ω‖ ≤ R) (s : ℂ) :
    Tendsto (fun x : ℂ => P ({ω | x+w ω ∈ D} ∆ {ω | s+w ω ∈ D})) (𝓝 s) (𝓝 0) := by
  let B := ball s (R+2)
  have H (x : ℂ) (hx : x ∈ ball s 1) : {ω | x+w ω ∈ D ∩ B} = {ω | x+w ω ∈ D} := by
    ext ω
    refine and_iff_left ?_
    change dist (x+w ω) s < R+2
    have hh := dist_triangle (x+w ω) x s
    rw [add_comm x (w ω), dist_add_self_left] at hh
    rw [add_comm (w ω) x] at hh
    linarith [hR ω, show dist x s < 1 from hx]
  apply (translate_finite (hD.inter measurableSet_ball) (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)) hw s).congr'
  filter_upwards [ball_mem_nhds s zero_lt_one] with x hx
  rw [H x hx,H s (mem_ball_self zero_lt_one)]

/-- The event of simultaneous translated contacts on a set of leaves. -/
def contacts {ι : Type*} (J : Finset ι) (D : ι → Set ℂ) (w : ι → Ω → ℂ) (s : ℂ) : Set Ω :=
  {ω | ∀ j ∈ J, s + w j ω ∈ D j}

/-- No joint density of the whole tuple is required: the individual displacement
laws suffice for continuity in symmetric-difference measure of a finite conjunction. -/
theorem tendsto_contacts {ι : Type*} (J : Finset ι) (D : ι → Set ℂ) (w : ι → Ω → ℂ)
    (hD : ∀ j ∈ J, MeasurableSet (D j)) (hw : ∀ j ∈ J, Measure.QuasiMeasurePreserving (w j) P volume)
    {R : ℝ} (hR : ∀ j ∈ J, ∀ ω, ‖w j ω‖ ≤ R) (s : ℂ) :
    Tendsto (fun x => P (contacts J D w x ∆ contacts J D w s)) (𝓝 s) (𝓝 0) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [contacts]
  | @insert i J hi ih =>
    have h₁ := translate_indicator (hD i (by simp)) (hw i (by simp)) (hR i (by simp)) s
    have h₂ := ih (fun j hj => hD j (by simp [hj])) (fun j hj => hw j (by simp [hj])) (fun j hj => hR j (by simp [hj]))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h₁.add h₂) (fun _ => bot_le)
    intro x
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω
    simp only [Set.mem_symmDiff, contacts, Set.mem_ofPred_eq, Finset.forall_mem_insert, Set.mem_union]
    tauto

omit [IsFiniteMeasure P] in
/-- The zero locus of a continuous-in-measure family of events is closed. -/
theorem isClosed_kernel_zero {E : ℂ → Set Ω}
    (h : ∀ s, Tendsto (fun x => P (E x ∆ E s)) (𝓝 s) (𝓝 0)) : IsClosed {s | P (E s) = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro s hs
  have hp : 0 < P (E s) := pos_iff_ne_zero.mpr hs
  filter_upwards [(h s).eventually (gt_mem_nhds hp)] with x hx
  intro hz
  have he : E x =ᵐ[P] (∅ : Set Ω) := ae_eq_empty.mpr hz
  have : P (E x ∆ E s) = P (E s) := (measure_congr (he.symmDiff (ae_eq_refl (E s)))).trans (congrArg P (bot_symmDiff _))
  exact hx.ne this

end HNSix.LeafArc
