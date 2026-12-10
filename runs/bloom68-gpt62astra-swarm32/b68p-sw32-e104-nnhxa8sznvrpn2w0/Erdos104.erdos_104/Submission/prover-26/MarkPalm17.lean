import Submission.RankLimit17

/-!
# Palm law on the three marks of a stationary rank law

One tick goes to the **next mark**, not to the next lattice step of a subdivided edge.
`exists_mark_system` returns the normalized law, a measurable permutation, and the
signed jump read from the outgoing `Next` bit. In particular the jump is meaningful
on spatially periodic configurations. The next role is `(T z).2`.

`MarkSystem.arrows_all_roots` gives both arrows on every edge of almost every area
sample. `mark_law_eq_sum` and `mark_uniform_weights` identify the *unnormalized*
law for the site and square-window APIs. Its integral of jump length is exactly
`jumpCost`; the incidence-plus-length weight costs `3 * μ {marked} + jumpCost` per
area site. There is no second-moment assumption.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace Erdos104.Stationary.Palm.Rank

abbrev MarkState := Code × Role

/-- Count once for each **role** at a marked site. The right hand side is also
`DiscretePalm.palm μ marks` unfolded; no compatibility import is needed. -/
theorem mark_law_eq_sum (μ : Measure Code) [SFinite μ] :
    law μ marks = Measure.sum (fun i : Role => (μ.restrict {x | Marked x 0}).map (fun x => (x,i))) := by
  simpa only [Measure.prod_dirac, marks] using (law_eq_sum (μ := μ) measurable_marks)

/-- Measurable-set form, exactly the `SiteCore.UniformWeights` test on the raw law. -/
theorem mark_uniform_weights (μ : Measure Code) [SFinite μ] (E : Set MarkState) (hE : MeasurableSet E) :
    law μ marks E = ∑ i : Role, μ ({x | Marked x 0} ∩ {x | (x,i) ∈ E}) := by
  rw [mark_law_eq_sum, Measure.sum_apply _ hE, tsum_fintype]
  apply Finset.sum_congr rfl; intro i _
  rw [Measure.map_apply measurable_prodMk_right hE, Measure.restrict_apply (measurable_prodMk_right hE), inter_comm]
  rfl

/-- Origin form of the raw integral for any nonnegative measurable weight. Indicators
are inside the sum, so no weight on an inactive slot contributes. -/
theorem lintegral_origin_cost (μ : Measure Code) [SFinite μ] {f : MarkState → ℝ}
    (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) :
    ∫⁻ x, ENNReal.ofReal (∑ i : Role, (marks i).indicator (fun y => f (y,i)) x) ∂μ =
      ∫⁻ z, ENNReal.ofReal (f z) ∂law μ marks := by
  have he (x : Code) : ENNReal.ofReal (∑ i : Role, (marks i).indicator (fun y => f (y,i)) x) =
      ∑ i : Role, (marks i).indicator (fun y => ENNReal.ofReal (f (y,i))) x := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => indicator_nonneg (fun _ _ => h0 _) x]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : x ∈ marks i <;> simp [hi]
  simp_rw [he]
  rw [lintegral_finsetSum Finset.univ (f := fun i x => (marks i).indicator (fun y => ENNReal.ofReal (f (y,i))) x)
      (fun i _ => (hf.ennreal_ofReal.comp (measurable_prodMk_right (y := i))).indicator (measurable_marks i)),
    mark_law_eq_sum, lintegral_sum_measure, tsum_fintype]
  apply Finset.sum_congr rfl; intro i _
  rw [lintegral_indicator (measurable_marks i), lintegral_map hf.ennreal_ofReal measurable_prodMk_right]
  rfl

variable {μ : ProbabilityMeasure Code} {d D : ℕ}

private theorem mark_match (h : RankLaw μ d D) :
    ∀ᵐ x ∂(μ : Measure Code), jumps.Matches (Action.ofConf h.stationary) marks x :=
  h.valid.mono fun _ hx => matches_jumps h.stationary hx.matching

/-- The *same* raw law split by its outgoing edge tile, without changing the root. -/
theorem mark_law_eq_sum_tiles (h : RankLaw μ d D) :
    law (μ : Measure Code) marks = Measure.sum (fun i =>
      ((μ : Measure Code).restrict (jumps.event i)).prod (Measure.dirac (jumps.src i))) :=
  law_eq_sum_tiles marks jumps.src jumps.event measurable_jumps ((mark_match h).mono fun _ hx => hx.outgoing)

/-- Campbell identity for any quantity known on the outgoing tiles, with no cutoff
on their lengths or disjointness assumption on the different roles in `Code`. -/
theorem lintegral_mark_tiles (h : RankLaw μ d D) {F : MarkState → ℝ≥0∞} {w : Jump → ℝ≥0∞}
    (hw : ∀ᵐ x ∂(μ : Measure Code), ∀ i, x ∈ jumps.event i → F (x,jumps.src i) = w i) :
    ∫⁻ z, F z ∂law (μ : Measure Code) marks = ∑' i, w i * (μ : Measure Code) (jumps.event i) := by
  rw [mark_law_eq_sum_tiles h, lintegral_sum_measure]
  apply tsum_congr; intro i
  rw [Measure.prod_dirac, (measurableEmbedding_prod_mk_right _).lintegral_map]
  have he := (ae_restrict_iff' (measurable_jumps i)).2 (hw.mono fun _ hx => hx i)
  rw [lintegral_congr_ae (f := fun x => F (x,jumps.src i)) (g := fun _ => w i) he, lintegral_const,
    Measure.restrict_apply_univ]

/-- A mark-clock system for the given area law. `raw.preserving` uses the unnormalized
law; `preserving` uses the probability. Off the relevant conull sets the measurable
equivalence and signed observable are merely extensions. -/
structure MarkSystem (h : RankLaw μ d D) (ν : ProbabilityMeasure MarkState)
    (T : MarkState ≃ᵐ MarkState) (Δ : MarkState → Grid) : Prop where
  normalized : (ν : Measure _) = (intensity (μ : Measure Code) marks)⁻¹ • law (μ : Measure Code) marks
  raw : jumps.Transport (Action.ofConf h.stationary) marks T
  preserving : MeasurePreserving T (ν : Measure _) ν
  same_ae : ae (ν : Measure _) = ae (law (μ : Measure Code) marks)
  measurable_delta : Measurable Δ
  delta_on_tile : ∀ᵐ x ∂(μ : Measure Code), ∀ i, x ∈ jumps.event i → Δ (x,jumps.src i) = jumps.disp i

private theorem mark_mass_ne_zero (h : RankLaw μ d D) : intensity (μ : Measure Code) marks ≠ 0 := by
  rw [mark_intensity]; exact mul_ne_zero (by norm_num) h.marked_pos.ne'

private theorem mark_mass_ne_top (μ : ProbabilityMeasure Code) : intensity (μ : Measure Code) marks ≠ ∞ := by
  rw [mark_intensity]; exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)

/-- Useful when applying a finite-measure theorem directly to the unnormalized law. -/
theorem mark_law_finite (μ : ProbabilityMeasure Code) : IsFiniteMeasure (law (μ : Measure Code) marks) :=
  ⟨by rw [law_univ measurable_marks]; exact (mark_mass_ne_top μ).lt_top⟩

/-- **Mark-to-mark Palm**, built directly from `h.valid` and its two matching rules.
The intensity for normalization is `3 * μ {x | Marked x 0}`, not the jump intensity. -/
theorem exists_mark_system (h : RankLaw μ d D) :
    ∃ (ν : ProbabilityMeasure MarkState) (T : MarkState ≃ᵐ MarkState) (Δ : MarkState → Grid),
      MarkSystem h ν T Δ := by
  let a := Action.ofConf h.stationary
  have hm := mark_match h
  obtain ⟨T,hT⟩ := exists_transport a marks jumps measurable_jumps hm
  obtain ⟨Δ,mΔ,hΔ⟩ := exists_observable a jumps measurable_jumps hm 0 jumps.disp
  have h0 := mark_mass_ne_zero h
  have hf := mark_mass_ne_top μ
  exact ⟨probability (μ : Measure Code) marks measurable_marks h0 hf,T,Δ,
    ⟨rfl,hT,preserving_probability hT.preserving measurable_marks h0 hf,ae_probability measurable_marks h0 hf,mΔ,hΔ⟩⟩

variable {h : RankLaw μ d D} {ν : ProbabilityMeasure MarkState} {T : MarkState ≃ᵐ MarkState} {Δ : MarkState → Grid}

/-- The signed displacement when going *from* the current mark *to* its predecessor. -/
def backDelta (T : MarkState ≃ᵐ MarkState) (Δ : MarkState → Grid) (z : MarkState) : Grid := -Δ (T.symm z)

/-- A unit of incidence and the full outgoing Manhattan length, both charged at the mark. -/
def markWeight (Δ : MarkState → Grid) (z : MarkState) : ℝ := 1 + taxiLength (Δ z)

namespace MarkSystem
variable (S : MarkSystem h ν T Δ)
include S

omit S in
theorem measurable_next_role (T : MarkState ≃ᵐ MarkState) : Measurable (fun z => (T z).2) :=
  measurable_snd.comp T.measurable

theorem measurable_backDelta : Measurable (backDelta T Δ) := (S.measurable_delta.comp T.symm.measurable).neg

/-- Transfer a test in either direction; the test need not be measurable. -/
theorem ae_iff_all_roots {p : MarkState → Prop} :
    (∀ᵐ z ∂(ν : Measure _), p z) ↔ ∀ᵐ x ∂(μ : Measure Code), ∀ u i, Marked x u → p (shift u x,i) := by
  rw [S.same_ae]
  simpa only [Action.ofConf, marks, mem_ofPred_eq, marked_shift, zero_add] using
    (ae_law_iff_all_roots (Action.ofConf h.stationary) (p := p) measurable_marks)

theorem ae_valid_mark : ∀ᵐ z ∂(ν : Measure MarkState), ValidCode z.1 ∧ Marked z.1 0 := by
  rw [S.same_ae, ae_law_iff measurable_marks]
  exact fun _ => h.valid.mono fun _ hv hx => ⟨hv,hx⟩

/-- The signed difference, the new role, and the change of root for both orientations
of **every actual edge** in almost every area sample (also for periodic codes). -/
theorem arrows_all_roots : ∀ᵐ x ∂(μ : Measure Code), ∀ a b : Slot, Next x a b →
    Δ (shift a.1 x,a.2) = b.1 - a.1 ∧ T (shift a.1 x,a.2) = (shift b.1 x,b.2) ∧
    backDelta T Δ (shift b.1 x,b.2) = a.1 - b.1 ∧ T.symm (shift b.1 x,b.2) = (shift a.1 x,a.2) := by
  filter_upwards [h.valid, ae_all_shifts h.stationary S.delta_on_tile, S.raw.arrows_all_roots] with x hv hΔ hT
  rintro ⟨u,i⟩ ⟨v,j⟩ hn
  have hd : v - u ≠ 0 := sub_ne_zero.mpr (hv.matching.endpoints _ _ hn).2.2.symm
  let e : Jump := (i,⟨v-u,hd⟩,j)
  have he : shift u x ∈ jumps.event e := by
    change Next (shift u x) (0,i) (v-u,j)
    simpa only [next_shift, move, zero_add, sub_add_cancel] using hn
  have hd' : Δ (shift u x,i) = v-u := hΔ u e he
  have hf := (hT u).1 e he
  change T (shift u x,i) = (shift (u + (v-u)) x,j) at hf
  rw [add_sub_cancel] at hf
  have hb : T.symm (shift v x,j) = (shift u x,i) := by rw [← hf, T.symm_apply_apply]
  exact ⟨hd',hf,by simp only [backDelta,hb,hd',neg_sub],hb⟩

/-- Conversely each active mark is sent to the actual successor and predecessor,
with their coordinates in the original unshifted frame. -/
theorem next_prev_all_roots : ∀ᵐ x ∂(μ : Measure Code), ∀ a : Slot, Active x a →
    Next x a (a.1 + Δ (shift a.1 x,a.2), (T (shift a.1 x,a.2)).2) ∧
    Next x (a.1 + backDelta T Δ (shift a.1 x,a.2), (T.symm (shift a.1 x,a.2)).2) a := by
  filter_upwards [h.valid,S.arrows_all_roots] with x hv ha a hl
  obtain ⟨b,hn,_⟩ := hv.matching.successor a hl
  obtain ⟨c,hp,_⟩ := hv.matching.predecessor a hl
  obtain ⟨hd,ht,_,_⟩ := ha a b hn
  obtain ⟨_,_,hd',ht'⟩ := ha c a hp
  simpa only [hd,ht,hd',ht',add_sub_cancel,Prod.mk.eta] using And.intro hn hp

/-- Root-frame form under the mark probability. -/
theorem reroot : ∀ᵐ z ∂(ν : Measure _), Next z.1 (0,z.2) (Δ z,(T z).2) ∧ (T z).1 = shift (Δ z) z.1 := by
  rw [S.same_ae]
  apply ae_law_of_tiles (Action.ofConf h.stationary) measurable_marks (mark_match h)
  filter_upwards [S.raw.arrows,S.delta_on_tile] with x ht hd i hi
  rw [ht.1 i hi,hd i hi]
  exact ⟨hi,rfl⟩

/-- The inverse has the negative of the same signed tile displacement, in the target frame. -/
theorem reroot_symm : ∀ᵐ z ∂(ν : Measure _), Next z.1 (backDelta T Δ z,(T.symm z).2) (0,z.2) ∧
    (T.symm z).1 = shift (backDelta T Δ z) z.1 := by
  have H := (S.preserving.symm T).quasiMeasurePreserving.ae S.reroot
  filter_upwards [H] with z hz
  simp only [T.apply_symm_apply] at hz
  obtain ⟨hn,he⟩ := hz
  constructor
  · simpa only [he,backDelta,next_shift,move,neg_add_cancel,zero_add] using hn
  · rw [he, backDelta, ← shift_add, add_neg_cancel, shift_zero]

/-- The full first moment, without normalizing or dividing by a length-biased mass. -/
theorem raw_length : ∫⁻ z, (taxiLength (Δ z) : ℝ≥0∞) ∂law (μ : Measure Code) marks = jumpCost (μ : Measure Code) :=
  lintegral_mark_tiles h (S.delta_on_tile.mono fun _ hx i hi => congrArg (fun v => (taxiLength v : ℝ≥0∞)) (hx i hi))

theorem mean_length : ∫⁻ z, (taxiLength (Δ z) : ℝ≥0∞) ∂(ν : Measure _) =
    (intensity (μ : Measure Code) marks)⁻¹ * jumpCost (μ : Measure Code) := by
  rw [S.normalized,lintegral_smul_measure,S.raw_length,smul_eq_mul]

theorem mean_length_lt_top : (∫⁻ z, (taxiLength (Δ z) : ℝ≥0∞) ∂(ν : Measure _)) < ∞ := by
  rw [S.mean_length]
  exact (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (mark_mass_ne_zero h))
    (h.cost.trans_lt (ENNReal.natCast_lt_top D)).ne).lt_top

/-- Raw vs. normalized integrability, for users of either version of the mark law. -/
theorem integrable_iff_raw {E : Type*} [NormedAddCommGroup E] {f : MarkState → E} :
    Integrable f (ν : Measure _) ↔ Integrable f (law (μ : Measure Code) marks) := by
  rw [S.normalized,integrable_smul_measure (ENNReal.inv_ne_zero.mpr (mark_mass_ne_top μ))
    (ENNReal.inv_ne_top.mpr (mark_mass_ne_zero h))]

private theorem measurable_length : Measurable fun z => (taxiLength (Δ z) : ℝ) :=
  (measurable_of_countable (f := fun v => (taxiLength v : ℝ))).comp S.measurable_delta

theorem integrable_length : Integrable (fun z => (taxiLength (Δ z) : ℝ)) (ν : Measure _) := by
  apply S.integrable_iff_raw.mpr
  refine ⟨S.measurable_length.aestronglyMeasurable,?_⟩
  simpa only [HasFiniteIntegral,Real.enorm_natCast,S.raw_length] using h.cost.trans_lt (ENNReal.natCast_lt_top D)

omit S in
private theorem coord_bound (v : Grid) : ‖(v.1 : ℝ)‖ ≤ taxiLength v ∧ ‖(v.2 : ℝ)‖ ≤ taxiLength v := by
  simp only [Real.norm_eq_abs,taxiLength,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs]
  exact ⟨le_add_of_nonneg_right (abs_nonneg _),le_add_of_nonneg_left (abs_nonneg _)⟩

theorem integrable_fst : Integrable (fun z => ((Δ z).1 : ℝ)) (ν : Measure _) :=
  S.integrable_length.mono'
    (((measurable_of_countable (f := fun v : Grid => (v.1 : ℝ))).comp S.measurable_delta).aestronglyMeasurable)
    (ae_of_all _ fun z => (coord_bound (Δ z)).1)

theorem integrable_snd : Integrable (fun z => ((Δ z).2 : ℝ)) (ν : Measure _) :=
  S.integrable_length.mono'
    (((measurable_of_countable (f := fun v : Grid => (v.2 : ℝ))).comp S.measurable_delta).aestronglyMeasurable)
    (ae_of_all _ fun z => (coord_bound (Δ z)).2)

/-- Also integrable for the ordinary (max) norm on the integer grid. -/
theorem integrable_delta : Integrable Δ (ν : Measure _) := by
  apply S.integrable_length.mono' S.measurable_delta.aestronglyMeasurable
  apply ae_of_all; intro z
  simpa only [Prod.norm_def,max_le_iff,Int.norm_eq_abs,Real.norm_eq_abs] using coord_bound (Δ z)

theorem mean_enorm_lt_top : (∫⁻ z, ‖Δ z‖ₑ ∂(ν : Measure _)) < ∞ := S.integrable_delta.hasFiniteIntegral

theorem integrable_backDelta : Integrable (backDelta T Δ) (ν : Measure _) :=
  ((S.preserving.symm T).integrable_comp_of_integrable S.integrable_delta).neg

theorem measurable_weight : Measurable (markWeight Δ) := measurable_const.add S.measurable_length

omit S in
theorem weight_nonneg (z : MarkState) : 0 ≤ markWeight Δ z := by unfold markWeight; positivity

/-- First moment needed for cost `1 + ℓ` at **origins**, not at intermediate steps. -/
theorem raw_weight : ∫⁻ z, ENNReal.ofReal (markWeight Δ z) ∂law (μ : Measure Code) marks =
    3 * (μ : Measure Code) {x | Marked x 0} + jumpCost (μ : Measure Code) := by
  simp only [markWeight, ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1) (Nat.cast_nonneg _),
    ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul,law_univ measurable_marks,mark_intensity,S.raw_length]

theorem raw_weight_ne_top : ∫⁻ z, ENNReal.ofReal (markWeight Δ z) ∂law (μ : Measure Code) marks ≠ ∞ := by
  rw [S.raw_weight]; exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _),
    (h.cost.trans_lt (ENNReal.natCast_lt_top D)).ne⟩

theorem origin_weight : ∫⁻ x, ENNReal.ofReal (∑ i : Role, (marks i).indicator (fun y => markWeight Δ (y,i)) x)
    ∂(μ : Measure Code) = 3 * (μ : Measure Code) {x | Marked x 0} + jumpCost (μ : Measure Code) :=
  (lintegral_origin_cost _ S.measurable_weight weight_nonneg).trans S.raw_weight

/-- The expected *sum* in any finite rank window is its area (number of sites)
times the origin cost. This is a first moment, not a maximal or ergodic theorem. -/
theorem window_weight (W : Finset Grid) :
    ∫⁻ x, ENNReal.ofReal (∑ u ∈ W, ∑ i : Role,
      (marks i).indicator (fun y => markWeight Δ (y,i)) (shift u x)) ∂(μ : Measure Code) =
        W.card * (3 * (μ : Measure Code) {x | Marked x 0} + jumpCost (μ : Measure Code)) := by
  let g (x : Code) := ∑ i : Role, (marks i).indicator (fun y => markWeight Δ (y,i)) x
  have hg : Measurable g := Finset.measurable_fun_sum _ fun i _ =>
    (S.measurable_weight.comp measurable_prodMk_right).indicator (measurable_marks i)
  have hn (x : Code) : 0 ≤ g x := Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => weight_nonneg _) _
  change ∫⁻ x, ENNReal.ofReal (∑ u ∈ W, g (shift u x)) ∂(μ : Measure Code) = _
  have he (x : Code) := ENNReal.ofReal_sum_of_nonneg (s := W) (fun u _ => hn (shift u x))
  simp_rw [he]
  rw [lintegral_finsetSum W (f := fun u x => ENNReal.ofReal (g (shift u x))) (fun u _ =>
    hg.ennreal_ofReal.comp (h.stationary u).measurable)]
  have hw (u : Grid) := ((h.stationary u).lintegral_comp hg.ennreal_ofReal).trans S.origin_weight
  simp only [hw,Finset.sum_const,nsmul_eq_mul]

end MarkSystem
end Erdos104.Stationary.Palm.Rank
