import Submission.Scratch7Core.OrdinaryLayout
import Submission.Scratch7Core.GoodPart
import Submission.Scratch7Core.OrdinaryFiniteness

/-! # A connected ordinary model on one positive-intensity component

We condition the original law on having a nonempty finite component fiber, and
then select uniformly *one component of the whole sample*, without resampling
between events. The names of sites and lines are unchanged on this extension.
The constructor does not claim ergodicity of any subaction.
-/

open Set Filter MeasureTheory Erdos101.ComponentSelection
open scoped ENNReal

namespace Erdos101.Ordinary29.OrdinaryModel

variable {Ω Γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω]
  {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P] (D : OrdinaryModel v P)

abbrev FiniteComponents : Prop := ∀ᵐ w ∂P, (D.layout.graph.reps.fiber w).Finite

/-- Original old-to-new permutations exactly transport all components, also when the
event roster is empty. -/
theorem graphTransport (g : Γ) (w : Ω) : D.layout.graph.Transport D.layout.graph w (g +ᵥ w) (D.lineMove.perm g w) := by
  apply Connectivity.transport_of_sibling_iff D.layout.hevent D.layout.hedge D.layout.hevent D.layout.hedge
  apply Connectivity.sibling_iff_of_event_maps _ _ _ (D.eventMove.perm g w)
  · exact fun a ha => (D.eventMove.live g w a).mpr ha
  · intro j hj
    obtain ⟨a,rfl⟩ := (D.eventMove.perm g w).surjective j
    exact ⟨a,(D.eventMove.live g w a).mp hj,rfl⟩
  · exact D.edge_cov g w

noncomputable def onGraph : RelabelAction D.layout.graph (Multiplicative Γ) where
  label g w := D.lineMove.perm g.toAdd w
  transport g := D.graphTransport g.toAdd
  label_one w i _ := D.lineMove.zero w i
  label_mul g h w i _ := D.lineMove.add g.toAdd h.toAdd w i
  measurable_label _g i := (D.lineMove.joint i).comp measurable_prodMk_left

/-- Install locally: `letI := D.componentAction`. -/
@[instance_reducible] noncomputable def componentAction : AddAction Γ D.layout.Selected where
  vadd g := D.onGraph.act (Multiplicative.ofAdd g)
  zero_vadd := D.onGraph.one_act
  add_vadd g h := D.onGraph.mul_act (Multiplicative.ofAdd g) (Multiplicative.ofAdd h)

noncomputable abbrev componentLaw : Measure D.layout.Selected :=
  D.layout.graph.reps.carrierLaw (D.layout.graph.goodPart P)

/-- Field-level laws do not require any ergodic decomposition; probability and
positive intensity use only finiteness of the component fiber a.e. -/
private theorem cell_lintegrals (hfin : D.FiniteComponents) :
    0 < P D.layout.graph.goodSet ∧
      (∫⁻ z, ((D.layout.selectedLayout.cell z).card : ℝ≥0∞) ∂D.componentLaw) ∈ Ioo 0 ∞ := by
  let L := D.layout
  let E : Set (Ω × ℕ) := {q | q.2 ∈ L.cell q.1}
  have hE : MeasurableSet E := (measurable_from_prod_countable_left (f := fun q : Ω × ℕ => q.2 ∈ L.cell q.1)
    (measurable_finset_iff.mp L.measurable_cell)).setOf
  let tag := fun q : Ω × ℕ => L.edge q.1 q.2 0
  have ht : Measurable tag := measurable_from_prod_countable_left (fun e => L.hedge e 0)
  have hm : P.prod Measure.count E ∈ Ioo 0 ∞ := by
    rw [Measure.prod_apply hE]
    change (∫⁻ w, Measure.count ((L.cell w : Finset ℕ) : Set ℕ) ∂P) ∈ Ioo 0 ∞
    simp_rw [Measure.count_apply_finset, ← ENNReal.ofReal_natCast]
    rw [← ofReal_integral_eq_lintegral_ofReal D.integrable_cell (ae_of_all _ fun _ => Nat.cast_nonneg _)]
    exact ⟨ENNReal.ofReal_pos.mpr D.positive_cell,ENNReal.ofReal_lt_top⟩
  have ha (q : Ω × ℕ) (hq : q ∈ E) : tag q ∈ L.graph.active q.1 := by
    apply (Connectivity.rowGraph_active L.hevent L.hedge _ _).mpr
    exact ⟨q.2,(L.mem_cell.mp hq).1,0,rfl⟩
  obtain ⟨hG,_,_,hret⟩ := L.graph.goodPart_unitCell hE ht hfin (ae_of_all _ ha) hm
  refine ⟨hG, ?_⟩
  change (∫⁻ p : L.Selected, Measure.count {e | e ∈ L.cell p.val.1 ∧ L.graph.rel p.val.1 (L.edge p.val.1 e 0) p.val.2}
    ∂D.componentLaw) ∈ Ioo 0 ∞ at hret
  simpa only [← L.selectedCell_eq, Measure.count_apply_finset] using hret

theorem isProbabilityComponentLaw (hfin : D.FiniteComponents) : IsProbabilityMeasure D.componentLaw := by
  let := D.layout.graph.isProbabilityMeasure_goodPart (D.cell_lintegrals hfin).1
  exact D.layout.graph.reps.isProbabilityMeasure_carrierLaw (D.layout.graph.ae_good_goodPart P)

/-- Any a.e. property of the base remains true after conditioning and selection;
no measurability is needed for the property itself. -/
theorem componentLaw_ae_base {p : Ω → Prop} (h : ∀ᵐ x ∂P, p x) :
    ∀ᵐ z ∂D.componentLaw, p z.val.1 := by
  have hb := D.layout.graph.reps.measurePreserving_base (D.layout.graph.ae_good_goodPart P)
  exact hb.quasiMeasurePreserving.tendsto_ae ((D.layout.graph.goodPart_absolutelyContinuous P).ae_le h)

/-- Pullback of any base integrable observable; works also before taking a dominated
subroster. Positive probability of the event conditioned on is essential. -/
theorem componentLaw_integrable_base {f : Ω → ℝ} (hf : Integrable f P) (hfin : D.FiniteComponents) :
    Integrable (fun z => f z.val.1) D.componentLaw := by
  have hg : Integrable f (D.layout.graph.goodPart P) := hf.restrict.smul_measure
    (ENNReal.inv_ne_top.mpr (D.cell_lintegrals hfin).1.ne')
  have hb := D.layout.graph.reps.measurePreserving_base (D.layout.graph.ae_good_goodPart P)
  exact hb.integrable_comp_of_integrable hg

private theorem componentLaw_slab (hfin : D.FiniteComponents) (n : ℕ) :
    Integrable (fun z => ((D.layout.selectedLayout.slab z n).card : ℝ)) D.componentLaw := by
  have hs := D.layout.selectedLayout.measurable_slab n
  apply (D.componentLaw_integrable_base (D.finite_first n) hfin).mono'
    (((measurable_of_countable (fun s : Finset ℕ => (s.card : ℝ))).comp hs).aestronglyMeasurable)
  exact ae_of_all _ fun z => by
    simp only [Function.comp_apply, Real.norm_eq_abs, Nat.abs_cast]; exact_mod_cast Finset.card_le_card (D.layout.selectedSlab_subset z n)

private theorem componentLaw_cell (hfin : D.FiniteComponents) :
    Integrable (fun z => ((D.layout.selectedLayout.cell z).card : ℝ)) D.componentLaw ∧
    0 < ∫ z, ((D.layout.selectedLayout.cell z).card : ℝ) ∂D.componentLaw := by
  have hc := D.layout.selectedLayout.measurable_cell
  have hI : Integrable (fun z => ((D.layout.selectedLayout.cell z).card : ℝ)) D.componentLaw := by
    apply (D.componentLaw_integrable_base D.integrable_cell hfin).mono'
      (((measurable_of_countable (fun s : Finset ℕ => (s.card : ℝ))).comp hc).aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      simp only [Function.comp_apply, Real.norm_eq_abs, Nat.abs_cast]; exact_mod_cast Finset.card_le_card (D.layout.selectedCell_subset z)
  refine ⟨hI,ENNReal.ofReal_pos.mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => Nat.cast_nonneg _)]
  simpa only [ENNReal.ofReal_natCast] using (D.cell_lintegrals hfin).2.1

noncomputable section WithAction

local instance : AddAction Γ D.layout.Selected := D.componentAction

private theorem lineMove_component (g : Γ) (z : D.layout.Selected) (i : ℕ) :
    D.lineMove.perm g z.val.1 i ∈ D.layout.selectedLayout.line (g +ᵥ z) ↔ i ∈ D.layout.selectedLayout.line z := by
  have h := D.layout.graph.image_component D.layout.graph (D.graphTransport g) z
  change _ = D.layout.selectedLayout.line (g +ᵥ z) at h
  rw [←h]
  exact (D.lineMove.perm g z.val.1).injective.mem_set_image

private theorem eventMove_component (g : Γ) (z : D.layout.Selected) (e : ℕ) :
    D.eventMove.perm g z.val.1 e ∈ D.layout.selectedLayout.event (g +ᵥ z) ↔ e ∈ D.layout.selectedLayout.event z := by
  change (_ ∈ D.layout.event (g +ᵥ z.val.1) ∧ _ ∈ D.layout.selectedLayout.line (g +ᵥ z)) ↔
    (_ ∈ D.layout.event z.val.1 ∧ _ ∈ D.layout.selectedLayout.line z)
  rw [D.eventMove.live]
  exact and_congr_right fun he => (D.edge_cov g z.val.1 e he 0) ▸ D.lineMove_component g z _

/-- Exact pointwise action and model fields. The two probabilities are local instances
only (avoid promising `P`-a.s. nonempty fibers on the original space). -/
noncomputable def componentModel (hfin : D.FiniteComponents) :
    letI := D.isProbabilityComponentLaw hfin
    OrdinaryModel v D.componentLaw := by
  letI := D.isProbabilityComponentLaw hfin
  refine {
    layout := D.layout.selectedLayout
    joint := ?_
    preserving := fun g => D.onGraph.measurePreserving_act_goodPart (Multiplicative.ofAdd g) (D.preserving g)
    lineMove := {
      perm := fun g z => D.lineMove.perm g z.val.1
      joint := fun i => (D.lineMove.joint i).comp (measurable_fst.prodMk (D.layout.measurable_base.comp measurable_snd))
      zero := fun z => D.lineMove.zero z.val.1
      add := fun g h z => D.lineMove.add g h z.val.1
      live := D.lineMove_component }
    eventMove := {
      perm := fun g z => D.eventMove.perm g z.val.1
      joint := fun e => (D.eventMove.joint e).comp (measurable_fst.prodMk (D.layout.measurable_base.comp measurable_snd))
      zero := fun z => D.eventMove.zero z.val.1
      add := fun g h z => D.eventMove.add g h z.val.1
      live := D.eventMove_component }
    m_cov := fun g z i hi => D.m_cov g z.val.1 i (D.layout.selectedLine_live hi)
    b_cov := fun g z i hi => D.b_cov g z.val.1 i (D.layout.selectedLine_live hi)
    u_cov := fun g z i hi => D.u_cov g z.val.1 i (D.layout.selectedLine_live hi)
    slot_cov := fun g z i hi => D.slot_cov g z.val.1 i (D.layout.selectedLine_live hi)
    pos_cov := fun g z e he => D.pos_cov g z.val.1 e he.1
    edge_cov := fun g z e he => D.edge_cov g z.val.1 e he.1
    M := D.M
    Δ := D.Δ
    gap_pos := D.gap_pos
    bound := fun z i hi => D.bound z.val.1 i (D.layout.selectedLine_live hi)
    gap := fun z i hi j hj => D.gap z.val.1 i (D.layout.selectedLine_live hi) j (D.layout.selectedLine_live hj)
    simple := fun z => (D.simple z.val.1).mono fun _ hi => D.layout.selectedLine_live hi
    distinct_sites := fun z => (D.distinct_sites z.val.1).mono fun _ he => he.1
    types := fun z e he => D.types z.val.1 e he.1
    meet := fun z e he => D.meet z.val.1 e he.1
    finite_first := D.componentLaw_slab hfin
    integrable_cell := (D.componentLaw_cell hfin).1
    positive_cell := (D.componentLaw_cell hfin).2
    cap_liftable := (D.componentLaw_ae_base D.cap_liftable).mono fun z hz => D.layout.selectedCapLift z hz }
  let : MeasurableSpace (Multiplicative Γ) := inferInstanceAs (MeasurableSpace Γ)
  exact D.onGraph.measurable_act_pair D.joint (fun i => D.lineMove.joint i)

end WithAction
end Erdos101.Ordinary29.OrdinaryModel
