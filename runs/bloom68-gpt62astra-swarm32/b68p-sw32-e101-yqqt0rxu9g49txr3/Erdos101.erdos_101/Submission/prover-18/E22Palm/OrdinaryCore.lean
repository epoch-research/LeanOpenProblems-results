import Submission.E22Palm.OrdinaryFrame

/-!
# Pruning an ordinary model returns an ordinary model

The permutation cocycles, coefficients, sites, tags and four slot identities are unchanged.
Only active names are thinned. The resulting stationary model has at least half the old
expected unit-cell count and one deterministic positive lower bound for the bilateral rates
of *every* active line of almost every sample. The rates use cardinalities of sets of actual
incident event names, without multiplicity over the four slots.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology Classical
namespace Erdos101.Ordinary29
open LinePalm
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Set of distinct names of active incident events in this actual half-open window. -/
def Layout.hits (L : Layout Ω) (ω : Ω) (i : ℕ) (a b : ℝ) : Set ℕ :=
  {e | e ∈ L.event ω ∧ (L.pos ω e).1 ∈ Ico a b ∧ ∃ s, i = L.edge ω e s}

/-- Entire ordinary array conclusion. `ncard` is interpreted only with genuine finite cells. -/
def Layout.HighRate (L : Layout Ω) (c : ℝ) (ω : Ω) (i : ℕ) : Prop :=
  (∀ d : ℤ, (L.hits ω i d (d+1)).Finite) ∧ ∃ r : ℝ, c ≤ r ∧
    Tendsto (fun n : ℕ => ((L.hits ω i 0 n).ncard : ℝ) / n) atTop (𝓝 r) ∧
    Tendsto (fun n : ℕ => ((L.hits ω i (1-n) 1).ncard : ℝ) / n) atTop (𝓝 r)

namespace OrdinaryModel
variable [StandardBorelSpace Ω] [AddAction Site Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (O : OrdinaryModel lattice μ) (K : O.frame.Thinning O.frame.unitMarks)

/-- Even on exceptional samples, cardinalities of all bounded incident windows are genuine:
`meet` confines their event positions to one bounded box. There is no uniform line-count cap. -/
theorem hits_finite (ω : Ω) (i : ℕ) (a b : ℝ) : (O.layout.hits ω i a b).Finite := by
  let T := |a| + |b|
  let Y := |O.layout.m ω i| * T + |O.layout.b ω i|
  have hT : 0 ≤ T := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hY : 0 ≤ Y := add_nonneg (mul_nonneg (abs_nonneg _) hT) (abs_nonneg _)
  apply (O.layout.finiteEvents ω (T+Y)).subset
  rintro e ⟨he,ht,s,hp⟩
  have hb : |(O.layout.pos ω e).1| ≤ T := by
    apply abs_le.mpr
    dsimp [T]; constructor <;> linarith [ht.1,ht.2,le_abs_self b,neg_abs_le a,abs_nonneg a,abs_nonneg b]
  have hm := O.meet ω e he s
  change O.layout.m ω _ * (O.layout.pos ω e).1 + O.layout.b ω _ = _ at hm
  rw [← hp] at hm
  have hy : |(O.layout.pos ω e).2| ≤ Y := by
    rw [← hm]
    calc _ ≤ |O.layout.m ω i * (O.layout.pos ω e).1| + |O.layout.b ω i| := abs_add_le ..
         _ ≤ Y := by rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) le_rfl
  exact ⟨he,by linarith,by linarith⟩

/-- Use the intrinsic slot of each real line to decide which of the four root masks to read. -/
def lineKeep : Set (Ω × ℕ) := {p | p ∈ O.frame.fill (K.a (O.layout.slot p.1 p.2))}

theorem measurableSet_lineKeep : MeasurableSet (O.lineKeep K) := by
  let role := fun p : Ω × ℕ => O.layout.slot p.1 p.2
  have hm : Measurable role := measurable_from_prod_countable_left O.layout.hslot
  have h : O.lineKeep K = ⋃ s, role ⁻¹' {s} ∩ O.frame.fill (K.a s) := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, exists_eq_left']
    rfl
  rw [h]
  exact MeasurableSet.iUnion fun s => (hm (measurableSet_singleton s)).inter
    (O.frame.measurableSet_fill (K.measurable_a s))

theorem lineKeep_shift (g : Site) (x : Ω) (i : ℕ) :
    (g +ᵥ x, O.lineMove.perm g x i) ∈ O.lineKeep K ↔ (x,i) ∈ O.lineKeep K := by
  change (_,_) ∈ O.frame.fill (K.a (O.layout.slot (g +ᵥ x) (O.lineMove.perm g x i))) ↔
    (x,i) ∈ O.frame.fill (K.a (O.layout.slot x i))
  constructor
  · intro h
    have hi := (O.lineMove.live g x i).mp h.1
    rw [O.slot_cov g x i hi] at h
    exact (K.actual_line_shift _ g.1 g.2 (x,i)).mp h
  · intro h
    rw [O.slot_cov g x i h.1]
    exact (K.actual_line_shift _ g.1 g.2 (x,i)).mpr h

/-- Exactly the old active events with all four actual endpoints in the thinned roster. -/
theorem mem_kept_iff (x : Ω) (e : ℕ) : (x,e) ∈ O.frame.kept K.F ↔
    e ∈ O.layout.event x ∧ ∀ s, (x,O.layout.edge x e s) ∈ O.lineKeep K := by
  rw [K.mem_unit_kept]
  constructor <;> rintro ⟨he,ha⟩ <;> refine ⟨he,fun s => ?_⟩
  · change (x,O.layout.edge x e s) ∈ O.frame.fill (K.a (O.layout.slot x (O.layout.edge x e s)))
    rw [O.types x e he s]; exact ha s
  · have h := ha s
    change (x,O.layout.edge x e s) ∈ O.frame.fill (K.a (O.layout.slot x (O.layout.edge x e s))) at h
    rwa [O.types x e he s] at h

/-- The new arrays keep all original readouts and four-way incidence records. -/
def thinLayout : Layout Ω := { O.layout with
  line := fun x => {i | (x,i) ∈ O.lineKeep K}
  event := fun x => {e | (x,e) ∈ O.frame.kept K.F}
  hline := fun _ => (measurable_id.prodMk measurable_const) (O.measurableSet_lineKeep K)
  hevent := fun _ => (measurable_id.prodMk measurable_const) (O.frame.measurableSet_kept K.measurable_F)
  live := fun x e he s => ((O.mem_kept_iff K x e).mp he).2 s
  finiteLines := fun x r => (O.layout.finiteLines x r).subset fun _ hi => ⟨hi.1.1,hi.2⟩
  finiteEvents := fun x r => (O.layout.finiteEvents x r).subset fun _ he => ⟨he.1.1,he.2⟩ }

theorem thin_slab_sub (x R) : (O.thinLayout K).slab x R ⊆ O.layout.slab x R := by
  intro i hi
  rw [Layout.mem_slab] at hi ⊢
  exact ⟨hi.1.1,hi.2⟩

theorem thin_cell_sub (x) : (O.thinLayout K).cell x ⊆ O.layout.cell x := by
  intro e he
  rw [Layout.mem_cell] at he ⊢
  exact ⟨he.1.1,he.2⟩

omit [StandardBorelSpace Ω] [AddAction Site Ω] [IsProbabilityMeasure μ] in
private theorem integrable_card_sub {f g : Ω → Finset ℕ} (hf : Measurable f)
    (hg : Integrable (fun x => ((g x).card : ℝ)) μ) (h : ∀ x, f x ⊆ g x) :
    Integrable (fun x => ((f x).card : ℝ)) μ := by
  have hm : Measurable (fun x => ((f x).card : ℝ)) := (measurable_of_countable (fun t : Finset ℕ => (t.card : ℝ))).comp hf
  apply hg.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Finset.card_le_card (h x)

theorem thin_integrable_cell : Integrable (fun x => (((O.thinLayout K).cell x).card : ℝ)) μ :=
  integrable_card_sub (O.thinLayout K).measurable_cell O.integrable_cell (O.thin_cell_sub K)

theorem thin_half : (∫ x, ((O.layout.cell x).card : ℝ) ∂μ) / 2 ≤
    ∫ x, (((O.thinLayout K).cell x).card : ℝ) ∂μ := by
  have eq : (μ.prod Measure.count) (O.frame.kept K.F ∩ O.frame.unitMarks) =
      ENNReal.ofReal (∫ x, (((O.thinLayout K).cell x).card : ℝ) ∂μ) := by
    apply prod_count_eq_integral_card ((O.frame.measurableSet_kept K.measurable_F).inter O.frame.measurableSet_unitMarks)
      _ (O.thin_integrable_cell K)
    intro ω
    ext e
    rw [Finset.mem_coe, Layout.mem_cell]
    exact ⟨fun ⟨he,_,h⟩ => ⟨he,h⟩, fun ⟨he,h⟩ => ⟨he,he.1,h⟩⟩
  have h := K.actual_half
  simp only [measureReal_def, LinePalm.EventFrame.ν, Measure.restrict_apply O.frame.measurableSet_unitMarks,
    inter_self, O.frame_unit_mass, Measure.restrict_apply (O.frame.measurableSet_kept K.measurable_F), eq] at h
  rwa [ENNReal.toReal_ofReal O.positive_cell.le, ENNReal.toReal_ofReal (integral_nonneg fun _ => Nat.cast_nonneg _)] at h

/-- An ordinary stationary model again, including the original finite cap witness.
No upper bounds on unmarked limit pencils are inferred. -/
def thinned : OrdinaryModel lattice μ where
  layout := O.thinLayout K
  joint := O.joint
  preserving := O.preserving
  lineMove := { O.lineMove with live := O.lineKeep_shift K }
  eventMove := { O.eventMove with live := fun g ω e => O.frame.kept_shift K.F g.1 g.2 (ω,e) }
  m_cov := fun g x i h => O.m_cov g x i h.1
  b_cov := fun g x i h => O.b_cov g x i h.1
  u_cov := fun g x i h => O.u_cov g x i h.1
  slot_cov := fun g x i h => O.slot_cov g x i h.1
  pos_cov := fun g x e h => O.pos_cov g x e h.1
  edge_cov := fun g x e h => O.edge_cov g x e h.1
  M := O.M
  Δ := O.Δ
  gap_pos := O.gap_pos
  bound := fun x i h => O.bound x i h.1
  gap := fun x i hi j hj => O.gap x i hi.1 j hj.1
  simple := fun x => (O.simple x).mono (fun _ h => h.1)
  distinct_sites := fun x => (O.distinct_sites x).mono (fun _ h => h.1)
  types := fun x e he => O.types x e he.1
  meet := fun x e he => O.meet x e he.1
  finite_first n := integrable_card_sub ((O.thinLayout K).measurable_slab n) (O.finite_first n)
    (fun x => O.thin_slab_sub K x n)
  integrable_cell := O.thin_integrable_cell K
  positive_cell := (half_pos O.positive_cell).trans_le (O.thin_half K)
  cap_liftable := O.cap_liftable.mono fun _ hx => hx.of_embedding
    (embeddingOfSubset _ _ (fun _ hi => hi.1)) (embeddingOfSubset _ _ (fun _ he => he.1))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- Ordinary half-open time count, equality on *all* samples including null configurations. -/
theorem window_eq_count_hits (x : Ω) (i : ℕ) (a b : ℝ) :
    intervalCount O.frame.times (O.frame.weights (O.layout.slot x i) K.F) a b (x,i) =
      Measure.count ((O.thinLayout K).hits x i a b) := by
  let S := (O.thinLayout K).hits x i a b
  have hm : MeasurableSet S := Set.to_countable S |>.measurableSet
  change _ = Measure.count S
  rw [← lintegral_indicator_one hm, lintegral_count]
  unfold intervalCount
  apply tsum_congr
  intro e
  have eq : (x,e) ∈ O.frame.kept K.F ∧ (O.layout.pos x e).1 ∈ Ico a b ∧
      i = O.layout.edge x e (O.layout.slot x i) ↔ e ∈ S := by
    constructor
    · rintro ⟨he,ht,hi⟩; exact ⟨he,ht,_,hi⟩
    · rintro ⟨he,ht,s,hi⟩
      have htype : O.layout.slot x i = s := hi ▸ O.types x e he.1 s
      exact ⟨he,ht,htype.symm ▸ hi⟩
  simp only [EventFrame.weights, EventFrame.incident, EventFrame.times, Function.comp_apply, EventFrame.read,
    indicator_apply, mem_inter_iff, mem_preimage, mem_ofPred_eq, Pi.one_apply]
  change (if (O.layout.pos x e).1 ∈ Ico a b then
    (if (x,e) ∈ O.frame.kept K.F ∧ i = O.layout.edge x e (O.layout.slot x i) then 1 else 0) else 0) =
      (if e ∈ S then 1 else 0)
  split_ifs <;> tauto

private theorem real_count (S : Set ℕ) : (Measure.count S).toReal = (S.ncard : ℝ) := by
  by_cases h : S.Finite
  · rw [Measure.count_apply_finite _ h, Set.ncard_eq_toFinset_card _ h, ENNReal.toReal_natCast]
  · rw [Measure.count_apply_eq_top.mpr h, Set.Infinite.ncard h]; simp

/-- One conull set of *ordinary samples*, on which **every** active line in the output has a
common forward/backward rate at least `K.c` for the distinct actual event names in that model. -/
theorem thinned_rates : ∀ᵐ x ∂μ, ∀ i ∈ (O.thinned K).layout.line x, (O.thinned K).layout.HighRate K.c x i := by
  filter_upwards [K.slot_rates] with x hx i hi
  change (O.thinLayout K).HighRate K.c x i
  obtain ⟨hc,hfin,hp,hm⟩ := hx (O.layout.slot x i) i hi
  simp only [← intervalCount_cell, O.window_eq_count_hits K] at hfin hp hm
  exact ⟨fun d => Measure.count_apply_lt_top.mp (lt_top_iff_ne_top.mpr (hfin d)),
    _,hc,by simpa only [real_count] using hp,by simpa only [real_count] using hm⟩

/-- Direct producer, with no inputs besides `O`. The witness `K` gives the exact masks and their
strict observer laws; `O.thinned K` is itself a valid ordinary model. -/
theorem exists_high_rate_model : ∃ K : O.frame.Thinning O.frame.unitMarks,
    (∫ x, ((O.layout.cell x).card : ℝ) ∂μ)/2 ≤ (∫ x, (((O.thinned K).layout.cell x).card : ℝ) ∂μ) ∧
    ∀ᵐ x ∂μ, ∀ i ∈ (O.thinned K).layout.line x, (O.thinned K).layout.HighRate K.c x i := by
  obtain ⟨K⟩ := O.exists_thinning
  exact ⟨K,O.thin_half K,O.thinned_rates K⟩

end OrdinaryModel
end Erdos101.Ordinary29
