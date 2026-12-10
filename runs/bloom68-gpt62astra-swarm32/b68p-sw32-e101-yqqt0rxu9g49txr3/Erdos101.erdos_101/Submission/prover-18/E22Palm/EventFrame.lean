import Submission.E22Palm.Counts

/-!
# Two actual enumerations in the same observer

The event and line names need only obey the geometric laws on their active loci. A change of
observer permutes the names; in particular the four parents are read from the *one* event record.
The transversal comparison below is on active events, not on four independent flag measures.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Erdos101.LinePalm

variable {X : Type*} [MeasurableSpace X] {ξ : Measure X} {U : Observers X ξ}

/-- A Borel, strictly invariant set of real (as opposed to dummy) names. -/
structure Locus (U : Observers X ξ) where
  carrier : Set X
  meas : MeasurableSet carrier
  cov (n k : ℤ) (x : X) : U.shift n k x ∈ carrier ↔ x ∈ carrier

namespace Locus
variable (D : Locus U)

abbrev law : Measure D.carrier := ξ.comap Subtype.val

theorem coe_preserving : MeasurePreserving ((↑) : D.carrier → X) D.law (ξ.restrict D.carrier) :=
  ⟨measurable_subtype_coe, map_comap_subtype_coe D.meas _⟩

/-- The actual action restricted to the active state space. -/
def obs : Observers D.carrier D.law where
  shift n k x := ⟨U.shift n k x, (D.cov n k x).mpr x.property⟩
  zero x := Subtype.ext (U.zero x)
  add t k u j x := Subtype.ext (U.add t k u j x)
  preserving n k := by
    let f : D.carrier → D.carrier := fun x => ⟨U.shift n k x, (D.cov n k x).mpr x.property⟩
    have hf : Measurable f := ((U.preserving n k).measurable.comp measurable_subtype_coe).subtype_mk
    have hinv : U.shift n k ⁻¹' D.carrier = D.carrier := Set.ext (D.cov n k)
    have hm := (U.preserving n k).restrict_preimage D.meas
    rw [hinv] at hm
    refine ⟨hf, (MeasurableEmbedding.subtype_coe D.meas).map_injective ?_⟩
    change (D.law.map f).map Subtype.val = D.law.map Subtype.val
    rw [Measure.map_map measurable_subtype_coe hf, D.coe_preserving.map_eq]
    exact (hm.comp D.coe_preserving).map_eq

/-- Comparing two anchors only on the active observations. `S` itself need only be vertically
invariant. Neither a height covariance nor a choice of dummy height off `D` is required. -/
theorem change_strip_mass {b y : X → ℝ} (hb : Measurable b) (hy : Measurable y)
    (hvb : ∀ k x, x ∈ D.carrier → b (U.shift 0 k x) = b x-k)
    (hvy : ∀ k x, x ∈ D.carrier → y (U.shift 0 k x) = y x-k)
    {S : Set X} (hS : MeasurableSet S) (hSD : S ⊆ D.carrier)
    (hSv : ∀ k x, x ∈ D.carrier → (U.shift 0 k x ∈ S ↔ x ∈ S)) :
    ξ (S ∩ strip b) = ξ (S ∩ strip y) := by
  classical
  let v := (Subtype.val : D.carrier → X)
  have hf (k : ℤ) (x : D.carrier) : (v ⁻¹' S).indicator (1 : D.carrier → ℝ≥0∞)
      (D.obs.shift 0 k x) = (v ⁻¹' S).indicator 1 x := by
    simp only [indicator_apply, mem_preimage, Pi.one_apply, v, obs, hSv k x x.property]
  have H := D.obs.change_strip (hb.comp measurable_subtype_coe) (hy.comp measurable_subtype_coe)
    (fun k x => hvb k x x.property) (fun k x => hvy k x x.property) _ hf
  have eq (g : X → ℝ) :
      ∫⁻ x in strip (g ∘ v), (v ⁻¹' S).indicator (1 : D.carrier → ℝ≥0∞) x ∂D.law =
        ξ (S ∩ strip g) := by
    rw [lintegral_indicator_one (measurable_subtype_coe hS),
      Measure.restrict_apply (measurable_subtype_coe hS), comap_subtype_coe_apply D.meas]
    congr 1
    ext x
    exact ⟨fun ⟨z,hz,he⟩ => he ▸ hz, fun hx => ⟨⟨x,hSD hx.1⟩,hx,rfl⟩⟩
  exact (eq b).symm.trans (H.trans (eq y))

end Locus

variable {Ω I J : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace J]
    [Countable I] [Countable J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    {μ : Measure Ω} [SFinite μ] (A : Observers Ω μ) (Q : Roster A I) (P : Roster A J)

/-- Raw data, with *no* supplied count, Palm law, moment transport, or core. Total reads are
measurable; every geometric law and slot-reindexing requirement is confined to active names. -/
structure EventFrame where
  lines : Locus (labelled A Q)
  events : Locus (labelled A P)
  m : Ω × I → ℝ
  b : Ω × I → ℝ
  t : Ω × J → ℝ
  y : Ω × J → ℝ
  edge : Fin 4 → Ω × J → I
  m_meas : Measurable m
  b_meas : Measurable b
  t_meas : Measurable t
  y_meas : Measurable y
  edge_meas (s) : Measurable (edge s)
  slope (n k l) : l ∈ lines.carrier → m ((labelled A Q).shift n k l) = m l
  intercept (n k l) : l ∈ lines.carrier → b ((labelled A Q).shift n k l) = b l+n*m l-k
  time (n k z) : z ∈ events.carrier → t ((labelled A P).shift n k z) = t z-n
  ordinate (n k z) : z ∈ events.carrier → y ((labelled A P).shift n k z) = y z-k
  parent_active (s z) : z ∈ events.carrier → (z.1,edge s z) ∈ lines.carrier
  slot (s n k z) : z ∈ events.carrier →
    edge s ((labelled A P).shift n k z) = Q.perm n k z.1 (edge s z)

namespace EventFrame
variable {A Q P} (D : EventFrame A Q P)

abbrev parent (s : Fin 4) (z : Ω × J) : Ω × I := (z.1, D.edge s z)

theorem measurable_parent (s) : Measurable (D.parent s) := measurable_fst.prodMk (D.edge_meas s)

theorem parent_shift (s n k z) (hz : z ∈ D.events.carrier) :
    D.parent s ((labelled A P).shift n k z) = (labelled A Q).shift n k (D.parent s z) :=
  Prod.ext rfl (D.slot s n k z hz)

/-- The integer observer centering both coordinates of this event, including its name. -/
def center (z : Ω × J) : Ω × J := (labelled A P).shift ⌊D.t z⌋ ⌊D.y z⌋ z

theorem measurable_center : Measurable D.center := by
  let V := labelled A P
  have h : Measurable (fun p : ℤ × (Ω × J) => V.shift p.1 ⌊D.y p.2⌋ p.2) :=
    measurable_from_prod_countable_right fun n => V.measurable_variable_shift n D.y_meas.floor
  exact h.comp (D.t_meas.floor.prodMk measurable_id)

theorem center_shift (n k z) (hz : z ∈ D.events.carrier) :
    D.center ((labelled A P).shift n k z) = D.center z := by
  simp only [center, D.time n k z hz, D.ordinate n k z hz, Int.floor_sub_intCast,
    Observers.add, sub_add_cancel]

/-- Genuine unit-cell marks and the unnormalized event-root law. -/
def unitMarks : Set (Ω × J) := D.events.carrier ∩ (strip D.t ∩ strip D.y)
def ν : Measure (Ω × J) := (μ.prod Measure.count).restrict D.unitMarks

theorem measurableSet_unitMarks : MeasurableSet D.unitMarks :=
  D.events.meas.inter ((measurableSet_strip D.t_meas).inter (measurableSet_strip D.y_meas))

theorem center_on_unit {z} (hz : z ∈ D.unitMarks) : D.center z = z := by
  simp only [center, mem_strip.mp hz.2.1, mem_strip.mp hz.2.2, Observers.zero]

theorem center_mem_unit {z} (hz : z ∈ D.events.carrier) : D.center z ∈ D.unitMarks := by
  refine ⟨(D.events.cov ..).mpr hz, ?_, ?_⟩ <;>
    simp only [mem_strip, center, D.time _ _ _ hz, D.ordinate _ _ _ hz, Int.floor_sub_intCast, sub_self]

/-- Extend an arbitrary event-root test to one test on complete actual events. -/
def kept (F : Set (Ω × J)) : Set (Ω × J) := D.events.carrier ∩ D.center ⁻¹' F

theorem measurableSet_kept {F} (hF : MeasurableSet F) : MeasurableSet (D.kept F) :=
  D.events.meas.inter (D.measurable_center hF)

theorem kept_shift (F) (n k z) : (labelled A P).shift n k z ∈ D.kept F ↔ z ∈ D.kept F := by
  by_cases hz : z ∈ D.events.carrier
  · simp only [kept, mem_inter_iff, mem_preimage, D.events.cov, D.center_shift n k z hz]
  · simp only [kept, mem_inter_iff, D.events.cov, hz, false_and]

/-- Projection to the vertically rooted parent of this slot. -/
def proj (s : Fin 4) (z : Ω × J) : Ω × I := (labelled A Q).wrap D.b (D.parent s z)

theorem measurable_proj (s) : Measurable (D.proj s) :=
  ((labelled A Q).measurable_wrap D.b_meas).comp (D.measurable_parent s)

theorem vert_b (k l) (hl : l ∈ D.lines.carrier) : b D ((labelled A Q).shift 0 k l) = D.b l-k := by
  simpa only [Int.cast_zero, zero_mul, add_zero] using D.intercept 0 k l hl

theorem wrap_vert (k l) (hl : l ∈ D.lines.carrier) :
    (labelled A Q).wrap D.b ((labelled A Q).shift 0 k l) = (labelled A Q).wrap D.b l := by
  simp only [Observers.wrap, D.vert_b k l hl, Int.floor_sub_intCast, Observers.add,
    zero_add, sub_add_cancel]

theorem proj_vert (s k z) (hz : z ∈ D.events.carrier) :
    D.proj s ((labelled A P).shift 0 k z) = D.proj s z := by
  rw [proj, D.parent_shift s 0 k z hz, D.wrap_vert k _ (D.parent_active s z hz)]; rfl

/-- The active global mask is exactly `wrap⁻¹' B` on the real line roster, false on dummies. -/
def fill (B : Set (Ω × I)) : Set (Ω × I) := D.lines.carrier ∩ (labelled A Q).wrap D.b ⁻¹' B

theorem measurableSet_fill {B} (hB : MeasurableSet B) : MeasurableSet (D.fill B) :=
  D.lines.meas.inter ((labelled A Q).measurable_wrap D.b_meas hB)

theorem fill_vert (B) (k l) : (labelled A Q).shift 0 k l ∈ D.fill B ↔ l ∈ D.fill B := by
  by_cases hl : l ∈ D.lines.carrier
  · simp only [fill, mem_inter_iff, mem_preimage, D.lines.cov, D.wrap_vert k l hl]
  · simp only [fill, mem_inter_iff, D.lines.cov, hl, false_and]

/-- Active line-root law in `[0,1)` at observer time zero. -/
def ρ : Measure (Ω × I) := ((μ.prod Measure.count).restrict D.lines.carrier).restrict (strip D.b)

/-- The active time-cell test charged to the wrapped parent in `B`. -/
def charge (s : Fin 4) (F : Set (Ω × J)) (B : Set (Ω × I)) : Set (Ω × J) :=
  D.kept F ∩ (strip D.t ∩ D.proj s ⁻¹' B)

theorem measurableSet_charge (s) {F B} (hF : MeasurableSet F) (hB : MeasurableSet B) :
    MeasurableSet (D.charge s F B) :=
  (D.measurableSet_kept hF).inter ((measurableSet_strip D.t_meas).inter (D.measurable_proj s hB))

/-- Exact charged mass in the parent-intercept transversal = mass in the event-height
transversal. Crucially `F`, `B` are arbitrary Borel tests; they need not have positive mass. -/
theorem change_parent_strip (s) {F B} (hF : MeasurableSet F) (hB : MeasurableSet B) :
    (μ.prod Measure.count) (D.charge s F B ∩ strip (D.b ∘ D.parent s)) =
      D.ν (F ∩ D.proj s ⁻¹' B) := by
  have hb (k z) (hz : z ∈ D.events.carrier) :
      (D.b ∘ D.parent s) ((labelled A P).shift 0 k z) = D.b (D.parent s z)-k := by
    rw [Function.comp_apply, D.parent_shift s 0 k z hz, D.vert_b _ _ (D.parent_active s z hz)]
  have hv (k z) (hz : z ∈ D.events.carrier) :
      (labelled A P).shift 0 k z ∈ D.charge s F B ↔ z ∈ D.charge s F B := by
    simp only [charge, mem_inter_iff, D.kept_shift, strip, mem_preimage, D.time 0 k z hz,
      Int.cast_zero, sub_zero, D.proj_vert s k z hz]
  rw [D.events.change_strip_mass (D.b_meas.comp (D.measurable_parent s)) D.y_meas hb
      (D.ordinate 0) (D.measurableSet_charge s hF hB) (fun _ h => h.1.1) hv,
    ν, Measure.restrict_apply (hF.inter (D.measurable_proj s hB))]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨⟨ha,hf⟩,ht,hp⟩,hy⟩
    have hu : z ∈ D.unitMarks := ⟨ha,ht,hy⟩
    exact ⟨⟨D.center_on_unit hu ▸ (show D.center z ∈ F from hf),hp⟩,hu⟩
  · rintro ⟨⟨hf,hp⟩,hu⟩
    exact ⟨⟨⟨hu.1,by simpa only [mem_preimage, D.center_on_unit hu] using hf⟩,hu.2.1,hp⟩,hu.2.2⟩

end EventFrame
end Erdos101.LinePalm
