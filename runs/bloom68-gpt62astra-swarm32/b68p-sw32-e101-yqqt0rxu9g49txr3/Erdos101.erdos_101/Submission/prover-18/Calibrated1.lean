import Submission.LaneField1

/-! # Restriction of the actual f558 model to a strictly invariant conull Borel domain

`Domain` does not strictify an a.e. group law. Its input is a single Borel set and an
*everywhere*, full-group invariance proof. The restricted space is the literal subtype,
its measure the comap under inclusion, and its action the ambient action on values.
-/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology
namespace E101Calibrated1
open Erdos101.Ordinary29 E101GlobalBands1

variable {Γ Ω : Type*} [AddGroup Γ] [MeasurableSpace Γ] [MeasurableSpace Ω]
  [StandardBorelSpace Ω] [AddAction Γ Ω] {v : Γ →+ Plane} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- No countability hypothesis on `Γ`; `move` is strict, not modulo null sets. -/
structure Domain (O : OrdinaryModel v P) where
  carrier : Set Ω
  borel : MeasurableSet carrier
  full : ∀ᵐ x ∂P, x ∈ carrier
  move : ∀ (t : Γ) (x : Ω), t +ᵥ x ∈ carrier ↔ x ∈ carrier

namespace Domain
variable {O : OrdinaryModel v P} (S : Domain O)

/-- A name for the subtype so that its restricted-action instances are unambiguous. -/
def Space := ↥S.carrier

instance : MeasurableSpace S.Space := inferInstanceAs (MeasurableSpace S.carrier)
instance : StandardBorelSpace S.Space := S.borel.standardBorel
instance [TopologicalSpace Ω] : TopologicalSpace S.Space := inferInstanceAs (TopologicalSpace S.carrier)
instance [TopologicalSpace Ω] [BorelSpace Ω] : BorelSpace S.Space := inferInstanceAs (BorelSpace S.carrier)

def proj (x : S.Space) : Ω := x.1

theorem embedding : MeasurableEmbedding S.proj := MeasurableEmbedding.subtype_coe S.borel

def law : Measure S.Space := P.comap S.proj

theorem proj_preserving : MeasurePreserving S.proj S.law P where
  measurable := S.embedding.measurable
  map_eq := (map_comap_subtype_coe S.borel P).trans (Measure.restrict_eq_self_of_ae_mem S.full)

instance : IsProbabilityMeasure S.law := (Measure.isProbabilityMeasure_map_iff
  (μ := S.law) S.embedding.measurable.aemeasurable).mp (by rw [S.proj_preserving.map_eq]; infer_instance)

/-- No measurability requirement on the predicate, in *either* direction. -/
theorem ae_proj_iff {q : Ω → Prop} : (∀ᵐ x ∂S.law, q (S.proj x)) ↔ ∀ᵐ x ∂P, q x := by
  simpa only [S.proj_preserving.map_eq] using (S.embedding.ae_map_iff (μ := S.law) (p := q)).symm

theorem ae_proj {q : Ω → Prop} (h : ∀ᵐ x ∂P, q x) : ∀ᵐ x ∂S.law, q (S.proj x) := S.ae_proj_iff.mpr h

theorem frequently_proj_iff {q : Ω → Prop} : (∃ᵐ x ∂S.law, q (S.proj x)) ↔ ∃ᵐ x ∂P, q x :=
  not_congr (S.ae_proj_iff (q := fun x => ¬q x))

instance : AddAction Γ S.Space where
  vadd t x := ⟨t +ᵥ x.1, (S.move t x.1).2 x.2⟩
  zero_vadd x := Subtype.ext (zero_vadd Γ x.1)
  add_vadd g h x := Subtype.ext (add_vadd g h x.1)

@[simp] theorem proj_vadd (t : Γ) (x : S.Space) : S.proj (t +ᵥ x) = t +ᵥ S.proj x := rfl

theorem joint_proj : Measurable (fun z : Γ × S.Space => (z.1, S.proj z.2)) :=
  measurable_fst.prodMk (S.embedding.measurable.comp measurable_snd)

theorem joint : Measurable (fun z : Γ × S.Space => z.1 +ᵥ z.2) :=
  (O.joint.comp S.joint_proj).subtype_mk

instance : MeasurableVAdd₂ Γ S.Space := ⟨S.joint⟩

theorem preserving (t : Γ) : MeasurePreserving (fun x : S.Space => t +ᵥ x) S.law S.law := by
  have hm := measurable_const_vadd (α := S.Space) t
  refine ⟨hm, S.embedding.map_injective ?_⟩
  rw [Measure.map_map S.embedding.measurable hm, S.proj_preserving.map_eq]
  exact ((O.preserving t).comp S.proj_preserving).map_eq

instance : VAddInvariantMeasure Γ S.Space S.law where
  measure_preimage_vadd t _ hs := (S.preserving t).measure_preimage hs.nullMeasurableSet

/-- Lift a measurable subtype test to an ambient measurable set. For *each* `t`
separately reflect its a.e. invariance, then apply full-action ergodicity downstairs. -/
instance ergodic [ErgodicVAdd Γ Ω P] : ErgodicVAdd Γ S.Space S.law where
  aeconst_of_forall_preimage_vadd_ae_eq := by
    intro s hs hinv
    obtain ⟨a, ha, rfl⟩ := hs
    apply (S.proj_preserving.aeconst_preimage ha.nullMeasurableSet).mpr
    exact ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Γ) ha fun t =>
      (S.ae_proj_iff (q := fun x => ((t +ᵥ x) ∈ a) = (x ∈ a))).mp (hinv t)

/-- All raw reads (including inactive names) are the original reads. -/
def layout : Layout S.Space where
  line x := O.layout.line (S.proj x)
  event x := O.layout.event (S.proj x)
  m x := O.layout.m (S.proj x)
  b x := O.layout.b (S.proj x)
  u x := O.layout.u (S.proj x)
  slot x := O.layout.slot (S.proj x)
  pos x := O.layout.pos (S.proj x)
  edge x := O.layout.edge (S.proj x)
  hline i := S.embedding.measurable (O.layout.hline i)
  hevent e := S.embedding.measurable (O.layout.hevent e)
  hm i := (O.layout.hm i).comp S.embedding.measurable
  hb i := (O.layout.hb i).comp S.embedding.measurable
  hu i := (O.layout.hu i).comp S.embedding.measurable
  hslot i := (O.layout.hslot i).comp S.embedding.measurable
  hpos e := (O.layout.hpos e).comp S.embedding.measurable
  hedge e j := (O.layout.hedge e j).comp S.embedding.measurable
  live x := O.layout.live (S.proj x)
  finiteLines x := O.layout.finiteLines (S.proj x)
  finiteEvents x := O.layout.finiteEvents (S.proj x)

/-- Restrict a literal total old-to-new name permutation, not just its action on live names. -/
def nameMove {L : Ω → Set ℕ} (N : NameMove (Γ := Γ) L) : NameMove (Γ := Γ) (L ∘ S.proj) where
  perm t x := N.perm t (S.proj x)
  joint i := (N.joint i).comp S.joint_proj
  zero x := N.zero (S.proj x)
  add g h x := N.add g h (S.proj x)
  live t x := N.live t (S.proj x)

/-- Every finite roster, crossing, positivity and liftability field is for the original
sample at the projection; no resampling, reindexing or conditional normalization. -/
def model : OrdinaryModel v S.law where
  layout := S.layout
  joint := S.joint
  preserving := S.preserving
  lineMove := S.nameMove O.lineMove
  eventMove := S.nameMove O.eventMove
  m_cov t x := O.m_cov t (S.proj x)
  b_cov t x := O.b_cov t (S.proj x)
  u_cov t x := O.u_cov t (S.proj x)
  slot_cov t x := O.slot_cov t (S.proj x)
  pos_cov t x := O.pos_cov t (S.proj x)
  edge_cov t x := O.edge_cov t (S.proj x)
  M := O.M
  Δ := O.Δ
  gap_pos := O.gap_pos
  bound x := O.bound (S.proj x)
  gap x := O.gap (S.proj x)
  simple x := O.simple (S.proj x)
  distinct_sites x := O.distinct_sites (S.proj x)
  types x := O.types (S.proj x)
  meet x := O.meet (S.proj x)
  finite_first n := S.proj_preserving.integrable_comp_of_integrable (O.finite_first n)
  integrable_cell := S.proj_preserving.integrable_comp_of_integrable O.integrable_cell
  positive_cell := by
    change 0 < ∫ x, ((O.layout.cell (S.proj x)).card : ℝ) ∂S.law
    rw [S.proj_preserving.integral_comp S.embedding (fun x => ((O.layout.cell x).card : ℝ))]
    exact O.positive_cell
  cap_liftable := S.ae_proj O.cap_liftable

@[simp] theorem line_eq (x : S.Space) : S.model.layout.line x = O.layout.line (S.proj x) := rfl
@[simp] theorem event_eq (x : S.Space) : S.model.layout.event x = O.layout.event (S.proj x) := rfl
@[simp] theorem m_eq (x : S.Space) : S.model.layout.m x = O.layout.m (S.proj x) := rfl
@[simp] theorem b_eq (x : S.Space) : S.model.layout.b x = O.layout.b (S.proj x) := rfl
@[simp] theorem u_eq (x : S.Space) : S.model.layout.u x = O.layout.u (S.proj x) := rfl
@[simp] theorem slot_eq (x : S.Space) : S.model.layout.slot x = O.layout.slot (S.proj x) := rfl
@[simp] theorem pos_eq (x : S.Space) : S.model.layout.pos x = O.layout.pos (S.proj x) := rfl
@[simp] theorem edge_eq (x : S.Space) : S.model.layout.edge x = O.layout.edge (S.proj x) := rfl
@[simp] theorem M_eq : S.model.M = O.M := rfl
@[simp] theorem gap_eq : S.model.Δ = O.Δ := rfl

@[simp] theorem sample_eq (x : S.Space) : S.model.layout.sample x = O.layout.sample (S.proj x) := rfl
@[simp] theorem slab_eq (x : S.Space) (R : ℝ) : S.model.layout.slab x R = O.layout.slab (S.proj x) R := rfl
@[simp] theorem box_eq (x : S.Space) (R : ℝ) : S.model.layout.box x R = O.layout.box (S.proj x) R := rfl
@[simp] theorem cell_eq (x : S.Space) : S.model.layout.cell x = O.layout.cell (S.proj x) := rfl

@[simp] theorem linePerm_eq (t : Γ) (x : S.Space) : S.model.lineMove.perm t x = O.lineMove.perm t (S.proj x) := rfl
@[simp] theorem eventPerm_eq (t : Γ) (x : S.Space) : S.model.eventMove.perm t x = O.eventMove.perm t (S.proj x) := rfl

theorem integral_cell_eq : (∫ x, ((S.model.layout.cell x).card : ℝ) ∂S.law) =
    ∫ y, ((O.layout.cell y).card : ℝ) ∂P :=
  S.proj_preserving.integral_comp S.embedding (fun y => ((O.layout.cell y).card : ℝ))

/-- Every (even non-Borel) event downstairs retains its measure under preimage. -/
theorem measure_preimage (A : Set Ω) : S.law (S.proj ⁻¹' A) = P A :=
  S.proj_preserving.measure_preimage_emb S.embedding A

/-- Same bounded frame: do not choose a new basis or change the reader on exceptional points. -/
def frame {k : ℕ} (F : BoundedFrame3.Frame O.layout P k) : BoundedFrame3.Frame S.model.layout S.law k where
  rows x := F.rows (S.proj x)
  read z := F.read (S.proj z.1, z.2)
  rows_meas := F.rows_meas.comp S.embedding.measurable
  read_meas := F.read_meas.comp ((S.embedding.measurable.comp measurable_fst).prodMk measurable_snd)
  good := (S.ae_proj F.good).mono fun _ h => ⟨h.columns, h.solve, h.unique⟩

@[simp] theorem rows_eq {k : ℕ} (F : BoundedFrame3.Frame O.layout P k) (x : S.Space) :
    (S.frame F).rows x = F.rows (S.proj x) := rfl
@[simp] theorem read_eq {k : ℕ} (F : BoundedFrame3.Frame O.layout P k) (x : S.Space) (w : ℕ → ℝ) :
    (S.frame F).read (x,w) = F.read (S.proj x,w) := rfl

end Domain

/-- Strict covariance is required only on genuine names. A separate a.e. covariance
hypothesis for each shift cannot be dropped into the proof of `exists_calibrated`. -/
def RowsCov (O : OrdinaryModel v P) {k : ℕ} (g : Ω → ℕ → Fin k → ℝ) : Prop :=
  ∀ t x i, i ∈ O.layout.line x → g (t +ᵥ x) (O.lineMove.perm t x i) = g x i

/-- Boundedness of all genuine coordinates; dummy values play no role. -/
def liveUnit (L : Layout Ω) {k : ℕ} (g : Ω → ℕ → Fin k → ℝ) : Set Ω :=
  {x | ∀ i ∈ L.line x, ∀ j, |g x i j| ≤ 1}

omit [StandardBorelSpace Ω] in
theorem measurableSet_liveUnit (L : Layout Ω) {k : ℕ} {g : Ω → ℕ → Fin k → ℝ} (hg : Measurable g) :
    MeasurableSet (liveUnit L g) := by
  have h : liveUnit L g = ⋂ i, {x | i ∈ L.line x}ᶜ ∪ ⋂ j, {x | |g x i j| ≤ 1} := by
    ext x; simp [liveUnit, or_iff_not_imp_left]
  rw [h]
  exact MeasurableSet.iInter fun i => (L.hline i).compl.union <| MeasurableSet.iInter fun j =>
    measurableSet_le (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg)).abs) measurable_const

theorem liveUnit_move (O : OrdinaryModel v P) {k : ℕ} {g : Ω → ℕ → Fin k → ℝ} (hc : RowsCov O g)
    (t : Γ) (x : Ω) : t +ᵥ x ∈ liveUnit O.layout g ↔ x ∈ liveUnit O.layout g := by
  constructor
  · intro h i hi j
    simpa only [hc t x i hi] using h (O.lineMove.perm t x i) ((O.lineMove.live t x i).mpr hi) j
  · intro h n hn
    obtain ⟨i,rfl⟩ := (O.lineMove.perm t x).surjective n
    have hi := (O.lineMove.live t x i).mp hn
    rw [hc t x i hi]; exact h i hi

/-- A palette and domain produced together: the carrier is *exactly* the joint test,
and the original strict row transport holds for the actual restricted frame. -/
structure Controller {O : OrdinaryModel v P} {k : ℕ} (F : BoundedFrame3.Frame O.layout P k)
    (p : Palette) (S : Domain O) : Prop where
  carrier_eq : S.carrier = accepts O.layout p ∩ liveUnit O.layout F.rows
  rows_cov : RowsCov S.model (S.frame F).rows

namespace Controller
open E101LaneField1
variable {O : OrdinaryModel v P} {k : ℕ} {F : BoundedFrame3.Frame O.layout P k}
  {p : Palette} {S : Domain O} (C : Controller F p S)
include C

theorem slopes (x : S.Space) : x ∈ accepts S.model.layout p :=
  (show S.proj x ∈ accepts O.layout p ∩ liveUnit O.layout F.rows from C.carrier_eq ▸ x.2).1

theorem coords (x : S.Space) : ∀ i ∈ S.model.layout.line x, ∀ j, |(S.frame F).rows x i j| ≤ 1 :=
  (show S.proj x ∈ accepts O.layout p ∩ liveUnit O.layout F.rows from C.carrier_eq ▸ x.2).2

/-- Separation now applies even when the two named lines come from different samples. -/
theorem separated {x y : S.Space} {i n : ℕ} (hi : i ∈ S.model.layout.line x) (hn : n ∈ S.model.layout.line y)
    (hs : S.model.layout.slot x i < S.model.layout.slot y n) : S.model.layout.m x i < S.model.layout.m y n :=
  p.separated hs (C.slopes x i hi) (C.slopes y n hn)

/-- No clipping of genuine tags, now everywhere rather than a.e. -/
theorem view_exact (x : S.Space) (i : ℕ) (hi : i ∈ S.model.layout.line x) :
    forget (view S.model.layout p (S.frame F).rows (S.model.layout.slot x i) x i) =
      (S.model.layout.m x i, (S.frame F).rows x i) :=
  E101LaneField1.view_exact (C.slopes x) (C.coords x) i hi

/-- Fixed-slot tag function, with strict equality on genuine names under every shift. -/
theorem view_cov (s : Fin 4) (t : Γ) (x : S.Space) (i : ℕ) (hi : i ∈ S.model.layout.line x) :
    view S.model.layout p (S.frame F).rows s (t +ᵥ x) (S.model.lineMove.perm t x i) =
      view S.model.layout p (S.frame F).rows s x i := by
  simp only [view, S.model.m_cov t x i hi, C.rows_cov t x i hi]

/-- Literal compact-record consumer on the actual finite intercept slab. -/
theorem read_plug_eq {d : ℝ} {R : S.Space → ℝ} {w : S.Space → ℕ → Velocity d}
    {x : S.Space} (hr : 0 < R x) (i : ℕ) (hi : i ∈ S.model.layout.slab x (R x)) :
    readPlug (plug S.model.layout p (S.frame F).rows R w (S.model.layout.slot x i) x i) =
      (((S.model.layout.m x i,(S.frame F).rows x i), S.model.layout.b x i/R x),
        (((w x i).1 : ℝ), ((w x i).2 : ℝ))) :=
  E101LaneField1.read_plug_eq (C.slopes x) (C.coords x) hr i hi

end Controller

/-- On the same full group, keep the exact physical model and frame on a conull
standard Borel subtype. Only the two pointwise tests defining the carrier are
strictified; neither `Frame.good` nor `CapLift` is intersected over the group. -/
theorem exists_calibrated (O : OrdinaryModel v P) [ErgodicVAdd Γ Ω P] {k : ℕ}
    (F : BoundedFrame3.Frame O.layout P k) (hc : RowsCov O F.rows) :
    ∃ (p : Palette) (S : Domain O), Controller F p S := by
  obtain ⟨p, hp⟩ := exists_common_palette O
  let S : Domain O := {
    carrier := accepts O.layout p ∩ liveUnit O.layout F.rows
    borel := (measurableSet_accepts O.layout p).inter (measurableSet_liveUnit O.layout F.rows_meas)
    full := hp.and (F.good.mono fun _ h i hi j => (h.columns j).1 i hi)
    move := fun t x => and_congr (accepts_move O p t x) (liveUnit_move O hc t x) }
  exact ⟨p, S, rfl, fun t x => hc t (S.proj x)⟩

end E101Calibrated1
