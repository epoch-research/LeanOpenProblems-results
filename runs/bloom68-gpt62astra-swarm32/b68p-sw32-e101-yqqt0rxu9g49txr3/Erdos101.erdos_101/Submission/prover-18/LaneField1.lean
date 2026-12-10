import Submission.GlobalBands1
import Submission.BoundedFrame3

/-! # Compact lane types and complete unary marks from the actual bounded frame

There is one common measurable descriptor `Atom k` and four compact, uniformly
transverse lane domains. The same clipped type/offset/velocity record can thus be
used for the empirical laws, all-pair crossing map and projective test functions.
Hidden infinite labels are never used as coordinates; no injectivity of the type
map on the underlying line roster is intended.
-/
noncomputable section
open MeasureTheory Function Filter Set TopologicalSpace
open scoped Topology
namespace E101LaneField1
open Erdos101.Ordinary29 E101GlobalBands1

abbrev Box (d : ℝ) := Set.Icc (-d) d
abbrev Atom (k : ℕ) := ℝ × (Fin k → ℝ)
abbrev Tag (p : Palette) (k : ℕ) (s : Fin 4) := ↥(p.band s) × (Fin k → Box 1)
abbrev Velocity (d : ℝ) := Box d × Box d
abbrev Plug (p : Palette) (k : ℕ) (d : ℝ) (s : Fin 4) := (Tag p k s × Box 1) × Velocity d

/-- Projection of a compact lane mark to the common type. It does not retain
separately tagged dummy IDs; the disjoint intervals already separate the lanes. -/
def forget {p : Palette} {k s} (a : Tag p k s) : Atom k := (a.1, fun i => a.2 i)

theorem forget_injective {p : Palette} {k s} : Injective (forget (p := p) (k := k) (s := s)) := by
  intro a b h
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst h)
  · funext i; exact Subtype.ext (congrFun (congrArg Prod.snd h) i)

@[fun_prop] theorem continuous_forget {p : Palette} {k s} : Continuous (forget (p := p) (k := k) (s := s)) := by
  exact (continuous_subtype_val.comp continuous_fst).prodMk <| continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)

theorem forget_separated {p : Palette} {k : ℕ} {r s : Fin 4} (hr : r < s)
    (x : Tag p k r) (y : Tag p k s) : (forget x).1 < (forget y).1 := p.separated hr x.1.property y.1.property

theorem disjoint_tags {p : Palette} {k : ℕ} {r s : Fin 4} (hr : r ≠ s) :
    Disjoint (range (forget (p := p) (k := k) (s := r))) (range (forget (p := p) (k := k) (s := s))) := by
  apply Set.disjoint_left.mpr; rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
  have he := congrArg Prod.fst hb
  rcases lt_or_gt_of_ne hr with h|h
  · exact (forget_separated h a b).ne he.symm
  · exact (forget_separated h b a).ne he

theorem closed_tags {p : Palette} {k : ℕ} {r : Fin 4} :
    IsClosed (range (forget (p := p) (k := k) (s := r))) :=
  (isCompact_range continuous_forget).isClosed

private theorem unit_le : -(1:ℝ) ≤ 1 := by norm_num

def enc (p : Palette) {k : ℕ} (j : Fin 4) (m : ℝ) (g : Fin k → ℝ) : Tag p k j :=
  (projIcc _ _ (p.lower_le_upper j) m, fun i => projIcc _ _ unit_le (g i))

@[fun_prop] theorem continuous_enc (p : Palette) (k : ℕ) (j : Fin 4) :
    Continuous (fun z : Atom k => enc p j z.1 z.2) :=
  (continuous_projIcc.comp continuous_fst).prodMk <| continuous_pi fun i =>
    continuous_projIcc.comp ((continuous_apply i).comp continuous_snd)

theorem forget_enc (p : Palette) {k : ℕ} {j : Fin 4} {m : ℝ} {g : Fin k → ℝ}
    (hm : m ∈ p.band j) (hg : ∀ i, |g i| ≤ 1) : forget (enc p j m g) = (m,g) := by
  apply Prod.ext
  · exact congrArg Subtype.val (projIcc_of_mem (p.lower_le_upper _) hm)
  · funext i; exact congrArg Subtype.val (projIcc_of_mem unit_le (abs_le.mp (hg i)))

def offset (r b : ℝ) : Box 1 := projIcc _ _ unit_le (b/r)

theorem offset_eq {r b : ℝ} (hr : 0 < r) (hb : |b| ≤ r) : ((offset r b : Box 1) : ℝ) = b/r := by
  apply congrArg Subtype.val (projIcc_of_mem unit_le ?_)
  apply abs_le.mp
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]; exact hb

variable {Ω : Type*} [MeasurableSpace Ω]

def view (L : Layout Ω) (p : Palette) {k : ℕ} (g : Ω → ℕ → Fin k → ℝ)
    (j : Fin 4) (x : Ω) (i : ℕ) : Tag p k j := enc p j (L.m x i) (g x i)

theorem measurable_view (L : Layout Ω) (p : Palette) {k : ℕ} (g : Ω → ℕ → Fin k → ℝ)
    (hg : Measurable g) (j : Fin 4) (i : ℕ) : Measurable (fun x => view L p g j x i) :=
  (continuous_enc p k j).measurable.comp ((L.hm i).prodMk ((measurable_pi_apply i).comp hg))

/-- At genuine names on the calibrated base, compact clipping changes no coordinate. -/
theorem view_exact {L : Layout Ω} {p : Palette} {k} {g : Ω → ℕ → Fin k → ℝ} {x : Ω}
    (hpal : x ∈ accepts L p) (hb : ∀ i ∈ L.line x, ∀ j, |g x i j| ≤ 1) (i : ℕ) (hi : i ∈ L.line x) :
    forget (view L p g (L.slot x i) x i) = (L.m x i, g x i) :=
  forget_enc p (hpal _ hi) (hb _ hi)

theorem view_exact_frame {L : Layout Ω} {p : Palette} {k} {P : Measure Ω} (F : BoundedFrame3.Frame L P k)
    (hpal : ∀ᵐ x ∂P, x ∈ accepts L p) : ∀ᵐ x ∂P, ∀ i ∈ L.line x,
    forget (view L p F.rows (L.slot x i) x i) = (L.m x i,F.rows x i) := by
  filter_upwards [hpal,F.good] with x hp hgood i hi
  exact view_exact hp (fun i hi j => (hgood.columns j).1 i hi) _ hi

/-- Put the exact three source readouts into ONE compact parameter space for freezing. -/
def plug (L : Layout Ω) (p : Palette) {k d} (g : Ω → ℕ → Fin k → ℝ) (R : Ω → ℝ)
    (w : Ω → ℕ → Velocity d) (j : Fin 4) (x : Ω) (i : ℕ) : Plug p k d j :=
  ((view L p g j x i,offset (R x) (L.b x i)), w x i)

theorem measurable_plug (L : Layout Ω) (p : Palette) {k d} (g : Ω → ℕ → Fin k → ℝ) (hg : Measurable g)
    (R : Ω → ℝ) (hR : Measurable R) (w : Ω → ℕ → Velocity d) (hw : Measurable w) (j : Fin 4) (i : ℕ) :
    Measurable (fun x => plug L p g R w j x i) :=
  ((measurable_view L p g hg j i).prodMk (continuous_projIcc.measurable.comp ((L.hb i).div hR))).prodMk
    ((measurable_pi_apply i).comp hw)

/-- Exact f415/f568 continuous coordinates on all compact records `Z_j`. No
continuity in source layout, source selection, or label reindexing is claimed. -/
def readPlug {p : Palette} {k d j} (z : Plug p k d j) : (Atom k × ℝ) × (ℝ × ℝ) :=
  ((forget z.1.1,z.1.2), (z.2.1,z.2.2))

@[fun_prop] theorem continuous_readPlug {p : Palette} {k d j} :
    Continuous (readPlug (p := p) (k := k) (d := d) (j := j)) := by
  apply Continuous.prodMk
  · exact (continuous_forget.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

/-- Exact projected values on the (original, not rerooted) intercept slab. -/
theorem read_plug_eq {L : Layout Ω} {p : Palette} {k d : _} {g : Ω → ℕ → Fin k → ℝ} {R : Ω → ℝ}
    {w : Ω → ℕ → Velocity d} {x : Ω} (hp : x ∈ accepts L p)
    (hg : ∀ i ∈ L.line x, ∀ j, |g x i j| ≤ 1) (hr : 0 < R x) (i : ℕ) (hi : i ∈ L.slab x (R x)) :
    readPlug (plug L p g R w (L.slot x i) x i) =
      (((L.m x i,g x i),L.b x i/R x),(((w x i).1 : ℝ),((w x i).2 : ℝ))) := by
  obtain ⟨hil,hib⟩ := L.mem_slab.mp hi
  unfold readPlug plug
  simp only [view_exact hp hg i hil,offset_eq hr hib]

variable {Γ : Type*} [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace Ω] [AddAction Γ Ω]
  {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P]

theorem view_cov (O : OrdinaryModel v P) (p : Palette) {k : ℕ} (g : Ω → ℕ → Fin k → ℝ)
    (hcov : ∀ t, ∀ᵐ x ∂P, ∀ i ∈ O.layout.line x, g (t +ᵥ x) (O.lineMove.perm t x i) = g x i)
    (s : Fin 4) (t : Γ) : ∀ᵐ x ∂P, ∀ i ∈ O.layout.line x,
      view O.layout p g s (t +ᵥ x) (O.lineMove.perm t x i) = view O.layout p g s x i := by
  filter_upwards [hcov t] with x hx i hi
  simp only [view,O.m_cov t x i hi,hx i hi]

end E101LaneField1
