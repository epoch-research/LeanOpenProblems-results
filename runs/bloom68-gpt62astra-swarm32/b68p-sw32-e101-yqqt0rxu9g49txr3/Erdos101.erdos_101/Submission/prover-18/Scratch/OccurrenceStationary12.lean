import Submission.Scratch.OccurrenceLaw12
import Submission.Scratch.OccurrenceBit12
import Submission.Scratch.OccurrencePhase12
import Submission.Scratch.OccurrenceCap12

/-! # A stationary physical arrangement from separated finite patches
A sample consists of a Haar phase and a colored incidence register. Active line names are
exactly the parents of retained events, with an explicit measurable reindex under every real
translation. Geometry is simple only *after* thinning. Numeric replay still comes from the
actual finite stencils. -/
noncomputable section
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal
set_option synthInstance.maxSize 8192
namespace Erdos101.OccurrenceGrid
namespace Physical
abbrev Space (M : ℝ≥0) := Phase.T × Bit.Screen M
variable {M : ℝ≥0}

def move (h : ℝ) := Phase.act h (Bit.move (M := M))
def law (P : Measure (Book M)) : Measure (Space M) := Phase.haar.prod (Bit.law P)
instance {P : Measure (Book M)} [IsProbabilityMeasure P] : IsProbabilityMeasure (law P) := inferInstanceAs (IsProbabilityMeasure (Phase.haar.prod (Bit.law P)))
def event (h : ℝ) (x : Space M) := Bit.kept h x.2
def line (h : ℝ) (x : Space M) := Bit.issued h x.2
def point (h : ℝ) (x : Space M) (c : Cell) := pos h x.2.1 c - Phase.originAt h x.1
def graph (h : ℝ) (x : Space M) (i : Occ) := rootLine (Phase.originAt h x.1) (coeff h x.2.1 i)
def edge (x : Space M) (c : Cell) (k : Fin 4) := parent x.2.1 (c,k)

def drawing (h : ℝ) (x : Space M) : Ordinary29.Sample {i // line h x i} {c // event h x c} where
  coeff i := graph h x i
  pos c := point h x c
  edge c k := ⟨edge x c k,c,k,c.prop,rfl⟩

def eventBack (h : ℝ) (v : Plane) (x : Space M) (c : Cell) := c + Phase.carry h v x.1
def lineBack (h : ℝ) (v : Plane) (x : Space M) (a : Occ) := oldName x.2.1 (Phase.carry h v x.1) a

theorem measurable_move (h : ℝ) : Measurable (uncurry (move (M := M) h)) :=
  Phase.measurable_act h (fun z => (Bit.continuous_move z).measurable)
@[simp] theorem move_zero (h : ℝ) (x : Space M) : move h 0 x = x := Phase.act_zero h _ Bit.move_zero x
theorem move_add {h : ℝ} (hh : h ≠ 0) (v w : Plane) (x : Space M) :
    move h v (move h w x) = move h (v+w) x := Phase.act_add hh _ Bit.move_add _ _ _

theorem preserving_move {P : Measure (Book M)} [IsProbabilityMeasure P] (h : ℝ)
    (hg : ∀ᵐ X ∂P, Equivalence (same X)) (hz : ∀ z, MeasurePreserving (shift z) P P) (v : Plane) :
    MeasurePreserving (move h v) (law P) (law P) :=
  Phase.act_preserving h (fun z => Bit.preserving_move hg z (hz z)) v

theorem project (P : Measure (Book M)) [IsProbabilityMeasure P] : MeasurePreserving (fun x : Space M => x.2.1) (law P) P :=
  (Bit.fst_law P).comp measurePreserving_snd

theorem measurableSet_event (h : ℝ) (c : Cell) : MeasurableSet {x : Space M | event h x c} :=
  measurable_snd (Bit.measurableSet_kept _ _)
theorem measurableSet_line (h : ℝ) (a : Occ) : MeasurableSet {x : Space M | line h x a} :=
  measurable_snd (Bit.measurableSet_issued _ _)
theorem measurable_point (h : ℝ) (c : Cell) : Measurable (fun x : Space M => point h x c) :=
  ((continuous_pos h c).measurable.comp (measurable_fst.comp measurable_snd)).sub ((Phase.measurable_originAt h).comp measurable_fst)
theorem measurable_graph (h : ℝ) (a : Occ) : Measurable (fun x : Space M => graph h x a) := by
  have hp : Measurable (fun x : Space M => Phase.originAt h x.1) := (Phase.measurable_originAt h).comp measurable_fst
  have hm : Measurable (fun x : Space M => coeff h x.2.1 a) := (continuous_coeff h a).measurable.comp (measurable_fst.comp measurable_snd)
  exact hm.fst.prodMk ((hm.snd.add (hm.fst.mul hp.fst)).sub hp.snd)
theorem measurable_edge (c : Cell) (k : Fin 4) : Measurable (fun x : Space M => edge x c k) :=
  (continuous_parent _).measurable.comp (measurable_fst.comp measurable_snd)
theorem measurable_lineBack (h : ℝ) (a : Occ) : Measurable (fun p : Plane × Space M => lineBack h p.1 p.2 a) := by
  have hg : Measurable (fun p : Cell × Book M => oldName p.2 p.1 a) := measurable_from_prod_countable_right fun z => (continuous_oldName z a).measurable
  exact hg.comp (((Phase.measurable_carry h).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))

theorem event_move_iff (h : ℝ) (v : Plane) (x : Space M) (c : Cell) :
    event h (move h v x) c ↔ event h x (eventBack h v x c) := Bit.kept_move_iff _ _ _ _

theorem point_move {h : ℝ} (hh : h ≠ 0) (v : Plane) (x : Space M) (c : Cell) :
    point h (move h v x) c = Phase.observer v (point h x (eventBack h v x c)) := by
  change pos h (shift _ _) _ - Phase.originAt h (Phase.rot h v x.1) = pos h x.2.1 _ - Phase.originAt h x.1 - v
  rw [pos_shift,sub_sub,sub_sub,add_comm (origin _ _),Phase.originAt_rot hh]; rfl

theorem graph_move_occ {h : ℝ} (hh : h ≠ 0) (v : Plane) (x : Space M) (a : Occ) :
    graph h (move h v x) a = rootLine v (graph h x (back (Phase.carry h v x.1) a)) := by
  change rootLine (Phase.originAt h (Phase.rot h v x.1)) (coeff h (shift _ _) _) = _
  rw [coeff_shift,rootLine_add,Phase.originAt_rot hh,graph,rootLine_add,add_comm v]

theorem lineEquiv {h : ℝ} (v : Plane) (x : Space M) (he : Equivalence (same x.2.1)) :
    Nonempty ({i // line h (move h v x) i} ≃ {j // line h x j}) := ⟨Bit.issuedEquiv he _⟩

def lineEquivalence (h : ℝ) (v : Plane) (x : Space M) (he : Equivalence (same x.2.1)) :
    {i // line h (move h v x) i} ≃ {j // line h x j} := Bit.issuedEquiv he _

@[simp] theorem lineEquivalence_val (h : ℝ) (v : Plane) (x : Space M) (he : Equivalence (same x.2.1))
    (i : {a // line h (move h v x) a}) : ↑(lineEquivalence h v x he i) = lineBack h v x i := rfl

theorem graph_move {N : Type*} {d : N → Stencil M} {h : ℝ} (hh : h ≠ 0) (v : Plane) {x : Space M}
    (Hx : x.2.1 ∈ hull h d) {a : Occ} (ha : line h (move h v x) a) :
    graph h (move h v x) a = rootLine v (graph h x (lineBack h v x a)) := by
  rw [graph_move_occ hh]; congr 1; unfold graph; congr 1
  have H := (Bit.issued_rep (equiv_shift (equivalence_hull Hx) (Phase.carry h v x.1)) ha).1
  let b := back (Phase.carry h v x.1) a
  have hb : live x.2.1 b.1 := H
  have hp := live_parent (equivalence_hull Hx) hb
  exact coeff_same Hx hh b (parent x.2.1 b) hb hp.1 hp.2

theorem edge_move {h : ℝ} (v : Plane) (x : Space M) (he : Equivalence (same x.2.1))
    {c : Cell} (hc : event h (move h v x) c) (k : Fin 4) :
    lineBack h v x (edge (move h v x) c k) = edge x (eventBack h v x c) k :=
  oldName_parent he _ _ hc.1

theorem point_injective {N : Type*} {h s : ℝ} (hh : h ≠ 0) (hs : 0 < s) {d : N → Stencil M}
    (H : ∀ n, (d n).Separated s) {x : Space M} (hx : x.2.1 ∈ hull h d) : InjOn (point h x) {c | event h x c} := by
  intro a ha b hb hab; by_contra hne
  have hpc : pos h x.2.1 a = pos h x.2.1 b := sub_left_inj.mp hab
  have hsep := separated_hull hx hh H hne ha.1 hb.1
  rw [hpc,dist_self] at hsep; exact hs.not_ge hsep

theorem graph_injective {N : Type*} {h : ℝ} (hh : h ≠ 0) {d : N → Stencil M}
    {x : Space M} (hx : x.2.1 ∈ hull h d) : InjOn (graph h x) {a | line h x a} :=
  fun _ hi _ hj H => Bit.issued_simple (equivalence_hull hx) (coeff_same hx hh) hi hj ((rootLine_injective _) H)

theorem incident {N : Type*} {h : ℝ} (hh : h ≠ 0) {d : N → Stencil M} {x : Space M}
    (hx : x.2.1 ∈ hull h d) {c : Cell} (hc : event h x c) (k : Fin 4) :
    Ordinary29.OnLine (graph h x (edge x c k)) (point h x c) := by
  have hp := live_parent (equivalence_hull hx) (a := (c,k)) hc.1
  change Ordinary29.OnLine (Ordinary29.shiftLine _ (coeff h x.2.1 (parent x.2.1 (c,k)))) (_ - _)
  rw [Ordinary29.onLine_shift,←coeff_same hx hh _ _ hc.1 hp.1 hp.2]; unfold Ordinary29.OnLine coeff; ring

theorem root_close (p a b : Plane) {r : ℝ} (hr : 0 < r) (H : dist a b < r) :
    dist (rootLine p a) (rootLine p b) < (1+|p.1|)*r := by
  change max |a.1-b.1| |a.2+a.1*p.1-p.2-(b.2+b.1*p.1-p.2)| < _
  rcases max_lt_iff.mp H with ⟨h₁,h₂⟩
  change |a.1-b.1| < _ at h₁; change |a.2-b.2| < _ at h₂
  apply max_lt
  · nlinarith [mul_nonneg (abs_nonneg p.1) hr.le]
  · calc _ = |(a.2-b.2) + (a.1-b.1)*p.1| := by ring_nf
         _ ≤ |a.2-b.2| + |a.1-b.1| * |p.1| := by simpa only [←abs_mul] using abs_add_le (a.2-b.2) ((a.1-b.1)*p.1)
         _ < _ := by nlinarith [mul_le_mul_of_nonneg_right h₁.le (abs_nonneg p.1)]

def reroot {I J : Type*} (p : Plane) (D : Ordinary29.Sample I J) : Ordinary29.Sample I J :=
  ⟨rootLine p ∘ D.coeff,fun j => D.pos j - p,D.edge⟩

theorem reroot_cap {I J : Type*} (p : Plane) {D : Ordinary29.Sample I J} (hc : D.CapLift) :
    (reroot p D).CapLift := by
  classical
  intro S F hcl ε hε
  let r := ε/(1+|p.1|)
  have hr : 0 < r := by dsimp [r]; positivity
  have hv : r ≤ ε := div_le_self hε.le (by linarith [abs_nonneg p.1])
  obtain ⟨z,w,hz,hw,hi,hj,he,hd⟩ := hc S F hcl r hr
  refine ⟨rootLine p ∘ z,fun j => w j - p,?_,fun j hJ => (dist_sub_right ..).trans_lt ((hw j hJ).trans_le hv),
    (rootLine_injective p).comp_injOn hi,fun _ h₁ _ h₂ H => hj h₁ h₂ (sub_left_inj.mp H),?_,dualCap_root hd p⟩
  · intro i hi; exact (root_close p _ _ hr (hz i hi)).trans_le (by dsimp [r]; rw [mul_div_cancel₀ _ (by positivity)])
  · intro j hj k; exact (Ordinary29.onLine_shift _ _ _).mpr (he j hj k)

theorem drawing_capLift {N : Type*} {h : ℝ} (hh : h ≠ 0) {d : N → Stencil M} {x : Space M} (hx : x.2.1 ∈ hull h d)
    (hi : ∀ n, Injective (d n).line) (hp : ∀ n, Injective (d n).point)
    (hc : ∀ n, Ordinary29.DualCap Finset.univ (d n).line) : (drawing h x).CapLift := by
  let li : {a // line h x a} ↪ {a // rep x.2.1 a} := ⟨fun a => ⟨a.val,Bit.issued_rep (equivalence_hull hx) a.prop⟩,
    fun _ _ he => Subtype.ext (congrArg (fun a : {i // rep x.2.1 i} => a.val) he)⟩
  let ev : {c // event h x c} ↪ {c // live x.2.1 c} := ⟨fun a => ⟨a.val,a.prop.1⟩,
    fun _ _ he => Subtype.ext (congrArg (fun a : {i // live x.2.1 i} => a.val) he)⟩
  exact (reroot_cap (Phase.originAt h x.1) (capLift hh hx hi hp hc)).of_embedding li ev (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

end Physical
end Erdos101.OccurrenceGrid
