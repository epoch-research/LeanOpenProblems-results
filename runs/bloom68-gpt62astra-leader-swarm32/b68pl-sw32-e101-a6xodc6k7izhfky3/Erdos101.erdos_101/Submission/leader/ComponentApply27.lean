import Submission.RowReach27
import Submission.Component15

/-! Stationary selection of an entire component of actual retained rows.  The base law
is unchanged; this is `Component15.Diagram.extension`, not a conditioning of the worlds.
The only fibre finiteness used is finiteness of the *distinct* masks of active sites.
No measurable enumeration, uniform bound, or law for those masks is an input. -/

namespace Erdos101.ComponentApply27
open MeasureTheory Set Relation PrimaryMarks27 StationaryLimit27
noncomputable section

abbrev Scene (A K : Type*) := Space A K × (Rank → Bool)

variable {A K : Type*}
variable (ax : Fin 4 → Fin 2 → K) (Q : Set (Space A K))

/-- Reanchor the original marked array and the selected mask by the same translation. -/
def rolled (g : Rank) : Scene A K → Scene A K :=
  Prod.map (shift g) (Component15.move g)

@[simp] theorem rolled_fst (g : Rank) (s : Scene A K) : (rolled g s).1 = shift g s.1 := rfl
@[simp] theorem rolled_mask (g t : Rank) (s : Scene A K) : (rolled g s).2 t = s.2 (g+t) := rfl

open Classical in
/-- The actual reachability indicator. It is only used as a component name at active `g`. -/
def reachMask (ω : Space A K) (g t : Rank) : Bool := decide (RowReach27.reach ax Q ω g t)

@[simp] theorem reachMask_true {ω : Space A K} {g t : Rank} :
    reachMask ax Q ω g t = true ↔ RowReach27.reach ax Q ω g t := by classical simp [reachMask]

/-- The samplewise hypothesis supplied by finite generation of the retained components. -/
def FiniteMarks (ω : Space A K) :=
  (reachMask ax Q ω '' {g | shift g ω ∈ Q}).Finite

/-- For applying a finite-marks result formulated using one's own Boolean names `b`.
Their values at inactive naming sites do not matter, and `b` need not be measurable. -/
theorem finiteMarks_of_names {ω : Space A K} (b : Rank → Rank → Bool)
    (finite : (b '' {g | shift g ω ∈ Q}).Finite)
    (spec : ∀ g, shift g ω ∈ Q → ∀ t, b g t = true ↔ RowReach27.reach ax Q ω g t) :
    FiniteMarks ax Q ω := by
  apply finite.subset
  rintro _ ⟨g,hg,rfl⟩
  refine ⟨g,hg,funext fun t => Bool.eq_iff_iff.mpr ?_⟩
  exact (spec g hg t).trans (reachMask_true ax Q).symm

/-- Stronger than allowing arbitrary empty samples: the mask is empty *only* over a world
with no active sites. Otherwise it is exactly the whole reach-component of an active site. -/
def Chosen (s : Scene A K) : Prop :=
  (∃ g, RowReach27.active Q s.1 g ∧ s.2 = reachMask ax Q s.1 g) ∨
  ((∀ g, ¬ RowReach27.active Q s.1 g) ∧ s.2 = fun _ => false)

def Saturated (s : Scene A K) : Prop :=
  ∀ z, s.2 z = true → ∀ t, s.2 t = true ↔ RowReach27.active Q s.1 t ∧ RowReach27.reach ax Q s.1 z t

/-- Every link lies inside the sampled mask and shares an actual pair of field coordinates
for one of the four row roles. -/
def link (s : Scene A K) (z t : Rank) : Prop :=
  s.2 z = true ∧ s.2 t = true ∧ ∃ i, RowReach27.point ax s.1 z i = RowReach27.point ax s.1 t i

structure Geometry (s : Scene A K) : Prop where
  chosen : Chosen ax Q s
  saturated : Saturated ax Q s
  path : ∀ z, s.2 z = true → ∀ t, s.2 t = true → ReflTransGen (link ax s) z t

/-- Saturation lifts an original path *edge by edge*, keeping all its vertices. -/
theorem path_of_saturated {s : Scene A K} (sat : Saturated ax Q s) {z t : Rank}
    (hz : s.2 z = true) (ht : s.2 t = true) : ReflTransGen (link ax s) z t := by
  have lift : ∀ {u}, RowReach27.reach ax Q s.1 z u → ReflTransGen (link ax s) z u := by
    intro u hu
    induction hu with
    | refl => exact .refl
    | tail hzu e ih =>
      exact ih.tail ⟨(sat z hz _).2 ⟨e.1,hzu⟩, (sat z hz _).2 ⟨e.2.1,hzu.tail e⟩, e.2.2⟩
  exact lift ((sat z hz t).1 ht).2

variable {ax Q} in
theorem Geometry.active {s : Scene A K} (h : Geometry ax Q s) {z : Rank} (hz : s.2 z = true) :
    RowReach27.active Q s.1 z := ((h.saturated z hz z).1 hz).1

variable {ax Q} in
theorem Geometry.mask_true_iff_reach {s : Scene A K} (h : Geometry ax Q s) {z : Rank}
    (hz : s.2 z = true) (t : Rank) : s.2 t = true ↔ RowReach27.reach ax Q s.1 z t :=
  (h.saturated z hz t).trans ⟨And.right,fun e => ⟨RowReach27.active_of_reach ax Q s.1 (h.active hz) e,e⟩⟩

variable {ax Q} in
/-- Every active partner on a row through a selected site is also selected. -/
theorem Geometry.keep_partner {s : Scene A K} (h : Geometry ax Q s) {z t : Rank}
    (hz : s.2 z = true) (ht : RowReach27.active Q s.1 t) {i : Fin 4}
    (same : RowReach27.point ax s.1 z i = RowReach27.point ax s.1 t i) : s.2 t = true :=
  (h.mask_true_iff_reach hz t).2 (.single ⟨h.active hz,ht,i,same⟩)

section Law
variable [MeasurableSpace A] [Countable K]

/-- Use the original (reflexive) reach relation also at inactive sites. `Component15`
restricts the names to active sites; this way the relation is an equivalence everywhere. -/
def diagram (hQ : MeasurableSet Q) : Component15.Diagram (Space A K) where
  hot := RowReach27.active Q
  rel := RowReach27.reach ax Q
  hot_meas g := measurableSet_setOfPred.mp (RowReach27.active_meas Q hQ g)
  rel_meas g t := measurableSet_setOfPred.mp (RowReach27.reach_meas ax Q hQ g t)

variable (hQ : MeasurableSet Q)

/-- At active naming sites the native block, which tests activity of its *target*, is
literally the reach indicator. Thus no separate native-menu finiteness assumption is needed. -/
theorem block_of_active {ω : Space A K} {g : Rank} (hg : RowReach27.active Q ω g) :
    (diagram ax Q hQ).block ω g = reachMask ax Q ω g := by
  funext t
  apply Bool.eq_iff_iff.mpr
  rw [Component15.Diagram.block_true,reachMask_true]
  exact ⟨And.right,fun hr => ⟨RowReach27.active_of_reach ax Q ω hg hr,hr⟩⟩

lemma finite_menu {ω : Space A K} (h : FiniteMarks ax Q ω) :
    (range ((diagram ax Q hQ).menu.name ω)).Finite := by
  let C := diagram ax Q hQ
  change (range (C.menu.name ω)).Finite
  by_cases he : ∃ g, C.hot ω g
  · rw [C.range_hot he]
    apply h.subset
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,(block_of_active ax Q hQ hg).symm⟩
  · rw [C.range_cold he]
    exact finite_singleton _

variable (P : Measure (Space A K))

/-- The actual finite-fibre probability extension of `P`. -/
abbrev law : Measure (Scene A K) := (diagram ax Q hQ).extension P

variable (stat : ∀ g : Rank, MeasurePreserving (shift g) P P)
variable (finite : ∀ᵐ ω ∂P, FiniteMarks ax Q ω)

omit [Countable K] in
/-- Package the given base shifts as the action used by the square ergodic theorem. -/
def baseAction : SquareErgodic15.ZAction P where
  run := shift
  zero_run := by funext ω t; simp [shift]
  add_run p q ω := by funext t; simp only [shift,add_assoc]
  preserves := stat

/-- The native lifted action; no stationarity of the extension is an assumption. -/
def action : SquareErgodic15.ZAction (law ax Q hQ P) :=
  (diagram ax Q hQ).action (baseAction P stat)
    (fun g => Filter.Eventually.of_forall fun ω i => RowReach27.active_move Q g i ω)
    (fun g => Filter.Eventually.of_forall fun ω i j => RowReach27.reach_move ax Q g i j ω)
    (finite.mono fun _ h => finite_menu ax Q hQ h)

@[simp] theorem action_run (g : Rank) : (action ax Q hQ P stat finite).run g = rolled g := rfl

/-- A stationary component law is a true extension of the original law, not its restriction
to a positive event. `geometry` is simultaneous in all selected sites and roles. -/
structure Selected (ν : Measure (Scene A K)) : Prop where
  probability : IsProbabilityMeasure ν
  stationary : ∀ g : Rank, MeasurePreserving (rolled g) ν ν
  project : MeasurePreserving Prod.fst ν P
  root_pos : 0 < ν {s | s.2 0 = true}
  geometry : ∀ᵐ s ∂ν, Geometry ax Q s

include hQ stat finite

/-- Apply f394 to the actual row-component diagram. No chart or stationarity hypotheses
on any auxiliary field/seed/colour are required. -/
theorem select_component [IsProbabilityMeasure P] (pos : 0 < P Q) :
    Selected ax Q P (law ax Q hQ P) := by
  let C := diagram ax Q hQ
  have hf : ∀ᵐ ω ∂P, (range (C.menu.name ω)).Finite := finite.mono fun _ h => finite_menu ax Q hQ h
  have equiv : ∀ ω, Equivalence (C.rel ω) := fun ω =>
    ⟨fun _ => .refl, fun hr => RowReach27.reach_symm ax Q ω hr, fun h₁ h₂ => h₁.trans h₂⟩
  have hzero (ω : Space A K) : shift 0 ω = ω := by funext t; simp [shift]
  have hroot : {ω | C.hot ω 0} = Q := by ext ω; change (shift 0 ω ∈ Q) ↔ ω ∈ Q; rw [hzero]
  refine ⟨inferInstance, (action ax Q hQ P stat finite).preserves, C.menu.project P,
    C.retained_pos hf (.of_forall fun ω _ => (equiv ω).refl 0) (hroot ▸ pos), ?_⟩
  filter_upwards [C.chosen hf, C.saturated hf (.of_forall equiv)] with s hc hs
  refine ⟨?_,hs,fun _ hz _ ht => path_of_saturated ax Q hs hz ht⟩
  rcases hc with ⟨g,hg,hb⟩ | h
  · exact Or.inl ⟨g,hg,hb.trans (block_of_active ax Q hQ hg)⟩
  · exact Or.inr h

/-- Existential version with no need for the caller to name a menu or a `Diagram`. -/
theorem exists_extension [IsProbabilityMeasure P] (pos : 0 < P Q) :
    ∃ ν : Measure (Space A K × (Rank → Bool)), Selected ax Q P ν :=
  ⟨law ax Q hQ P,select_component ax Q hQ P stat finite pos⟩

end Law

section Scenes
variable [MeasurableSpace A] {ax Q} {P : Measure (Space A K)} {ν : Measure (Scene A K)}
variable (h : Selected ax Q P ν)
include h

/-- Any previously proved a.e. property (measurable or not) survives on the first projection. -/
theorem Selected.pull_ae {good : Space A K → Prop} (hg : ∀ᵐ ω ∂P, good ω) :
    ∀ᵐ s ∂ν, good s.1 := h.project.quasiMeasurePreserving.ae hg

/-- There is positive mass, not just one witness, for a root-selected scene retaining
any simultaneous a.e. package of old facts and the chosen-component geometry. -/
theorem Selected.positive_good {good : Space A K → Prop} (hg : ∀ᵐ ω ∂P, good ω) :
    0 < ν {s | s.2 0 = true ∧ good s.1 ∧ Geometry ax Q s} := by
  apply h.root_pos.trans_le (measure_mono_ae ?_)
  filter_upwards [h.pull_ae hg,h.geometry] with s hs hs' hroot
  exact ⟨hroot,hs,hs'⟩

theorem Selected.exists_scene {good : Space A K → Prop} (hg : ∀ᵐ ω ∂P, good ω) :
    ∃ s : Scene A K, s.2 0 = true ∧ good s.1 ∧ Geometry ax Q s :=
  nonempty_of_measure_ne_zero (h.positive_good hg).ne'

end Scenes
end
end Erdos101.ComponentApply27

#print axioms Erdos101.ComponentApply27.select_component
#print axioms Erdos101.ComponentApply27.exists_extension
#print axioms Erdos101.ComponentApply27.Selected.exists_scene
#print axioms Erdos101.ComponentApply27.Geometry.keep_partner
