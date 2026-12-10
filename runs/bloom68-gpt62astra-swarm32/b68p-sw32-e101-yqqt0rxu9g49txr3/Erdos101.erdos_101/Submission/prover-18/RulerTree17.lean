import Mathlib

/-!
# Finite straightedge certificates for marked four-line events

A `Built edge s p i` is *data*: a finite tree recovering line `i` from seed
labels `s` at the nominal assignment `p`. A node joins intersections of two
pairs of already recovered lines. No injectivity, finiteness or topology is
required of the label type `I` or the event type `J`.

The tree has a total rational `Built.Eval` on seed coordinates. Division by
zero away from the operating chart is immaterial. At the nominal seed the
value is correct and smooth. `Built.exists_radius_replay` needs closeness on
only the *used seed labels*, plus actual concurrence on the listed events;
even the nonseed lines used by the tree need not be assumed close.
-/

namespace Erdos101.Ruler

open Filter
open scoped Topology ContDiff

noncomputable section

universe u v w

/-- Both a line `(slope, intercept)` and a point `(abscissa, ordinate)` use this plane. -/
abbrev Plane := ℝ × ℝ

abbrev SeedCoord (A : Type*) := A → Plane

/-- `onLine l q` means that the point `q` lies on line `l`. -/
def onLine (l q : Plane) : Prop := l.1 * q.1 + l.2 = q.2

/-- Actual (not merely polynomial) concurrence of all four slots of a marked event. -/
def conc {I J : Type*} (edge : J → Fin 4 → I) (p : I → Plane) (e : J) : Prop :=
  ∃ x y : ℝ, ∀ k, (p (edge e k)).1 * x + (p (edge e k)).2 = y

/-- Meet of lines. Geometrically meaningful when the slopes differ. -/
def crossPoint (l k : Plane) : Plane :=
  let x := (k.2 - l.2) / (l.1 - k.1)
  (x, l.1 * x + l.2)

/-- Join of points, in the nonvertical chart. -/
def lineThrough (q r : Plane) : Plane :=
  let m := (q.2 - r.2) / (q.1 - r.1)
  (m, q.2 - m * q.1)

/-- One rational operation on four line coordinates. -/
def rulerStep (a b c d : Plane) : Plane := lineThrough (crossPoint a b) (crossPoint c d)

/-- All three divisions in a ruler step are nonsingular. -/
structure Regular (a b c d : Plane) : Prop where
  left : a.1 ≠ b.1
  right : c.1 ≠ d.1
  abscissa : (crossPoint a b).1 ≠ (crossPoint c d).1

theorem crossPoint_eq {l k q : Plane} (hm : l.1 ≠ k.1) (hl : onLine l q) (hk : onLine k q) :
    crossPoint l k = q := by
  unfold onLine at hl hk
  have hx : (k.2 - l.2) / (l.1 - k.1) = q.1 := by
    apply (div_eq_iff (sub_ne_zero.mpr hm)).2
    linear_combination hk - hl
  exact Prod.ext hx (by simpa only [crossPoint, hx] using hl)

theorem lineThrough_eq {q r l : Plane} (hx : q.1 ≠ r.1) (hq : onLine l q) (hr : onLine l r) :
    lineThrough q r = l := by
  unfold onLine at hq hr
  have hm : (q.2 - r.2) / (q.1 - r.1) = l.1 := by
    apply (div_eq_iff (sub_ne_zero.mpr hx)).2
    linear_combination hr - hq
  refine Prod.ext hm ?_
  change q.2 - ((q.2 - r.2) / (q.1 - r.1)) * q.1 = l.2
  rw [hm]
  linear_combination -hq

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {x : E} {a b c d : E → Plane}

theorem contDiffAt_crossPoint (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x)
    (hm : (a x).1 ≠ (b x).1) : ContDiffAt ℝ n (fun t => crossPoint (a t) (b t)) x := by
  have hX : ContDiffAt ℝ n (fun t => ((b t).2 - (a t).2) / ((a t).1 - (b t).1)) x :=
    (hb.snd.sub ha.snd).div (ha.fst.sub hb.fst) (sub_ne_zero.mpr hm)
  exact hX.prodMk ((ha.fst.mul hX).add ha.snd)

theorem contDiffAt_lineThrough (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x)
    (hx : (a x).1 ≠ (b x).1) : ContDiffAt ℝ n (fun t => lineThrough (a t) (b t)) x := by
  have hM : ContDiffAt ℝ n (fun t => ((a t).2 - (b t).2) / ((a t).1 - (b t).1)) x :=
    (ha.snd.sub hb.snd).div (ha.fst.sub hb.fst) (sub_ne_zero.mpr hx)
  exact hM.prodMk (ha.snd.sub (hM.mul ha.fst))

theorem contDiffAt_rulerStep (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x)
    (hc : ContDiffAt ℝ n c x) (hd : ContDiffAt ℝ n d x) (h : Regular (a x) (b x) (c x) (d x)) :
    ContDiffAt ℝ n (fun t => rulerStep (a t) (b t) (c t) (d t)) x :=
  contDiffAt_lineThrough (contDiffAt_crossPoint ha hb h.left)
    (contDiffAt_crossPoint hc hd h.right) h.abscissa

theorem eventually_regular (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x)
    (hc : ContDiffAt ℝ n c x) (hd : ContDiffAt ℝ n d x) (h : Regular (a x) (b x) (c x) (d x)) :
    ∀ᶠ t in 𝓝 x, Regular (a t) (b t) (c t) (d t) := by
  have h1 := (ha.fst.continuousAt.ne_iff_eventually_ne hb.fst.continuousAt).1 h.left
  have h2 := (hc.fst.continuousAt.ne_iff_eventually_ne hd.fst.continuousAt).1 h.right
  have h3 := ((contDiffAt_crossPoint ha hb h.left).fst.continuousAt.ne_iff_eventually_ne
    (contDiffAt_crossPoint hc hd h.right).fst.continuousAt).1 h.abscissa
  filter_upwards [h1, h2, h3] with t h1t h2t h3t using ⟨h1t, h2t, h3t⟩
end Smooth

variable {I : Type u} {J : Type v} {A : Type w}

/-- A target slot and the two slots used to locate a vertex of its line. -/
structure Site (edge : J → Fin 4 → I) (i : I) where
  event : J
  first : Fin 4
  second : Fin 4
  hit : Fin 4
  target : edge event hit = i

variable {edge : J → Fin 4 → I} {s : A → I} {p : I → Plane} {i : I}

namespace Site
abbrev L (u : Site edge i) := edge u.event u.first
abbrev R (u : Site edge i) := edge u.event u.second

theorem on_target (u : Site edge i) (z : I → Plane) (he : conc edge z u.event)
    (hm : (z u.L).1 ≠ (z u.R).1) : onLine (z i) (crossPoint (z u.L) (z u.R)) := by
  obtain ⟨x, y, h⟩ := he
  rw [crossPoint_eq (q := (x, y)) hm (h u.first) (h u.second), ← u.target]
  exact h u.hit
end Site

/-- Two marked sites for `i` and all nominal hypotheses for a straightedge step. -/
structure Rule (edge : J → Fin 4 → I) (p : I → Plane) (i : I) where
  left : Site edge i
  right : Site edge i
  conc_left : conc edge p left.event
  conc_right : conc edge p right.event
  regular : Regular (p left.L) (p left.R) (p right.L) (p right.R)

namespace Rule
/-- Replay of a single step, even at a non-nominal assignment. -/
theorem replay (r : Rule edge p i) (z : I → Plane)
    (hl : conc edge z r.left.event) (hr : conc edge z r.right.event)
    (h : Regular (z r.left.L) (z r.left.R) (z r.right.L) (z r.right.R)) :
    rulerStep (z r.left.L) (z r.left.R) (z r.right.L) (z r.right.R) = z i :=
  lineThrough_eq h.abscissa (r.left.on_target z hl h.left) (r.right.on_target z hr h.right)

theorem nominal (r : Rule edge p i) :
    rulerStep (p r.left.L) (p r.left.R) (p r.right.L) (p r.right.R) = p i :=
  r.replay p r.conc_left r.conc_right r.regular
end Rule

/-- A finite, data-valued straightedge derivation. The four children recover the two
lines at each of the two sites. `Nonempty (Built edge s p i)` is the mere buildability claim. -/
inductive Built (edge : J → Fin 4 → I) (s : A → I) (p : I → Plane) : I → Type (max u v w) where
  | leaf (a : A) : Built edge s p (s a)
  | step {i : I} (r : Rule edge p i)
      (ll : Built edge s p r.left.L) (lr : Built edge s p r.left.R)
      (rl : Built edge s p r.right.L) (rr : Built edge s p r.right.R) : Built edge s p i

namespace Built

/-- Total evaluator (only its germ at `p ∘ s` is needed). -/
def Eval : {i : I} → Built edge s p i → SeedCoord A → Plane
  | _, .leaf a, w => w a
  | _, .step _ a b c d, w => rulerStep (Eval a w) (Eval b w) (Eval c w) (Eval d w)

/-- Seed coordinates read by the evaluator. -/
def seeds : {i : I} → Built edge s p i → Finset A
  | _, .leaf a => {a}
  | _, .step _ a b c d => by classical exact seeds a ∪ (seeds b ∪ (seeds c ∪ seeds d))

/-- Exactly the marked events cited in the certificate, without duplicates. -/
def events : {i : I} → Built edge s p i → Finset J
  | _, .leaf _ => ∅
  | _, .step r a b c d => by
    classical exact insert r.left.event (insert r.right.event (events a ∪ (events b ∪ (events c ∪ events d))))

/-- Labels on which closeness is needed. -/
def seedLabels (t : Built edge s p i) : Finset I := by classical exact t.seeds.image s

/-- All labels mentioned by the finite replay test (including unused slots in cited events). -/
def labels (t : Built edge s p i) : Finset I := by
  classical exact t.seedLabels ∪ t.events.biUnion (fun e => Finset.univ.image (edge e))

theorem seed_mem_seedLabels (t : Built edge s p i) {a : A} (ha : a ∈ t.seeds) :
    s a ∈ t.seedLabels := by classical exact Finset.mem_image_of_mem s ha

theorem seedLabels_subset_labels (t : Built edge s p i) : t.seedLabels ⊆ t.labels := by
  classical exact Finset.subset_union_left

theorem slot_mem_labels (t : Built edge s p i) {e : J} (he : e ∈ t.events) (k : Fin 4) :
    edge e k ∈ t.labels := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨e, he, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)

theorem target_mem_labels (t : Built edge s p i) : i ∈ t.labels := by
  classical
  cases t with
  | leaf a => exact (leaf a).seedLabels_subset_labels ((leaf a).seed_mem_seedLabels (by simp [seeds]))
  | step r a b c d =>
    simpa only [r.left.target] using
      (step r a b c d).slot_mem_labels (e := r.left.event) (by simp [events]) r.left.hit

/-- All listed incidences hold at the nominal assignment, by construction. -/
theorem conc_events (t : Built edge s p i) : ∀ e ∈ t.events, conc edge p e := by
  classical
  induction t with
  | leaf a => simp [events]
  | step r a b c d ha hb hc hd =>
    simpa only [events, Finset.forall_mem_insert, Finset.forall_mem_union] using
      And.intro r.conc_left ⟨r.conc_right, ha, hb, hc, hd⟩

/-- Evaluation only uses the seed leaves (even away from the nominal chart). -/
theorem Eval_congr (t : Built edge s p i) {v w : SeedCoord A}
    (h : ∀ a ∈ t.seeds, v a = w a) : t.Eval v = t.Eval w := by
  classical
  induction t with
  | leaf a => exact h a (by simp [seeds])
  | step r a b c d ha hb hc hd =>
    simp only [seeds, Finset.forall_mem_union] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Eval, ha h1, hb h2, hc h3, hd h4]

@[simp] theorem Eval_nominal (t : Built edge s p i) : t.Eval (p ∘ s) = p i := by
  induction t with
  | leaf a => rfl
  | step r a b c d ha hb hc hd => simpa only [Eval, ha, hb, hc, hd] using r.nominal

/-- In particular one can use `t.contDiffAt_Eval (n := 1)` for a C¹ chart. -/
theorem contDiffAt_Eval [Fintype A] {n : ℕ∞ω} (t : Built edge s p i) :
    ContDiffAt ℝ n t.Eval (p ∘ s) := by
  induction t with
  | leaf a => exact contDiffAt_apply ℝ Plane a (p ∘ s)
  | step r a b c d ha hb hc hd =>
    exact contDiffAt_rulerStep ha hb hc hd (by simpa only [Eval_nominal] using r.regular)

/-- Seed-space germ, uniform over *all* line assignments `z`. Only agreement with
`w` on the leaves and the finitely cited actual incidences are needed. -/
theorem eventually_seed_replay [Fintype A] (t : Built edge s p i) :
    ∀ᶠ w in 𝓝 (p ∘ s), ∀ z : I → Plane, (∀ a ∈ t.seeds, w a = z (s a)) →
      (∀ e ∈ t.events, conc edge z e) → t.Eval w = z i := by
  classical
  induction t with
  | leaf a => exact Eventually.of_forall fun w z hw _ => hw a (by simp [seeds])
  | step r a b c d ha hb hc hd =>
    have hreg := eventually_regular (a.contDiffAt_Eval (n := 1)) b.contDiffAt_Eval
      c.contDiffAt_Eval d.contDiffAt_Eval (by simpa only [Eval_nominal] using r.regular)
    filter_upwards [ha, hb, hc, hd, hreg] with w ha' hb' hc' hd' hreg'
    intro z hw he
    simp only [seeds, Finset.forall_mem_union] at hw
    simp only [events, Finset.forall_mem_insert, Finset.forall_mem_union] at he
    obtain ⟨sa, sb, sc, sd⟩ := hw
    obtain ⟨hl, hr, ea, eb, ec, ed⟩ := he
    have za := ha' z sa ea
    have zb := hb' z sb eb
    have zc := hc' z sc ec
    have zd := hd' z sd ed
    simp only [Eval, za, zb, zc, zd]
    exact r.replay z hl hr (by simpa only [za, zb, zc, zd] using hreg')

/-- Product-space germ, for possibly infinitely many labels. No incidence outside
`t.events` is imposed. -/
theorem eventually_replay [Fintype A] (t : Built edge s p i) :
    ∀ᶠ z in 𝓝 p, (∀ e ∈ t.events, conc edge z e) → t.Eval (z ∘ s) = z i := by
  have ht : Tendsto (fun z : I → Plane => z ∘ s) (𝓝 p) (𝓝 (p ∘ s)) :=
    tendsto_pi_nhds.mpr fun a => continuousAt_apply (s a) p
  exact (ht.eventually t.eventually_seed_replay).mono fun z hz => hz z (fun _ _ => rfl)

/-- Explicit finite-coordinate radius, with no topology or finiteness assumptions
on `I` or `J`. The assignment outside `t.seedLabels` is unrestricted except for
the stated incidences. There is no separate closeness test on the output. -/
theorem exists_radius_replay [Fintype A] (t : Built edge s p i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : I → Plane,
      (∀ j ∈ t.seedLabels, dist (z j) (p j) < δ) →
      (∀ e ∈ t.events, conc edge z e) → t.Eval (z ∘ s) = z i := by
  classical
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp t.eventually_seed_replay
  refine ⟨δ, hδ, ?_⟩
  intro z hz he
  let w : SeedCoord A := fun a => if a ∈ t.seeds then z (s a) else p (s a)
  have hnear : w ∈ Metric.ball (p ∘ s) δ := (dist_pi_lt_iff hδ).2 fun a => by
    by_cases ha : a ∈ t.seeds
    · simpa only [w, if_pos ha, Function.comp_apply] using hz (s a) (t.seed_mem_seedLabels ha)
    · simpa only [w, if_neg ha, Function.comp_apply, dist_self] using hδ
  have hw : ∀ a ∈ t.seeds, w a = z (s a) := fun a ha => if_pos ha
  calc
    t.Eval (z ∘ s) = t.Eval w := t.Eval_congr (fun a ha => (hw a ha).symm)
    _ = z i := hball hnear z hw he

/-- Pullback along an arbitrary approximating or normalized projection family. Only
used seed coordinates must tend to their nominal values. Each cited incidence may
have its *own* eventuality; no neighborhood for infinitely many equations is needed. -/
theorem replay_of_tendsto [Fintype A] (t : Built edge s p i)
    {K : Type*} {l : Filter K} {Z : K → I → Plane}
    (hz : ∀ j ∈ t.seedLabels, Tendsto (fun k => Z k j) l (𝓝 (p j)))
    (he : ∀ e ∈ t.events, ∀ᶠ k in l, conc edge (Z k) e) :
    ∀ᶠ k in l, t.Eval (Z k ∘ s) = Z k i := by
  obtain ⟨δ, hδ, h⟩ := t.exists_radius_replay
  have hnear : ∀ᶠ k in l, ∀ j ∈ t.seedLabels, dist (Z k j) (p j) < δ :=
    (eventually_all_finset t.seedLabels).2 fun j hj =>
      (hz j hj).eventually (Metric.ball_mem_nhds (p j) hδ)
  filter_upwards [hnear, (eventually_all_finset t.events).2 he] with k hk he' using h (Z k) hk he'

section Batch
variable {B : Type*} {out : B → I}

/-- Fixed union of the input labels for a finite family of output trees. -/
def seedLabelsFor (T : Finset B) (tree : (b : B) → Built edge s p (out b)) : Finset I := by
  classical exact T.biUnion fun b => (tree b).seedLabels

/-- Fixed union of the marked incidence tests for a finite family of output trees. -/
def eventsFor (T : Finset B) (tree : (b : B) → Built edge s p (out b)) : Finset J := by
  classical exact T.biUnion fun b => (tree b).events

/-- One radius for a finite target list, testing only the union of its seed
and event dependencies. `B` may itself be the subtype of chosen targets. -/
theorem exists_radius_replay_finset [Fintype A] (T : Finset B)
    (tree : (b : B) → Built edge s p (out b)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : I → Plane,
      (∀ j ∈ seedLabelsFor T tree, dist (z j) (p j) < δ) →
      (∀ e ∈ eventsFor T tree, conc edge z e) →
      ∀ b ∈ T, (tree b).Eval (z ∘ s) = z (out b) := by
  classical
  choose δ hδ h using fun b => (tree b).exists_radius_replay
  by_cases hT : T.Nonempty
  · obtain ⟨b, hb, hmin⟩ := T.exists_min_image δ hT
    refine ⟨δ b, hδ b, ?_⟩
    intro z hz he c hc
    exact h c z (fun j hj => (hz j (Finset.mem_biUnion.mpr ⟨c, hc, hj⟩)).trans_le (hmin c hc))
      (fun e hce => he e (Finset.mem_biUnion.mpr ⟨c, hc, hce⟩))
  · exact ⟨1, zero_lt_one, fun _ _ _ b hb => (hT ⟨b, hb⟩).elim⟩
end Batch

/-! Membership interfaces avoid exposing the classical `DecidableEq` used
internally to suppress duplicates, even at concrete, decidable index types. -/

@[simp] theorem mem_seeds_leaf {a b : A} :
    a ∈ (leaf (edge := edge) (s := s) (p := p) b).seeds ↔ a = b := Finset.mem_singleton

@[simp] theorem notMem_events_leaf (e : J) (a : A) :
    e ∉ (leaf (edge := edge) (s := s) (p := p) a).events := Finset.notMem_empty e

section StepMem
variable (r : Rule edge p i) (a : Built edge s p r.left.L) (b : Built edge s p r.left.R)
  (c : Built edge s p r.right.L) (d : Built edge s p r.right.R)

@[simp] theorem mem_seeds_step {k : A} : k ∈ (step r a b c d).seeds ↔
    k ∈ a.seeds ∨ k ∈ b.seeds ∨ k ∈ c.seeds ∨ k ∈ d.seeds := by
  classical simp only [seeds, Finset.mem_union]

@[simp] theorem mem_events_step {e : J} : e ∈ (step r a b c d).events ↔
    e = r.left.event ∨ e = r.right.event ∨ e ∈ a.events ∨ e ∈ b.events ∨
      e ∈ c.events ∨ e ∈ d.events := by
  classical simp only [events, Finset.mem_insert, Finset.mem_union]
end StepMem

@[simp] theorem mem_seedLabels (t : Built edge s p i) {j : I} :
    j ∈ t.seedLabels ↔ ∃ a ∈ t.seeds, s a = j := by classical exact Finset.mem_image

theorem mem_labels (t : Built edge s p i) {j : I} :
    j ∈ t.labels ↔ j ∈ t.seedLabels ∨ ∃ e ∈ t.events, ∃ k, edge e k = j := by
  classical simp only [labels, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and]

theorem mem_seedLabelsFor {B : Type*} {out : B → I} (T : Finset B)
    (tree : (b : B) → Built edge s p (out b)) {j : I} :
    j ∈ seedLabelsFor T tree ↔ ∃ b ∈ T, j ∈ (tree b).seedLabels := by
  classical exact Finset.mem_biUnion

theorem mem_eventsFor {B : Type*} {out : B → I} (T : Finset B)
    (tree : (b : B) → Built edge s p (out b)) {e : J} :
    e ∈ eventsFor T tree ↔ ∃ b ∈ T, e ∈ (tree b).events := by
  classical exact Finset.mem_biUnion

end Built
end
end Erdos101.Ruler
