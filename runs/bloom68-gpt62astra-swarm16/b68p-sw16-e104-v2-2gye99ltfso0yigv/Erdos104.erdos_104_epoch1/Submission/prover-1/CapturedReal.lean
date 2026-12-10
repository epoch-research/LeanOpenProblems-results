import Submission.FixedCapture
import Submission.LiftCapture
import Submission.GermPatches
import Submission.MobileGerm

/-! Physical Cartesian diagrams in the single field of a persistent capture.
The rank-grid locations and paths play no role in the coordinate readout. -/
noncomputable section
namespace Erdos104.CapturedReal
open Filter Finset
open scoped Classical

abbrev Plane (R : Type*) := R × R

def sqDist {R : Type*} [Ring R] (a b : Plane R) : R := (a.1-b.1)^2 + (a.2-b.2)^2

def det {R : Type*} [Ring R] (a b c : Plane R) : R :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def normSq {R : Type*} [Ring R] (a : Plane R) : R := a.1^2 + a.2^2

/-- Cramer's rule for the two perpendicular bisectors; the denominator is
certified nonzero on three distinct sites of a real unit star below. -/
def circumcenter {R : Type*} [Field R] (a b c : Plane R) : Plane R :=
  (((normSq b - normSq a)*(c.2-a.2) - (normSq c - normSq a)*(b.2-a.2))/(2*det a b c),
   ((b.1-a.1)*(normSq c - normSq a) - (c.1-a.1)*(normSq b - normSq a))/(2*det a b c))

section Geometry
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sqDist_comm (a b : Plane R) : sqDist a b = sqDist b a := by unfold sqDist; ring

theorem sqDist_ne {b a : Plane R} (h : b ≠ a) : sqDist b a ≠ 0 := by
  intro he
  obtain ⟨hx,hy⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he
  exact h (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)))

private lemma proportional {x y u v : R} (h : x ≠ 0 ∨ y ≠ 0) (hd : x*v-y*u=0) :
    ∃ t : R, u=t*x ∧ v=t*y := by
  rcases h with hx | hy
  · refine ⟨u/x, (div_mul_cancel₀ _ hx).symm, ?_⟩; field_simp; linear_combination hd
  · refine ⟨v/y, ?_, (div_mul_cancel₀ _ hy).symm⟩; field_simp; linear_combination -hd

/-- No collinearity assumption: restricting the circle equation to the line
`a+t*(b-a)` gives `t*(t-1)*sqDist b a=0`. This works in non-Archimedean ordered fields. -/
theorem det_ne_of_unit {q a b c : Plane R} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : sqDist a q=1) (hb : sqDist b q=1) (hc : sqDist c q=1) : det a b c ≠ 0 := by
  intro hd
  obtain ⟨t,hx,hy⟩ := proportional (x := b.1-a.1) (y := b.2-a.2) (u := c.1-a.1) (v := c.2-a.2)
    (by by_contra! h; exact ab.symm (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))) hd
  have hline (v : Plane R) (hv : sqDist v q=1) :
      (v.1-a.1)^2 + (v.2-a.2)^2 = 2*((q.1-a.1)*(v.1-a.1)+(q.2-a.2)*(v.2-a.2)) := by
    unfold sqDist at hv ha; linear_combination hv - ha
  have h := hline c hc
  rw [hx,hy] at h
  have hz : t*(t-1)*sqDist b a=0 := by
    unfold sqDist; linear_combination h - t * hline b hb
  have ht := (mul_eq_zero.mp hz).resolve_right (sqDist_ne ab.symm)
  rcases mul_eq_zero.mp ht with ht | ht
  · subst t; exact ac (Prod.ext (by linarith only [hx]) (by linarith only [hy]))
  · have ht' := sub_eq_zero.mp ht; subst t
    exact bc (Prod.ext (by linarith only [hx]) (by linarith only [hy]))

theorem eq_circumcenter {q a b c : Plane R} (hd : det a b c ≠ 0)
    (hb : sqDist b q = sqDist a q) (hc : sqDist c q = sqDist a q) : q = circumcenter a b c := by
  have h2 : 2*det a b c ≠ 0 := mul_ne_zero (by norm_num) hd
  unfold sqDist at hb hc
  apply Prod.ext <;> apply (eq_div_iff h2).mpr <;> unfold det normSq
  · linear_combination (b.2-a.2)*hc - (c.2-a.2)*hb
  · linear_combination (c.1-a.1)*hb - (b.1-a.1)*hc

theorem eq_circumcenter_of_unit {q a b c : Plane R} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : sqDist a q=1) (hb : sqDist b q=1) (hc : sqDist c q=1) : q = circumcenter a b c :=
  eq_circumcenter (det_ne_of_unit ab ac bc ha hb hc) (hb.trans ha.symm) (hc.trans ha.symm)

theorem existsUnique_unit {q a b c : Plane R} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : sqDist a q=1) (hb : sqDist b q=1) (hc : sqDist c q=1) :
    ∃! z, sqDist a z=1 ∧ sqDist b z=1 ∧ sqDist c z=1 :=
  ⟨q,⟨ha,hb,hc⟩,fun _ h => (eq_circumcenter_of_unit ab ac bc h.1 h.2.1 h.2.2).trans
    (eq_circumcenter_of_unit ab ac bc ha hb hc).symm⟩

/-- Membership, **for the original center** and in the supplied field (not its algebraic closure). -/
theorem center_mem (B : IntermediateField ℚ R) {q a b c : Plane R}
    (aB : a.1 ∈ B ∧ a.2 ∈ B) (bB : b.1 ∈ B ∧ b.2 ∈ B) (cB : c.1 ∈ B ∧ c.2 ∈ B)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : sqDist a q=1) (hb : sqDist b q=1) (hc : sqDist c q=1) :
    q.1 ∈ B ∧ q.2 ∈ B := by
  rw [eq_circumcenter_of_unit ab ac bc ha hb hc]; dsimp [circumcenter,det,normSq]; simp only [sq, show (2:R) = 1+1 by ring]
  constructor <;> repeat' first | exact aB.1 | exact aB.2 | exact bB.1 | exact bB.2 | exact cB.1 | exact cB.2
                                | exact B.one_mem | apply B.div_mem | apply B.mul_mem | apply B.sub_mem
                                | apply B.add_mem

/-- Distinct physical centers give the pair cap, without any incidence graph hypothesis. -/
theorem common_bar_cap {M : Type*} (S : Finset M) (q : M → Plane R) (inj : Set.InjOn q S)
    {v w : Plane R} (hne : v ≠ w) (h : ∀ e ∈ S, sqDist v (q e)=1 ∧ sqDist w (q e)=1) : S.card ≤ 2 := by
  by_contra! big
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp big
  have unique (p : Plane R) (hp : ∀ e ∈ S, sqDist p (q e)=1) : p = circumcenter (q a) (q b) (q c) :=
    eq_circumcenter_of_unit (fun hh => ab (inj ha hb hh)) (fun hh => ac (inj ha hc hh))
      (fun hh => bc (inj hb hc hh)) ((sqDist_comm ..).trans (hp a ha))
      ((sqDist_comm ..).trans (hp b hb)) ((sqDist_comm ..).trans (hp c hc))
  exact hne ((unique v fun e he => (h e he).1).trans (unique w fun e he => (h e he).2).symm)
end Geometry

/-- A finite diagram of *points*, not a function model taken up to genericity.
Only designated slots are counted; other true polynomial relations have not been discarded. -/
structure CapturedDiagram (B : Type*) [Field B] [CharZero B] where
  sites : Finset (Plane B)
  centers : Finset (Plane B)
  slot : ↥centers → Fin 3 → Plane B
  site_mem : ∀ e j, slot e j ∈ sites
  distinct : ∀ e, Function.Injective (slot e)
  bars : ∀ e j, sqDist (slot e j) e.val = 1
  mobile : ∀ e j k, j ≠ k → Transcendental ℚ (sqDist (slot e j) (slot e k))

namespace CapturedDiagram
variable {B : Type*} [Field B] [CharZero B] (d : CapturedDiagram B)

def support (e : ↥d.centers) : Finset (Plane B) := univ.image (d.slot e)

@[simp] theorem mem_support {v : Plane B} {e : ↥d.centers} : v ∈ d.support e ↔ ∃ j, d.slot e j=v := by
  simp [support]

@[simp] theorem card_support (e : ↥d.centers) : (d.support e).card=3 := by
  rw [support,card_image_of_injective _ (d.distinct e)]; decide

theorem support_sub (e : ↥d.centers) : d.support e ⊆ d.sites := by
  intro v hv; obtain ⟨j,rfl⟩ := d.mem_support.mp hv; exact d.site_mem _ _

def starsAt (v : Plane B) : Finset ↥d.centers := univ.filter fun e => v ∈ d.support e

@[simp] theorem mem_starsAt {v : Plane B} {e : ↥d.centers} : e ∈ d.starsAt v ↔ ∃ j, d.slot e j=v := by
  simp [starsAt]

theorem pair_cap [LinearOrder B] [IsStrictOrderedRing B] {v w : Plane B} (h : v ≠ w) :
    ((d.starsAt v) ∩ (d.starsAt w)).card ≤ 2 := by
  apply common_bar_cap _ Subtype.val Subtype.val_injective.injOn h
  intro e he; obtain ⟨⟨j,rfl⟩,⟨k,rfl⟩⟩ := (mem_inter.mp he).imp (d.mem_starsAt.mp) (d.mem_starsAt.mp)
  exact ⟨d.bars e j,d.bars e k⟩
end CapturedDiagram

/-- Data needed by the slow-star count, independent of the chart's indexing types.
For ordinate `m`, the width is `b*2^(J m)`. The diagram need not be nested:
only the field, the *actual points* in the pin pool, and the constants are fixed. -/
structure RawTower (B : Type*) [Field B] [CharZero B] (κ L a : ℝ) (b nPins : ℕ) where
  pins : Finset (Plane B)
  enough : nPins ≤ pins.card
  J : ℕ → ℕ
  late : ∀ m, m ≤ J m
  diagram : ℕ → CapturedDiagram B
  pins_sub : ∀ m, pins ⊆ (diagram m).sites
  mass : ∀ m, a*2^(J m) ≤ (diagram m).sites.card
  cap : ∀ m, ((diagram m).sites.card:ℝ) ≤ L*(b*2^(J m) : ℕ)
  degree : ∀ m v, v ∈ (diagram m).sites → κ*(b*2^(J m) : ℕ) ≤ ((diagram m).starsAt v).card

open ChooseRoot RootPrep GermPatches LiftCapture FixedCapture ExpandTile
variable {ι E V : Type*} {N : ι → ℕ} {C : ℕ} {K δ c : ℝ} {u : Ultrafilter ι}
  {D : (i : ι) → Chart E V (N i) C K} {time : ι → V → E → ℕ} {p : Constants C K δ c}

/-- The positions and centers of *this* drawing. In a Cartesian chart both position
maps may be `id`. No injectivity off the genuine finite domains is required. -/
structure Slice {n : ℕ} (D : Chart E V n C K) (pos : Coord V) (q : Coord E) (w : E → Fin 3 → V) : Prop where
  site_inj : Set.InjOn pos D.sites
  center_inj : Set.InjOn q D.H
  supp_eq : ∀ e ∈ D.H, D.supp e = univ.image (w e)
  slots_inj : ∀ e ∈ D.H, Function.Injective (w e)
  unit : ∀ e ∈ D.H, ∀ j, sqDist (pos (w e j)) (q e)=1

structure Original (u : Ultrafilter ι) (D : (i : ι) → Chart E V (N i) C K) where
  pos : ι → Coord V
  center : ι → Coord E
  slot : ι → E → Fin 3 → V
  physical : ∀ᶠ i in u, Slice (D i) (pos i) (center i) (slot i)

namespace Slice
variable {n : ℕ} {d : Chart E V n C K} {pos : Coord V} {q : Coord E} {w : E → Fin 3 → V} (h : Slice d pos q w)
include h

theorem mem_supp {e : E} (he : e ∈ d.H) {v : V} : v ∈ d.supp e ↔ ∃ j, w e j=v := by simp [h.supp_eq e he]

theorem arity (e : E) (he : e ∈ d.H) : (d.supp e).card ≤ 3 := by
  rw [h.supp_eq e he]; exact card_image_le.trans (by decide)

theorem pairs (v : V) (hv : v ∈ d.sites) (w' : V) (hw : w' ∈ d.sites) (hvw : w' ≠ v) :
    ((pairMarks d.H d.supp v w').card:ℝ) ≤ 2 := by
  have hn : pos v ≠ pos w' := fun hh => hvw (h.site_inj hv hw hh).symm
  suffices (pairMarks d.H d.supp v w').card ≤ 2 by exact_mod_cast this
  apply common_bar_cap _ q (h.center_inj.mono (filter_subset ..)) hn
  intro e he; obtain ⟨hem,hv',hw'⟩ := mem_filter.mp he
  obtain ⟨j,rfl⟩ := (h.mem_supp hem).mp hv'; obtain ⟨k,rfl⟩ := (h.mem_supp hem).mp hw'
  exact ⟨h.unit e hem j,h.unit e hem k⟩
end Slice

variable (F : PrepFamily u D time p) (A : Original u D) {s J : ℕ}

/-- Read the two original coordinates, not grid `loc` or path time. -/
def readPt {X : Type*} (w : Ultrafilter F.Index) (f : ι → Coord X) (x : Point w X) : Plane (Point w ℝ) :=
  (eval w (fun z t => (f z.1 t).1) x, eval w (fun z t => (f z.1 t).2) x)

def label (w : Ultrafilter F.Index) (e : Point w E) (j : Fin 3) : Point w V :=
  eval w (fun z t => A.slot z.1 t j) e

abbrev TrueSite (w : Ultrafilter F.Index) := test w (fun z v => v ∈ (D z.1).sites)

private theorem read_inj {X : Type*} (w : Ultrafilter F.Index) (proj : Tendsto (Sigma.fst : F.Index → ι) w u)
    (f : ι → Coord X) (S : ι → Finset X) (h : ∀ᶠ i in u, Set.InjOn (f i) (S i)) :
    Set.InjOn (readPt F w f) {x | test w (fun z t => t ∈ S z.1) x} := by
  intro x hx y hy he
  induction x using Germ.inductionOn with | h x =>
    induction y using Germ.inductionOn with | h y =>
      have h1 := (germ_eq_iff w).mp (congrArg Prod.fst he)
      have h2 := (germ_eq_iff w).mp (congrArg Prod.snd he)
      apply (germ_eq_iff w).mpr; filter_upwards [proj.eventually h,
          (show ∀ᶠ z in w, x z ∈ S z.1 from hx),(show ∀ᶠ z in w, y z ∈ S z.1 from hy),h1,h2]
        with z hz hX hY h1 h2
      exact hz hX hY (Prod.ext h1 h2)

section Transfer
variable (w : Ultrafilter F.Index) (proj : Tendsto (Sigma.fst : F.Index → ι) w u)
include proj

theorem read_site_inj : Set.InjOn (readPt F w A.pos) {x | TrueSite F w x} :=
  read_inj F w proj _ _ (A.physical.mono fun _ hi => hi.site_inj)

theorem read_center_inj : Set.InjOn (readPt F w A.center) {x | TrueMark F w x} :=
  read_inj F w proj _ _ (A.physical.mono fun _ hi => hi.center_inj)

/-- Exact fiber of each genuine mark, even outside a captured patch. There are no
unrecorded fourth slots and no invented labels from choosing representatives. -/
theorem mem_fiber_iff {e : Point w E} (he : TrueMark F w e) {v : Point w V} :
    v ∈ GermPatches.fiber w (sup F) e ↔ ∃ j, label F A w e j=v := by
  induction e using Germ.inductionOn with | h e =>
    induction v using Germ.inductionOn with | h v =>
      have he' : ∀ᶠ z in w, e z ∈ (D z.1).H := he
      have H := (proj.eventually A.physical).and he'
      have hb : Bounded w (fun z => sup F z (e z)) := ⟨3,H.mono fun _ hh => hh.1.arity _ hh.2⟩
      rw [fiber_germ,mem_lift hb]; change _ ↔ ∃ j, germ w (fun z => A.slot z.1 (e z) j) = germ w v
      simp only [germ_eq_iff]
      exact (eventually_congr (H.mono fun z hh => hh.1.mem_supp (v := v z) hh.2)).trans
        Ultrafilter.eventually_exists_iff

theorem label_true {e : Point w E} (he : TrueMark F w e) (j : Fin 3) : TrueSite F w (label F A w e j) := by
  induction e using Germ.inductionOn with | h e =>
    have he' : ∀ᶠ z in w, e z ∈ (D z.1).H := he
    exact ((proj.eventually A.physical).and he').mono fun z hh =>
      ((D z.1).genuine _ hh.2 _ ((hh.1.mem_supp hh.2).mpr ⟨j,rfl⟩)).1

theorem label_inj {e : Point w E} (he : TrueMark F w e) : Function.Injective (label F A w e) := by
  induction e using Germ.inductionOn with | h e =>
    intro j k h
    have H := (germ_eq_iff w).mp h
    have he' : ∀ᶠ z in w, e z ∈ (D z.1).H := he
    obtain ⟨z,hh,hm,hh'⟩ := ((proj.eventually A.physical).and (he'.and H)).exists
    exact hh.slots_inj _ hm hh'

theorem read_bar {e : Point w E} (he : TrueMark F w e) (j : Fin 3) :
    sqDist (readPt F w A.pos (label F A w e j)) (readPt F w A.center e)=1 := by
  induction e using Germ.inductionOn with | h e =>
    have he' : ∀ᶠ z in w, e z ∈ (D z.1).H := he
    exact (germ_eq_iff w).mpr <| ((proj.eventually A.physical).and he').mono fun _ hh => hh.1.unit _ hh.2 j

end Transfer

/-- Input to the field readout. `mobile_of_menu` discharges it from the actual
finitary menus (whose exhaustion parameter need not be the chart size `N`). -/
def Mobile : Prop := ∀ (w : Ultrafilter F.Index), Tendsto (Sigma.fst : F.Index → ι) w u →
  ∀ (e : Point w E), TrueMark F w e → ∀ j k : Fin 3, j ≠ k →
    Transcendental ℚ (sqDist (readPt F w A.pos (label F A w e j)) (readPt F w A.pos (label F A w e k)))

theorem mobile_of_menu {m : ι → ℕ} (hm : Tendsto m u atTop)
    (avoid : ∀ᶠ i in u, ∀ e ∈ (D i).H, ∀ j k : Fin 3, j ≠ k →
      sqDist (A.pos i (A.slot i e j)) (A.pos i (A.slot i e k)) ∉ MobileGerm.algMenu (m i)) : Mobile F A := by
  intro w proj e he j k hjk
  induction e using Germ.inductionOn with | h e =>
    have he' : ∀ᶠ z in w, e z ∈ (D z.1).H := he
    exact MobileGerm.transcendental_of_avoid_algMenu (hm.comp proj) <|
      ((proj.eventually avoid).and he').mono fun _ hh => hh.1 _ hh.2 j k hjk

section Restrict
variable {R : Type*} [Field R] [CharZero R] (B : IntermediateField ℚ R)

def valPt (x : Plane B) : Plane R := (x.1.val,x.2.val)

theorem valPt_injective : Function.Injective (valPt B) := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- One total reader for all levels. The off-field default is never used on a certified point. -/
def inField (x : Plane R) : Plane B :=
  (if h : x.1 ∈ B then ⟨x.1,h⟩ else 0, if h : x.2 ∈ B then ⟨x.2,h⟩ else 0)

theorem val_inField {x : Plane R} (h : x.1 ∈ B ∧ x.2 ∈ B) : valPt B (inField B x)=x := by
  simp [valPt,inField,h.1,h.2]

@[simp] theorem inField_val (x : Plane B) : inField B (valPt B x)=x := by
  apply valPt_injective; exact val_inField _ ⟨x.1.property,x.2.property⟩

@[simp] theorem val_sqDist (x y : Plane B) : (↑(sqDist x y) : R)=sqDist (valPt B x) (valPt B y) := rfl
end Restrict

abbrev atB {X : Type*} {w : Ultrafilter F.Index} (B : IntermediateField ℚ (Point w ℝ))
    (f : ι → Coord X) (v : Point w X) := inField B (readPt F w f v)

variable (T : F.Lift s) {B : IntermediateField ℚ (Point T.w ℝ)}
  (G : Patch T J (Over F A.pos T.w B))

/-- Precisely the internal original top marks; no choice of a realization of `B` at a real index. -/
abbrev marks := internal (lift T.w (top F J)) (GermPatches.fiber T.w (sup F)) G.sites

theorem true_internal (hJ : J ∈ T.tops) {e : Point T.w E} (he : e ∈ marks F A T G) : TrueMark F T.w e := by
  induction e using Germ.inductionOn with | h e =>
    exact ((mem_lift (top_mark_bound T hJ) e).mp (mem_internal.mp he).1).mono
      fun z hz => F.sub z.1 (mem_filter.mp hz).1

theorem true_site (hJ : J ∈ T.tops) {v : Point T.w V} (hv : v ∈ G.sites) : TrueSite F T.w v := by
  let M := p.L*(width F J : ℝ)
  have hb : Bounded T.w (topV F J) := ⟨⌈M⌉₊,(top_site_cap T hJ).mono fun _ hz => Nat.cast_le.mp (hz.trans (Nat.le_ceil M))⟩
  induction v using Germ.inductionOn with | h v =>
    apply ((mem_lift hb v).mp (G.within hv)).mono
    intro z hz; obtain ⟨e,he,hv'⟩ := mem_biUnion.mp hz
    exact ((D z.1).genuine e (F.sub z.1 (mem_filter.mp he).1) _ hv').1

theorem label_mem {e : Point T.w E} (hJ : J ∈ T.tops) (he : e ∈ marks F A T G) (j : Fin 3) :
    label F A T.w e j ∈ G.sites :=
  (mem_internal.mp he).2 ((mem_fiber_iff F A T.w T.tendsto_fst (true_internal F A T G hJ he)).mpr ⟨j,rfl⟩)

theorem read_label_inj {e : Point T.w E} (he : TrueMark F T.w e) :
    Function.Injective (fun j => readPt F T.w A.pos (label F A T.w e j)) := by
  intro j k h; exact label_inj F A T.w T.tendsto_fst he (read_site_inj F A T.w T.tendsto_fst
    (label_true F A T.w T.tendsto_fst he j) (label_true F A T.w T.tendsto_fst he k) h)

theorem original_center_over (hJ : J ∈ T.tops) {e : Point T.w E} (he : e ∈ marks F A T G) :
    (readPt F T.w A.center e).1 ∈ B ∧ (readPt F T.w A.center e).2 ∈ B := by
  let x j := readPt F T.w A.pos (label F A T.w e j)
  have H := true_internal F A T G hJ he
  have pure (j : Fin 3) : (x j).1 ∈ B ∧ (x j).2 ∈ B := G.pure _ (label_mem F A T G hJ he j)
  have inj := read_label_inj F A T H
  exact center_mem B (pure 0) (pure 1) (pure 2) (inj.ne (by decide : (0:Fin 3) ≠ 1))
    (inj.ne (by decide : (0:Fin 3) ≠ 2)) (inj.ne (by decide : (1:Fin 3) ≠ 2))
    (read_bar F A T.w T.tendsto_fst H 0) (read_bar F A T.w T.tendsto_fst H 1) (read_bar F A T.w T.tendsto_fst H 2)

/-- Point-for-point certificate, including the association of each ordered slot to its
original star. These equalities allow substitution in *any* relation on the original coordinates. -/
structure Realization (d : CapturedDiagram B) where
  site : ↥G.sites ≃ ↥d.sites
  center : ↥(marks F A T G) ≃ ↥d.centers
  site_read : ∀ v, valPt B (site v).val = readPt F T.w A.pos v.val
  center_read : ∀ e, valPt B (center e).val = readPt F T.w A.center e.val
  slot_read : ∀ e j, valPt B (d.slot (center e) j) = readPt F T.w A.pos (label F A T.w e.val j)

private def onImage {X Y : Type*} [DecidableEq Y] (S : Finset X) (f : X → Y) (h : Set.InjOn f S) : ↥S ≃ ↥(S.image f) :=
  Equiv.ofBijective (fun x => ⟨f x.val,mem_image_of_mem f x.property⟩)
    ⟨fun x y eq => Subtype.ext (h x.property y.property (congrArg Subtype.val eq)), by
      rintro ⟨y,hy⟩; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact ⟨⟨x,hx⟩,rfl⟩⟩

/-- Read a patch in its *supplied* field B, not a field re-generated for this J. -/
theorem realize (hJ : J ∈ T.tops) (mob : Mobile F A) :
    ∃ d : CapturedDiagram B, Nonempty (Realization F A T G d) := by
  let pos := atB F B A.pos
  let q := atB F B A.center
  let Z := marks F A T G
  have hp (v) (hv : v ∈ G.sites) : valPt B (pos v) = readPt F T.w A.pos v := val_inField B (G.pure v hv)
  have hq (e) (he : e ∈ Z) : valPt B (q e) = readPt F T.w A.center e := val_inField B (original_center_over F A T G hJ he)
  have posInj : Set.InjOn pos G.sites := by
    intro v hv v' hv' eq; apply read_site_inj F A T.w T.tendsto_fst (true_site F A T G hJ hv) (true_site F A T G hJ hv')
    rw [← hp _ hv,← hp _ hv',eq]
  have qInj : Set.InjOn q Z := by
    intro e he e' he' eq; apply read_center_inj F A T.w T.tendsto_fst (true_internal F A T G hJ he) (true_internal F A T G hJ he')
    rw [← hq _ he,← hq _ he',eq]
  let ep := onImage G.sites pos posInj
  let eq := onImage Z q qInj
  let slot (e : ↥(Z.image q)) (j : Fin 3) := pos (label F A T.w (eq.symm e).val j)
  have labelIn (e : ↥(Z.image q)) (j : Fin 3) := label_mem F A T G hJ (eq.symm e).property j
  have slotRead (e : ↥(Z.image q)) (j : Fin 3) : valPt B (slot e j)=readPt F T.w A.pos (label F A T.w (eq.symm e).val j) := hp _ (labelIn e j)
  have qRead (e : ↥(Z.image q)) : valPt B e.val = readPt F T.w A.center (eq.symm e).val := by
    calc _ = valPt B (eq (eq.symm e)).val := by rw [eq.apply_symm_apply]
         _ = _ := hq _ (eq.symm e).property
  let d : CapturedDiagram B := {
    sites := G.sites.image pos, centers := Z.image q, slot := slot
    site_mem := fun e j => mem_image_of_mem pos (labelIn e j)
    distinct := fun e j k h => label_inj F A T.w T.tendsto_fst (true_internal F A T G hJ (eq.symm e).property)
      (posInj (labelIn e j) (labelIn e k) h)
    bars := by
      intro e j; apply Subtype.val_injective; rw [val_sqDist,slotRead,qRead]
      exact read_bar F A T.w T.tendsto_fst (true_internal F A T G hJ (eq.symm e).property) j
    mobile := by
      intro e j k hjk; apply (isAlgebraic_algHom_iff B.val Subtype.val_injective).not.mp
      change Transcendental ℚ (↑(sqDist (slot e j) (slot e k)) : Point T.w ℝ)
      rw [val_sqDist,slotRead,slotRead]
      exact mob T.w T.tendsto_fst _ (true_internal F A T G hJ (eq.symm e).property) j k hjk }
  refine ⟨d,⟨ep,eq,fun v => hp _ v.property,fun e => hq _ e.property,?_⟩⟩
  intro e j; exact (slotRead (eq e) j).trans (by rw [eq.symm_apply_apply])

namespace Realization
variable {F A T G} {d : CapturedDiagram B} (r : Realization F A T G d)
include r

@[simp] theorem site_atB (v : ↥G.sites) : (r.site v).val=atB F B A.pos v.val := by
  rw [atB,← r.site_read,inField_val]

theorem sites_eq : d.sites=G.sites.image (atB F B A.pos) := by
  ext x; constructor
  · intro hx; obtain ⟨v,he⟩ := r.site.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨v.val,v.property, (r.site_atB v).symm.trans (congrArg Subtype.val he)⟩
  · intro hx; obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rw [← r.site_atB ⟨v,hv⟩]; exact (r.site _).property

theorem card_sites : d.sites.card=G.sites.card := by simpa using Fintype.card_congr r.site.symm

theorem card_centers : d.centers.card=(marks F A T G).card := by simpa using Fintype.card_congr r.center.symm

theorem slot_eq_iff (hJ : J ∈ T.tops) (e : ↥(marks F A T G)) (j : Fin 3) (v : ↥G.sites) :
    d.slot (r.center e) j = (r.site v).val ↔ label F A T.w e.val j = v.val := by
  rw [← (valPt_injective B).eq_iff,r.slot_read,r.site_read]
  exact ⟨fun h => read_site_inj F A T.w T.tendsto_fst
    (label_true F A T.w T.tendsto_fst (true_internal F A T G hJ e.property) j) (true_site F A T G hJ v.property) h,
    fun h => congrArg _ h⟩

theorem incident_iff (hJ : J ∈ T.tops) (e : ↥(marks F A T G)) (v : ↥G.sites) :
    r.center e ∈ d.starsAt (r.site v).val ↔ v.val ∈ GermPatches.fiber T.w (sup F) e.val := by
  rw [d.mem_starsAt,mem_fiber_iff F A T.w T.tendsto_fst (true_internal F A T G hJ e.property)]
  exact exists_congr fun j => r.slot_eq_iff hJ e j v

/-- Equality of original and readout degrees, not just a lower bound on a set of functions. -/
theorem degree_eq (hJ : J ∈ T.tops) (v : ↥G.sites) :
    (d.starsAt (r.site v).val).card = (incident (lift T.w (top F J)) (GermPatches.fiber T.w (sup F)) G.sites v.val).card := by
  symm; refine card_bij (fun e he => r.center ⟨e,(mem_filter.mp he).1⟩) (fun e he => ?_) (fun a ha b hb eq => ?_) ?_
  · exact (r.incident_iff hJ _ v).mpr (mem_filter.mp he).2
  · exact congrArg Subtype.val (r.center.injective eq)
  · intro b hb; obtain ⟨e,rfl⟩ := r.center.surjective b
    exact ⟨e.val,mem_filter.mpr ⟨e.property,(r.incident_iff hJ e v).mp hb⟩,rfl⟩
end Realization

/-- The patch, label pool and point identifications are retained at *every* standard
ordinate. This also allows other estimates on true original subsketches to be restricted later. -/
structure Witness {nPins : ℕ} (S : RawTower B p.κ p.L p.a p.B nPins) where
  pinLabels : Finset (Point T.w V)
  pool_eq : S.pins = pinLabels.image (atB F B A.pos)
  good : ∀ m, S.J m ∈ T.tops
  patch : ∀ m, Patch T (S.J m) (Over F A.pos T.w B)
  fixed : ∀ m, pinLabels ⊆ (patch m).sites
  actual : ∀ m, Realization F A T (patch m) (S.diagram m)

/-- Main handoff: a single ordered germ field, a single f.g. subfield, and a single
finite pin pool for the whole tower. The number of required pins can depend on all
the already fixed constants. The mixed law is an input, not a result of this construction. -/
theorem persistent (sparse : SparseCharts F A.pos) (mob : Mobile F A) (nPins : ℕ) :
    ∃ (s : ℕ) (T : F.Lift s) (B : IntermediateField ℚ (Point T.w ℝ)), B.FG ∧
      ∃ S : RawTower B p.κ p.L p.a p.B nPins, Nonempty (Witness F A T S) := by
  obtain ⟨s,T,B,P,hB,hP,late⟩ := FixedCapture.persistent F A.pos sparse nPins
    (A.physical.mono fun _ h => h.arity) (A.physical.mono fun _ h => h.pairs)
  choose J good ge G sub using late
  choose d hd using fun m => realize F A T (G m) (good m) mob
  let r m := (hd m).some
  have inP : Set.InjOn (atB F B A.pos) P := by
    intro v hv w hw h
    let v' : ↥(G 0).sites := ⟨v,sub 0 hv⟩
    let w' : ↥(G 0).sites := ⟨w,sub 0 hw⟩
    have e : (r 0).site v' = (r 0).site w' := Subtype.ext <| by simpa only [Realization.site_atB] using h
    exact congrArg Subtype.val ((r 0).site.injective e)
  let S : RawTower B p.κ p.L p.a p.B nPins := {
    pins := P.image (atB F B A.pos), enough := (card_image_of_injOn inP).symm ▸ hP
    J := J, late := ge, diagram := d
    pins_sub := fun m => (r m).sites_eq ▸ image_subset_image (sub m)
    mass := fun m => (r m).card_sites.symm ▸ (G m).mass
    cap := fun m => (r m).card_sites.symm ▸ Patch.card_cap T (G m) (good m)
    degree := by
      intro m v hv; obtain ⟨x,eq⟩ := (r m).site.surjective ⟨v,hv⟩
      have he : ((r m).site x).val=v := congrArg Subtype.val eq
      rw [←he,(r m).degree_eq (good m)]; exact (G m).degrees _ x.property }
  exact ⟨s,T,B,hB,S,⟨P,rfl,good,G,sub,r⟩⟩

namespace Realization
variable {F A T G} {d : CapturedDiagram B} (r : Realization F A T G d)

def origin : ↥d.centers ↪ Point T.w E := r.center.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem origin_mem (b : ↥d.centers) : r.origin b ∈ marks F A T G := (r.center.symm b).property

theorem support_image (hJ : J ∈ T.tops) (b : ↥d.centers) :
    (GermPatches.fiber T.w (sup F) (r.origin b)).image (atB F B A.pos) = d.support b := by
  have slot (j : Fin 3) : d.slot b j = atB F B A.pos (label F A T.w (r.origin b) j) := by
    have he := congrArg (inField B) (r.slot_read (r.center.symm b) j)
    change d.slot b j = inField B (readPt F T.w A.pos (label F A T.w (r.center.symm b).val j))
    simpa only [inField_val,Equiv.apply_symm_apply] using he
  ext v; rw [d.mem_support]; constructor
  · intro hv; obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨j,rfl⟩ := (mem_fiber_iff F A T.w T.tendsto_fst (true_internal F A T G hJ (r.origin_mem b))).mp hx
    exact ⟨j,slot j⟩
  · rintro ⟨j,rfl⟩; rw [slot]
    exact mem_image_of_mem _ ((mem_fiber_iff F A T.w T.tendsto_fst (true_internal F A T G hJ (r.origin_mem b))).mpr ⟨j,rfl⟩)

/-- Any subset, and its entire participating site union, have their original size. -/
theorem participants_card (hJ : J ∈ T.tops) (H : Finset ↥d.centers) :
    ((H.map r.origin).biUnion (GermPatches.fiber T.w (sup F))).card = (H.biUnion d.support).card := by
  let Y := (H.map r.origin).biUnion (GermPatches.fiber T.w (sup F))
  have sub : Y ⊆ G.sites := by
    intro v hv; obtain ⟨z,hz,h⟩ := mem_biUnion.mp hv; obtain ⟨b,_,rfl⟩ := mem_map.mp hz
    exact (mem_internal.mp (r.origin_mem b)).2 h
  have hinj : Set.InjOn (atB F B A.pos) Y := by
    intro v hv w hw eq
    exact congrArg Subtype.val (r.site.injective (a₁ := ⟨v,sub hv⟩) (a₂ := ⟨w,sub hw⟩) (Subtype.ext (by simpa only [r.site_atB] using eq)))
  change Y.card=_; rw [←card_image_of_injOn hinj]; congr 1
  ext v; simp only [Y,mem_image,mem_biUnion,Finset.mem_map]; constructor
  · rintro ⟨w,⟨_,⟨b,hb,rfl⟩,hw⟩,rfl⟩; exact ⟨b,hb,(r.support_image hJ b) ▸ mem_image_of_mem _ hw⟩
  · rintro ⟨b,hb,hv⟩; rw [← r.support_image hJ b] at hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv; exact ⟨w,⟨_,⟨b,hb,rfl⟩,hw⟩,rfl⟩

/-- Any field test on physical coordinates can be read on the original internal marks. -/
theorem mixed_card (hJ : J ∈ T.tops) (H : Finset ↥d.centers) (L : IntermediateField ℚ (Point T.w ℝ)) :
    (mixed H d.support (fun v => v.1.val ∈ L ∧ v.2.val ∈ L)).card =
    (mixed (H.map r.origin) (GermPatches.fiber T.w (sup F)) (Over F A.pos T.w L)).card := by
  let col (v : Plane B) := (valPt B v).1 ∈ L ∧ (valPt B v).2 ∈ L
  have hc (e : ↥d.centers) (v) (hv : v ∈ GermPatches.fiber T.w (sup F) (r.origin e)) :
      col (atB F B A.pos v) ↔ Over F A.pos T.w L v := by
    have eq := val_inField B (x := readPt F T.w A.pos v) (G.pure v ((mem_internal.mp (r.origin_mem e)).2 hv))
    dsimp only [col,atB]; rw [eq]; rfl
  have transport (e : ↥d.centers) : (∃ v ∈ d.support e, col v) ∧ (∃ v ∈ d.support e, ¬col v) ↔
      (∃ v ∈ GermPatches.fiber T.w (sup F) (r.origin e), Over F A.pos T.w L v) ∧
      (∃ v ∈ GermPatches.fiber T.w (sup F) (r.origin e), ¬Over F A.pos T.w L v) := by
    rw [←r.support_image hJ]; simp only [exists_mem_image]; constructor
    · rintro ⟨⟨v,hv,h⟩,⟨w,hw,k⟩⟩; exact ⟨⟨v,hv,(hc e v hv).mp h⟩,⟨w,hw,(hc e w hw).not.mp k⟩⟩
    · rintro ⟨⟨v,hv,h⟩,⟨w,hw,k⟩⟩; exact ⟨⟨v,hv,(hc e v hv).mpr h⟩,⟨w,hw,(hc e w hw).not.mpr k⟩⟩
  change (mixed H d.support col).card=_
  rw [←card_map r.origin]; congr 1; ext z
  simp only [Finset.mem_map,mem_mixed]; constructor
  · rintro ⟨b,⟨hb,h⟩,rfl⟩; exact ⟨⟨b,hb,rfl⟩,(transport b).mp h⟩
  · rintro ⟨⟨b,hb,rfl⟩,h⟩; exact ⟨b,⟨hb,(transport b).mpr h⟩,rfl⟩
end Realization

/-- The *same* qualitative modulus works simultaneously at every ordinate, for every
subfamily, field and capacity. The input is `SparseCharts`; this is only faithful transfer. -/
theorem Witness.sparse {nPins : ℕ} {S : RawTower B p.κ p.L p.a p.B nPins} (W : Witness F A T S)
    (law : SparseCharts F A.pos) (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ (m : ℕ)
    (H : Finset ↥(S.diagram m).centers) (L : IntermediateField ℚ (Point T.w ℝ)) (n : ℕ), M ≤ n →
    (H.biUnion (S.diagram m).support).card ≤ n →
    ((mixed H (S.diagram m).support (fun v => v.1.val ∈ L ∧ v.2.val ∈ L)).card:ℝ) ≤ ε*(n:ℝ)^2 := by
  obtain ⟨M,hM⟩ := law ε hε; refine ⟨M,?_⟩
  intro m H L n hn hc; let r := W.actual m
  rw [r.mixed_card (W.good m)]; apply hM T.w T.map_fst L _ n hn _ ((r.participants_card (W.good m) H).trans_le hc)
  intro e he; obtain ⟨b,_,rfl⟩ := mem_map.mp he
  exact true_internal F A T (W.patch m) (W.good m) (r.origin_mem b)

/-- Equivalent formulation internal to the fixed field B, directly usable after choosing
an intermediate subfield there. Choose the threshold *before* the subfield or the level. -/
theorem Witness.sparse_in_field {nPins : ℕ} {S : RawTower B p.κ p.L p.a p.B nPins} (W : Witness F A T S)
    (law : SparseCharts F A.pos) (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ (m : ℕ)
    (H : Finset ↥(S.diagram m).centers) (L : IntermediateField ℚ B) (n : ℕ), M ≤ n →
    (H.biUnion (S.diagram m).support).card ≤ n →
    ((mixed H (S.diagram m).support (fun v => v.1 ∈ L ∧ v.2 ∈ L)).card:ℝ) ≤ ε*(n:ℝ)^2 := by
  obtain ⟨M,hM⟩ := W.sparse F A T law ε hε; refine ⟨M,?_⟩
  intro m H L n hn hc
  have iff (x : B) : x.val ∈ L.map B.val ↔ x ∈ L := by
    change (∃ y ∈ L, Subtype.val y = x.val) ↔ x ∈ L
    exact ⟨fun ⟨y,hy,eq⟩ => Subtype.val_injective eq ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
  simpa only [iff] using hM m H (L.map B.val) n hn hc

namespace RawTower
variable {k : Type*} [Field k] [CharZero k] {κ L a : ℝ} {b nPins : ℕ} (S : RawTower k κ L a b nPins)

/-- Fixed *injectively* indexed pins in the physical plane. -/
def pin : Fin nPins ↪ Plane k :=
  ((Fin.castLEEmb S.enough).trans S.pins.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)

theorem pin_mem (m : ℕ) (i : Fin nPins) : S.pin i ∈ (S.diagram m).sites :=
  S.pins_sub m (S.pins.equivFin.symm (Fin.castLE S.enough i)).property

abbrev minDegree (m : ℕ) : ℕ := ⌈κ*(b*2^(S.J m) : ℕ)⌉₊

theorem minDegree_le (m : ℕ) (v : Plane k) (hv : v ∈ (S.diagram m).sites) :
    S.minDegree m ≤ ((S.diagram m).starsAt v).card := Nat.ceil_le.mpr (S.degree m v hv)

/-- The static ratio needed by the natural-number slow-star tally. In particular its
pin quota can be prescribed to `persistent` before choosing any of the fields. -/
theorem size_le_ratio (hκ : 0 < κ) (m : ℕ) : (S.diagram m).sites.card ≤ ⌈L/κ⌉₊ * S.minDegree m := by
  apply Nat.cast_le (α := ℝ) |>.mp; rw [Nat.cast_mul]; refine (S.cap m).trans ?_
  have h := (div_le_iff₀ hκ).mp (Nat.le_ceil (L/κ))
  calc L*↑(b*2^S.J m) ≤ (↑⌈L/κ⌉₊*κ)*↑(b*2^S.J m) := by gcongr
       _ = ↑⌈L/κ⌉₊*(κ*↑(b*2^S.J m)) := mul_assoc ..
       _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

theorem sites_unbounded (ha : 0<a) : Tendsto (fun m => (S.diagram m).sites.card) atTop atTop := by
  apply tendsto_atTop.mpr; intro n
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((n:ℝ)/a) (by norm_num : 1<(2:ℝ))
  filter_upwards [eventually_ge_atTop j] with m hm
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [div_lt_iff₀ ha,mul_comm] at hj
  exact hj.le.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hm.trans (S.late m))) ha.le).trans (S.mass m))
end RawTower

section Cartesian
variable {charts : (i : ι) → Chart (Plane ℝ) (Plane ℝ) (N i) C K}
  {clock : ι → Plane ℝ → Plane ℝ → ℕ} (family : PrepFamily u charts clock p)
  (slots : ι → Plane ℝ → Fin 3 → Plane ℝ)
  (support : ∀ i e, e ∈ (charts i).H → (charts i).supp e = univ.image (slots i e))
  (distinct : ∀ i e, e ∈ (charts i).H → Function.Injective (slots i e))
  (unit : ∀ i e, e ∈ (charts i).H → ∀ j, sqDist (slots i e j) e=1)

/-- Direct adapter for a prepared family indexed by the Cartesian centers themselves. -/
def cartesian : Original u charts where
  pos := fun _ => id
  center := fun _ => id
  slot := slots
  physical := Eventually.of_forall fun i => ⟨Function.injective_id.injOn,Function.injective_id.injOn,
    fun e he => (support i e he).trans (by ext; simp),distinct i,unit i⟩

/-- Handoff from the real chart supplier. `m` is the menu index (not necessarily
`N`); its divergence is pulled along the sigma-root projection in `mobile_of_menu`. -/
theorem cartesian_persistent (law : SparseCharts family (fun _ => id)) {m : ι → ℕ} (hm : Tendsto m u atTop)
    (avoid : ∀ᶠ i in u, ∀ e ∈ (charts i).H, ∀ j k : Fin 3, j ≠ k →
      sqDist (slots i e j) (slots i e k) ∉ MobileGerm.algMenu (m i)) (nPins : ℕ) :
    ∃ (s : ℕ) (T : family.Lift s) (B : IntermediateField ℚ (Point T.w ℝ)), B.FG ∧
      ∃ S : RawTower B p.κ p.L p.a p.B nPins,
        Nonempty (Witness family (cartesian (u := u) (charts := charts) slots support distinct unit) T S) :=
  let A := cartesian (u := u) (charts := charts) slots support distinct unit
  persistent family A law (mobile_of_menu family A hm avoid) nPins
end Cartesian

end Erdos104.CapturedReal
