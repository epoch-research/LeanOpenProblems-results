import Submission.E101.Geometry.RankArea
import Submission.E101.Geometry.RankBill

/-!
# Local rank windows and their designated sites

Unit addresses on the padded board are absolute. `Chart.rank` subtracts the
address of knot zero, in `ℝ`; thus our closed real rectangles are translated,
not rounded. The count at an integer address agrees with `paddedCount`, even
outside the true knot range. A bit must certify a **canonical address of an
actual site**: repeated addresses for the same tied physical point may not be
counted as different sites. There is no restriction on ties away from sites.
-/

namespace E101.RankLocal
noncomputable section
open Finset RankBill

abbrev Addr := ℕ × ℕ

/-- Three finite ordered banks and the padded address of the two zero knots. -/
structure Chart where
  {n m k : ℕ}
  {aLo aHi bLo bHi cLo cHi : ℝ}
  A : WireBank n aLo aHi
  B : WireBank m bLo bHi
  C : WireBank k cLo cHi
  ac : aHi < cLo
  cb : cHi < bLo
  o : Addr

namespace Chart
variable (G : Chart)

theorem ab : G.aHi < G.bLo :=
  (G.ac.trans_le ((G.C.slope_mem 0).1.trans (G.C.slope_mem 0).2)).trans G.cb

def rank (p : Addr) : ℝ × ℝ := ((p.1 : ℝ) - G.o.1, (p.2 : ℝ) - G.o.2)
def point (p : Addr) : ℝ × ℝ := G.A.meetPoint G.B G.ab (G.rank p)
def count := G.A.paddedCount G.B G.ab G.C G.o

theorem count_mono : Monotone G.count := G.A.monotone_paddedCount G.B G.ab G.C G.ac.le G.cb.le G.o

private theorem realY_shift {n : ℕ} {lo hi : ℝ} (P : WireBank n lo hi) (o x : ℕ) (t : ℝ) :
    P.realY ((x : ℝ) - o) t = P.realY (clampRank n o x).val t := by
  rcases le_total x o with h | h
  · rw [clampRank_of_le h, P.realY_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    exact (P.realY_natCast _ _).symm
  · rw [← Nat.cast_sub h]
    by_cases hl : x-o ≤ n
    · simp [clampRank, min_eq_left hl]
    · rw [clampRank_of_last_le (by omega : o+n ≤ x), P.realY_of_last_le (Nat.cast_le.mpr (by omega : n ≤ x-o))]
      exact (P.realY_natCast _ _).symm

/-- Real translation at an integer board address agrees with the clamped
zero-based knots, also at the end knots. -/
theorem point_clamp (p : Addr) : G.A.meetPoint G.B G.ab
    ((clampRank G.n G.o.1 p.1).val,(clampRank G.m G.o.2 p.2).val) = G.point p :=
  (G.A.meetPoint_eq_iff G.B G.ab ..).2
    ⟨(realY_shift ..).symm.trans (G.A.realY_meetPoint_left G.B G.ab (G.rank p)),
     (realY_shift ..).symm.trans (G.A.realY_meetPoint_right G.B G.ab (G.rank p))⟩

theorem count_eq (p : Addr) : G.count p = G.C.countLE (G.point p).1 (G.point p).2 := by
  change G.C.countLE (G.A.meetPoint G.B G.ab _).1 (G.A.meetPoint G.B G.ab _).2 = _
  rw [G.point_clamp]

/-- Per-bit certificate. In particular `paddedSites` of a set of designated
three-port hits supplies this certificate without any general-position lemma. -/
def Site (p : Addr) : Prop := ∃ z : ℝ × ℝ, G.A.Hits z ∧ G.B.Hits z ∧ G.C.Hits z ∧
  G.o + G.A.knotAddress G.B z = p

theorem point_address {z : ℝ × ℝ} (ha : G.A.Hits z) (hb : G.B.Hits z) :
    G.point (G.o + G.A.knotAddress G.B z) = z := by
  simpa [point, rank] using G.A.meetPoint_knotAddress G.B G.ab ha hb

theorem site_spec {p : Addr} (hp : G.Site p) : G.C.Hits (G.point p) ∧
    G.o + G.A.knotAddress G.B (G.point p) = p := by
  obtain ⟨z, ha, hb, hc, rfl⟩ := hp
  rw [G.point_address ha hb]; exact ⟨hc,rfl⟩

/-- Integer-table API: certify only the canonical address (so that one physical
point cannot supply several bits) and a middle knot through this point. The
slow/fast integer intersections already supply actual labels. -/
theorem site_iff_knot (p : Addr) : G.Site p ↔
    G.o + G.A.knotAddress G.B (G.point p) = p ∧ ∃ u, G.C.Y u (G.point p).1 = (G.point p).2 := by
  constructor
  · intro hp
    obtain ⟨hc,he⟩ := G.site_spec hp
    exact ⟨he,_,G.C.Y_upperKnot hc⟩
  · rintro ⟨he,u,hu⟩
    have hab := G.A.hits_meetPoint_knots G.B G.ab (clampRank G.n G.o.1 p.1) (clampRank G.m G.o.2 p.2)
    dsimp only at hab
    rw [G.point_clamp] at hab
    exact ⟨G.point p,hab.1,hab.2,⟨_,(G.C.height_labelAt _ u).trans hu⟩,he⟩

theorem rank_at_site {p} (hp : G.Site p) : G.rank p =
    (((G.A.upperKnot (G.point p)).val:ℝ),((G.B.upperKnot (G.point p)).val:ℝ)) := by
  obtain ⟨z,ha,hb,_,rfl⟩ := hp
  rw [G.point_address ha hb]; simp [rank,WireBank.knotAddress]

def knot (p : Addr) := G.C.upperKnot (G.point p)
theorem count_site {p : Addr} (hp : G.Site p) : G.count p = (G.knot p).val + 1 :=
  (G.count_eq p).trans (G.C.countLE_eq_upperKnot_add_one (G.site_spec hp).1)

theorem middle_site {p : Addr} (hp : G.Site p) :
    G.C.realY (G.knot p).val (G.point p).1 = (G.point p).2 := by
  rw [WireBank.realY_natCast]; exact G.C.Y_upperKnot (G.site_spec hp).1

theorem same_knot {p v : Addr} (hp : G.Site p) (hv : G.Site v) (he : G.count p = G.count v) :
    G.knot p = G.knot v := by
  rw [G.count_site hp, G.count_site hv] at he
  exact Fin.ext (Nat.add_right_cancel he)

theorem site_eq_of_time_eq {p v : Addr} (hp : G.Site p) (hv : G.Site v) (he : G.count p = G.count v)
    (ht : (G.point p).1 = (G.point v).1) : p = v := by
  have h := G.middle_site hp
  rw [ht, G.same_knot hp hv he, G.middle_site hv] at h
  have eqp : G.point p = G.point v := Prod.ext ht h.symm
  rw [← (G.site_spec hp).2, eqp, (G.site_spec hv).2]

theorem site_order {p v : Addr} (hp : G.Site p) (hv : G.Site v) (he : G.count p = G.count v)
    (ht : (G.point p).1 < (G.point v).1) : p.1 < v.1 ∧ v.2 < p.2 := by
  have hm := G.middle_site hp
  rw [G.same_knot hp hv he] at hm
  obtain ⟨hx, hy⟩ := G.A.opposite_ranks_of_middle G.B G.ab G.C G.ac G.cb hm (G.middle_site hv) ht
  simpa only [rank, sub_lt_sub_iff_right, Nat.cast_lt] using And.intro hx hy

theorem site_order_le {p v : Addr} (hp : G.Site p) (hv : G.Site v) (he : G.count p = G.count v)
    (ht : (G.point p).1 ≤ (G.point v).1) : p.1 ≤ v.1 ∧ v.2 ≤ p.2 := by
  rcases ht.eq_or_lt with h | h
  · rw [G.site_eq_of_time_eq hp hv he h]; exact ⟨le_rfl,le_rfl⟩
  · obtain ⟨hx,hy⟩ := G.site_order hp hv he h; exact ⟨hx.le,hy.le⟩

/-- Every row and every column of designated addresses uses a middle rank at
most once. In a single middle fiber, *both* projections are injective. -/
theorem site_eq_of_coord {p v : Addr} (hp : G.Site p) (hv : G.Site v) (he : G.count p = G.count v)
    (h : p.1 = v.1 ∨ p.2 = v.2) : p = v := by
  rcases lt_trichotomy (G.point p).1 (G.point v).1 with ht | ht | ht
  · obtain ⟨hx,hy⟩ := G.site_order hp hv he ht; omega
  · exact G.site_eq_of_time_eq hp hv he ht
  · obtain ⟨hx,hy⟩ := G.site_order hv hp he.symm ht; omega

/-- Closed translated rank rectangle in the physical chart. -/
def box (R : Rect) (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) : RankRect :=
  ⟨(R.xLo:ℝ)-G.o.1,(R.xHi:ℝ)-G.o.1,(R.yLo:ℝ)-G.o.2,(R.yHi:ℝ)-G.o.2,
    sub_le_sub_right (Nat.cast_le.mpr hx) _, sub_le_sub_right (Nat.cast_le.mpr hy) _⟩

theorem mem_box {R : Rect} {hx hy} {p : Addr} :
    G.rank p ∈ (G.box R hx hy).carrier ↔ p ∈ R.vertices := by
  simp [rank, box, RankRect.carrier]; tauto

end Chart

/-- `S` has `q = 4*b` tiles per side. All tests and sums use half-open
rectangles. `central` is the literal middle half in both coordinates. -/
structure Window where
  a : Addr
  b : ℕ
  h : ℕ
  hb : 0 < b
  hh : 0 < h

namespace Window
variable (W : Window)
def q := 4*W.b
def r := W.q*W.h
def triple := Rect.square W.a.1 W.a.2 (3*W.q)
def S := Rect.center W.a W.q
def central := Rect.square (W.S.xLo+W.b) (W.S.yLo+W.b) (2*W.b)

theorem qpos : 0 < W.q := Nat.mul_pos (by decide) W.hb
theorem rpos : 0 < W.r := Nat.mul_pos W.qpos W.hh
end Window

/-- Containment by endpoints, also useful for half-open cells versus vertices. -/
structure Fits (R T : Rect) : Prop where
  xl : T.xLo ≤ R.xLo
  xh : R.xHi ≤ T.xHi
  yl : T.yLo ≤ R.yLo
  yh : R.yHi ≤ T.yHi

namespace Fits
variable {R T H : Rect}
theorem trans (a : Fits R T) (b : Fits T H) : Fits R H :=
  ⟨b.xl.trans a.xl, a.xh.trans b.xh, b.yl.trans a.yl, a.yh.trans b.yh⟩
theorem scale (a : Fits R T) (h : ℕ) : Fits (R.scale h) (T.scale h) :=
  ⟨Nat.mul_le_mul_right h a.xl, Nat.mul_le_mul_right h a.xh,
   Nat.mul_le_mul_right h a.yl, Nat.mul_le_mul_right h a.yh⟩
theorem cells (a : Fits R T) : R.cells ⊆ T.cells := Rect.cells_subset a.xl a.xh a.yl a.yh
theorem vertices (a : Fits R T) : R.vertices ⊆ T.vertices := Rect.vertices_subset a.xl a.xh a.yl a.yh
end Fits

theorem Window.central_fits (W : Window) : Fits W.central W.S := by
  constructor <;> dsimp [Window.central,Window.S,Rect.center,Rect.square,Window.q] <;> omega

theorem Window.S_fits (W : Window) : Fits W.S W.triple := by
  constructor <;> dsimp [Window.S,Window.triple,Rect.center,Rect.square] <;> omega

/-- Local lower bill: count distinct designated integer addresses. -/
def occupied (F : Finset Addr) (R : Rect) := R.cells.filter (· ∈ F)

@[simp] theorem mem_occupied {F : Finset Addr} {R : Rect} {p : Addr} :
    p ∈ occupied F R ↔ p ∈ R.cells ∧ p ∈ F := mem_filter

/-- Both tests on the same complete aligned tiles. The upper test may be
obtained from *any* larger bill using `RankBill.TileBound.of_le`. -/
structure Pass (G : Chart) (W : Window) (F : Finset Addr) (d U : ℝ) : Prop where
  sites : ∀ p ∈ F, G.Site p
  lower : ∀ a ∈ W.triple.cells, d*(W.h:ℝ)^2 ≤ ((occupied F (Rect.tile W.h a)).card:ℝ)
  upper : TileBound W.triple W.h (fun p => (bill G.count p : ℝ)) U

end
end E101.RankLocal
