import Submission.E101.Geometry.RankLocalBasic

/-!
# The time version of the mixed-crossing enlargement

It suffices to control the moving **time-extreme corner**. The other time
extreme does not move. This avoids imposing any physical diameter estimate on
a thin two-bank strip, and covers *all real ranks* via `diam_rankImage_le`.
-/
namespace E101.RankLocal
noncomputable section
open RankBill

def early (R : Rect) : Addr := (R.xLo,R.yHi)
def late (R : Rect) : Addr := (R.xHi,R.yLo)

theorem early_mem {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) : early R ∈ R.vertices :=
  Rect.mem_vertices.mpr ⟨⟨le_rfl,hx⟩,hy,le_rfl⟩
theorem late_mem {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) : late R ∈ R.vertices :=
  Rect.mem_vertices.mpr ⟨⟨hx,le_rfl⟩,le_rfl,hy⟩

namespace Chart
variable (G : Chart)

def span (R : Rect) := (G.point (late R)).1 - (G.point (early R)).1

theorem time_mono {p v : Addr} (hx : p.1 ≤ v.1) (hy : v.2 ≤ p.2) : (G.point p).1 ≤ (G.point v).1 :=
  (G.A.monotone_meetTime_left G.B G.ab (G.rank p).2 (sub_le_sub_right (Nat.cast_le.mpr hx) _)).trans
    (G.A.antitone_meetTime_right G.B G.ab (G.rank v).1 (sub_le_sub_right (Nat.cast_le.mpr hy) _))

theorem span_nonneg {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) : 0 ≤ G.span R :=
  sub_nonneg.mpr (G.time_mono hx hy)

theorem span_le {R T : Rect} (h : Fits R T) : G.span R ≤ G.span T :=
  sub_le_sub (G.time_mono h.xh h.yl) (G.time_mono h.xl h.yh)

/-- At a high corner the selected site's upper knot is strictly *above* the
corner. At a low corner it suffices that its upper knot is weakly below. The
weak comparison permits equality at the top of a whole tied block. -/
theorem high_compare {z p : Addr} (hp : G.Site p) (h : G.count z < G.count p) :
    (G.point z).2 ≤ G.C.realY (G.knot p).val (G.point z).1 := by
  rw [WireBank.realY_natCast]
  apply le_of_lt; apply lt_of_not_ge
  rw [G.C.Y_le_iff, ← G.count_eq]; rw [G.count_site hp] at h; omega

theorem low_compare {z p : Addr} (hp : G.Site p) (h : G.count p ≤ G.count z) :
    G.C.realY (G.knot p).val (G.point z).1 ≤ (G.point z).2 := by
  rw [WireBank.realY_natCast, G.C.Y_le_iff, ← G.count_eq]; rw [G.count_site hp] at h; omega

end Chart

/-- Uniform speed and gap bounds; the growth factor is independent of arity,
rank location, density tests and side. -/
structure Speeds (G : Chart) (V s : ℝ) : Prop where
  one : 1 ≤ V
  pos : 0 < s
  slow : max |G.aLo| |G.aHi| ≤ V
  mid : max |G.cLo| |G.cHi| ≤ V
  fast : max |G.bLo| |G.bHi| ≤ V
  ac : s ≤ G.cLo-G.aHi
  cb : s ≤ G.bLo-G.cHi

def margin (V s : ℝ) := (2*(V+1)/s)*V

namespace Speeds
variable {G : Chart} {V s : ℝ} (v : Speeds G V s)
include v

theorem K_le : max 1 (max |G.aLo| |G.bHi|) ≤ V := max_le v.one
  (max_le ((le_max_left ..).trans v.slow) ((le_max_right ..).trans v.fast))

theorem margin_nonneg : 0 ≤ margin V s := by
  have := v.one; have := v.pos; unfold margin; positivity

/-- Every *integer vertex* of an old rectangle visits a common ball. This is
an application of the bound for the entire closed image, not a vertex model. -/
theorem visit {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) {p : Addr} (hp : p ∈ R.vertices) :
    G.point p ∈ Metric.closedBall (G.point (early R)) (V * G.span R) := by
  let B := G.box R hx hy
  have hm : G.point p ∈ G.A.rankImage G.B G.ab B := Set.mem_image_of_mem _ (G.mem_box.mpr hp)
  exact Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right v.K_le (G.span_nonneg hx hy))
    (G.A.rankImage_subset_closedBall G.B G.ab B hm)

private theorem factor {g T : ℝ} (hg : s ≤ g) (hT : 0 ≤ T) :
    2*(V+1)/g*(V*T) ≤ margin V s*T := by
  have hv := zero_le_one.trans v.one
  rw [margin,mul_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) v.pos hg) (mul_nonneg hv hT)

/-- A visited `A` curve and the middle knot through a visited site need not
meet *at* their visits. Their mixed crossing time is nevertheless controlled. -/
theorem ac_time {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) {a p : Addr}
    (ha : a ∈ R.vertices) (hp : p ∈ R.vertices) (hs : G.Site p) :
    |G.A.meetTime G.C G.ac (G.rank a).1 (G.knot p).val - (G.point (early R)).1| ≤ margin V s*G.span R :=
  (G.A.mixed_meetPoint_bounds G.C G.ac ((G.rank a).1,(G.knot p).val) v.slow v.mid
    (v.visit hx hy ha) (v.visit hx hy hp) (G.A.realY_meetPoint_left G.B G.ab (G.rank a))
    (G.middle_site hs)).1.trans (v.factor v.ac (G.span_nonneg hx hy))

/-- Same estimate on a `B` curve, now the *faster* member of the mixed pair. -/
theorem cb_time {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) {a p : Addr}
    (ha : a ∈ R.vertices) (hp : p ∈ R.vertices) (hs : G.Site p) :
    |G.C.meetTime G.B G.cb (G.knot p).val (G.rank a).2 - (G.point (early R)).1| ≤ margin V s*G.span R :=
  (G.C.mixed_meetPoint_bounds G.B G.cb ((G.knot p).val,(G.rank a).2) v.mid v.fast
    (v.visit hx hy hp) (v.visit hx hy ha) (G.middle_site hs)
    (G.A.realY_meetPoint_right G.B G.ab (G.rank a))).1.trans (v.factor v.cb (G.span_nonneg hx hy))

end Speeds
end
end E101.RankLocal
