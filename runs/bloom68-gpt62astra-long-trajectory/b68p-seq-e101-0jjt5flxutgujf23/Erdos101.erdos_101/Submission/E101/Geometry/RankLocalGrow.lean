import Submission.E101.Geometry.RankLocalAlign
import Submission.E101.Geometry.RankLocalStrip

/-!
# Grow one aligned strip

For north/south extensions the fixed anchor is an `A` rank; for east/west
it is a `B` rank. On the high-index sides compare with a large middle rank,
on the low-index sides with a small one. The strict speed order orients each
comparison. No strict ordering of the quantiles *within* a port is used.
-/
namespace E101.RankLocal
noncomputable section
open RankBill

/-- Absolute tile endpoints. The formulations with successors make it
impossible to silently truncate a strip at coordinate zero. -/
inductive Step : Rect → Rect → Prop
  | north (l r b j : ℕ) : Step ⟨l,r,b,j+1⟩ ⟨l,r,b,j+2⟩
  | south (l r j t : ℕ) : Step ⟨l,r,j+1,t⟩ ⟨l,r,j,t⟩
  | east (j b t l : ℕ) : Step ⟨l,j+1,b,t⟩ ⟨l,j+2,b,t⟩
  | west (j b t r : ℕ) : Step ⟨j+1,r,b,t⟩ ⟨j,r,b,t⟩

theorem Step.fits {R T} (h : Step R T) : Fits R T := by
  cases h <;> constructor <;> dsimp <;> omega

variable {G : Chart} {W : Window} {F : Finset Addr} {d U V s : ℝ}

private theorem Pass.high_corner (H : Pass G W F d U) (f : Fine W d U) {R : Rect} (hr : Fits R W.S)
    (a : Axis) {l r j : ℕ} (hstrip : Fits (a.strip l r j) R) (hl : l ≤ r)
    (hbig : 10*U+1 < d*((r:ℝ)-l))
    (hz : a.put (l*W.h) ((j+2)*W.h) ∈ (W.S.scale W.h).vertices) :
    let z := a.put (l*W.h) ((j+2)*W.h)
    ∃ p ∈ (R.scale W.h).vertices, G.Site p ∧ (G.point z).2 ≤ G.C.realY (G.knot p).val (G.point z).1 := by
  obtain ⟨p,hp,hhigh⟩ := H.high_site f a hl (hstrip.trans hr) hbig hz
  obtain ⟨hc,hF⟩ := mem_occupied.mp hp
  exact ⟨p,(hstrip.scale W.h).vertices (Rect.cells_subset_vertices _ hc),H.sites p hF,G.high_compare (H.sites p hF) hhigh⟩

private theorem Pass.low_corner (H : Pass G W F d U) (f : Fine W d U) {R : Rect} (hr : Fits R W.S)
    (a : Axis) {l r j : ℕ} (hstrip : Fits (a.strip l r (j+1)) R) (hl : l ≤ r)
    (hbig : 10*U+1 < d*((r:ℝ)-l))
    (hz : a.put (r*W.h) (j*W.h) ∈ (W.S.scale W.h).vertices) :
    let z := a.put (r*W.h) (j*W.h)
    ∃ p ∈ (R.scale W.h).vertices, G.Site p ∧ G.C.realY (G.knot p).val (G.point z).1 ≤ (G.point z).2 := by
  obtain ⟨p,hp,hlow⟩ := H.low_site f a hl (hstrip.trans hr) hbig hz
  obtain ⟨hc,hF⟩ := mem_occupied.mp hp
  exact ⟨p,(hstrip.scale W.h).vertices (Rect.cells_subset_vertices _ hc),H.sites p hF,G.low_compare (H.sites p hF) hlow.le⟩

private theorem early_growth {R T : Rect} {M t : ℝ} (hl : late T = late R)
    (ht : |t - (G.point (early R)).1| ≤ M * G.span R) (hc : t ≤ (G.point (early T)).1) :
    G.span T ≤ (1+M) * G.span R := by
  have h := (abs_le.mp ht).1
  rw [Chart.span, hl, add_mul, one_mul]
  change _ ≤ (G.point (late R)).1 - (G.point (early R)).1 + M * G.span R
  linarith only [h,hc]

private theorem late_growth {R T : Rect} {M t : ℝ} (he : early T = early R) (hR : 0 ≤ G.span R)
    (ht : |t - (G.point (early R)).1| ≤ M * G.span R) (hc : (G.point (late T)).1 ≤ t) :
    G.span T ≤ (1+M) * G.span R := by
  have h := (abs_le.mp ht).2
  rw [Chart.span, he, add_mul, one_mul]; linarith only [h,hc,hR]

/-- Only the old rectangle needs a diameter bound; the hypothesis about the
new one is *rank* containment in the tested square. -/
theorem Pass.step_span (H : Pass G W F d U) (f : Fine W d U) (v : Speeds G V s) {R T : Rect}
    (hs : Step R T) (room : Room R d U) (hin : Fits T W.S) :
    G.span (T.scale W.h) ≤ (1+margin V s) * G.span (R.scale W.h) := by
  have hr := hs.fits.trans hin
  have hx := Nat.mul_le_mul_right W.h room.hx.le
  have hy := Nat.mul_le_mul_right W.h room.hy.le
  have e := early_mem (R := R.scale W.h) hx hy
  have l := late_mem (R := R.scale W.h) hx hy
  have hnn := G.span_nonneg hx hy (R := R.scale W.h)
  have room' := room.mono f.hd.le hs.fits
  have tx := Nat.mul_le_mul_right W.h room'.hx.le
  have ty := Nat.mul_le_mul_right W.h room'.hy.le
  have te := (hin.scale W.h).vertices (early_mem tx ty)
  have tl := (hin.scale W.h).vertices (late_mem tx ty)
  cases hs with
  | north a b c j =>
    have hstrip : Fits (Axis.row.strip a b j) ⟨a,b,c,j+1⟩ :=
      ⟨le_rfl,le_rfl,Nat.le_of_lt_succ room.hy,le_rfl⟩
    obtain ⟨p,hp,hsite,hcmp⟩ := H.high_corner f hr .row hstrip room.hx.le room.wide te
    apply early_growth (R := (⟨a,b,c,j+1⟩ : Rect).scale W.h) (T := (⟨a,b,c,j+2⟩ : Rect).scale W.h) rfl (v.ac_time hx hy e hp hsite)
    exact (G.A.meetTime_le_iff G.C G.ac ..).2 hcmp
  | south a b j t =>
    have hstrip : Fits (Axis.row.strip a b (j+1)) ⟨a,b,j+1,t⟩ := ⟨le_rfl,le_rfl,le_rfl,room.hy⟩
    obtain ⟨p,hp,hsite,hcmp⟩ := H.low_corner f hr .row hstrip room.hx.le room.wide tl
    apply late_growth (R := (⟨a,b,j+1,t⟩ : Rect).scale W.h) (T := (⟨a,b,j,t⟩ : Rect).scale W.h) rfl hnn (v.ac_time hx hy l hp hsite)
    exact (G.A.le_meetTime_iff G.C G.ac ..).2 hcmp
  | east j b t a =>
    have hstrip : Fits (Axis.col.strip b t j) ⟨a,j+1,b,t⟩ :=
      ⟨Nat.le_of_lt_succ room.hx,le_rfl,le_rfl,le_rfl⟩
    obtain ⟨p,hp,hsite,hcmp⟩ := H.high_corner f hr .col hstrip room.hy.le room.tall tl
    apply late_growth (R := (⟨a,j+1,b,t⟩ : Rect).scale W.h) (T := (⟨a,j+2,b,t⟩ : Rect).scale W.h) rfl hnn (v.cb_time hx hy l hp hsite)
    apply (G.C.le_meetTime_iff G.B G.cb ..).2
    exact (G.A.realY_meetPoint_right G.B G.ab _).trans_le hcmp
  | west j b t r =>
    have hstrip : Fits (Axis.col.strip b t (j+1)) ⟨j+1,r,b,t⟩ := ⟨le_rfl,room.hx,le_rfl,le_rfl⟩
    obtain ⟨p,hp,hsite,hcmp⟩ := H.low_corner f hr .col hstrip room.hy.le room.tall te
    apply early_growth (R := (⟨j+1,r,b,t⟩ : Rect).scale W.h) (T := (⟨j,r,b,t⟩ : Rect).scale W.h) rfl (v.cb_time hx hy e hp hsite)
    apply (G.C.meetTime_le_iff G.B G.cb ..).2
    exact hcmp.trans_eq (G.A.realY_meetPoint_right G.B G.ab _).symm

end
end E101.RankLocal
