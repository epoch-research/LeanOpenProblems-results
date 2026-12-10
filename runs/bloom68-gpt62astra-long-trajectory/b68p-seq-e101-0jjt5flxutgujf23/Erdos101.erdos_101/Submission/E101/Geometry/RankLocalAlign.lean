import Submission.E101.Geometry.RankLocalSeed
import Submission.E101.Geometry.RankLocalTime

/-! # Rounding the endpoint rectangle *inward* to start the strip induction -/
namespace E101.RankLocal
noncomputable section
open RankBill

/-- The two long-strip tests needed at any stage, measured in tile units. -/
structure Room (R : Rect) (d U : ℝ) : Prop where
  hx : R.xLo < R.xHi
  hy : R.yLo < R.yHi
  wide : 10*U+1 < d*((R.xHi:ℝ)-R.xLo)
  tall : 10*U+1 < d*((R.yHi:ℝ)-R.yLo)

theorem Room.mono {R T : Rect} {d U : ℝ} (a : Room R d U) (hd : 0 ≤ d) (h : Fits R T) : Room T d U :=
  ⟨h.xl.trans_lt (a.hx.trans_le h.xh), h.yl.trans_lt (a.hy.trans_le h.yh),
   a.wide.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr h.xh) (Nat.cast_le.mpr h.xl)) hd),
   a.tall.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr h.yh) (Nat.cast_le.mpr h.yl)) hd)⟩

private theorem align_interval {W : Window} {d U : ℝ} (f : Fine W d U) {lo hi x y : ℕ}
    (hx : lo*W.h ≤ x) (hy : y ≤ hi*W.h) (hw : spacing d U*W.r ≤ (y:ℝ)-x) :
    ∃ l r : ℕ, lo ≤ l ∧ r ≤ hi ∧ x ≤ l*W.h ∧ r*W.h ≤ y ∧ l < r ∧ 10*U+1 < d*((r:ℝ)-l) := by
  let l := x ⌈/⌉ W.h
  let r := y / W.h
  have lh : x ≤ l*W.h := by simpa only [Nat.mul_comm W.h] using (ceilDiv_le_iff_le_mul W.hh).mp (le_refl l)
  have rh : r*W.h ≤ y := Nat.div_mul_le_self ..
  have lu : l ≤ x/W.h + 1 := (ceilDiv_le_iff_le_mul W.hh).mpr (Nat.lt_mul_div_succ x W.hh).le
  have hxl : l*W.h ≤ x+W.h := calc
    _ ≤ (x/W.h+1)*W.h := Nat.mul_le_mul_right _ lu
    _ = x/W.h*W.h+W.h := Nat.succ_mul ..
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have hyr : y ≤ r*W.h+W.h := by simpa only [Nat.succ_mul, Nat.mul_comm W.h] using (Nat.lt_mul_div_succ y W.hh).le
  have hmesh := f.mesh_unit
  have hxl' : (l:ℝ)*W.h ≤ x+W.h := by exact_mod_cast hxl
  have hyr' : (y:ℝ) ≤ r*W.h+W.h := by exact_mod_cast hyr
  have hs : spacing d U * W.q / 2 ≤ (r:ℝ)-l := by
    apply le_of_mul_le_mul_right (a := (W.h:ℝ)) _ (Nat.cast_pos.mpr W.hh)
    simp only [Window.r, Nat.cast_mul] at hw hmesh
    linarith only [hw,hmesh,hxl',hyr']
  have hpos : (l:ℝ)<r := by linarith only [hs,f.mesh]
  exact ⟨l,r,Nat.le_of_mul_le_mul_right (hx.trans lh) W.hh, Nat.le_of_mul_le_mul_right (rh.trans hy) W.hh,
    lh,rh,Nat.cast_lt.mp hpos,f.long.trans_le (mul_le_mul_of_nonneg_left hs f.hd.le)⟩

/-- Unit rectangle with the two actual sites as opposite time corners. -/
def endpoints (p v : Addr) : Rect := ⟨p.1,v.1,v.2,p.2⟩

/-- Its whole real-rank image lies in the ball about the earlier site. -/
theorem endpoint_ball (G : Chart) (p v : Addr) (hx : p.1 ≤ v.1) (hy : v.2 ≤ p.2) :
    G.A.rankImage G.B G.ab (G.box (endpoints p v) hx hy) ⊆ Metric.closedBall (G.point p)
      (max 1 (max |G.aLo| |G.bHi|) * ((G.point v).1 - (G.point p).1)) :=
  G.A.rankImage_subset_closedBall G.B G.ab _

theorem Seed.aligned {G : Chart} {W : Window} {F d U p v} (H : Seed G W F d U p v) (f : Fine W d U) :
    ∃ R, Fits R W.S ∧ Room R d U ∧ Fits (R.scale W.h) (endpoints p v) := by
  have vert {z} (hz : z ∈ occupied F (W.central.scale W.h)) := Rect.mem_vertices.mp
    ((W.central_fits.scale W.h).vertices ((W.central.scale W.h).cells_subset_vertices (mem_occupied.mp hz).1))
  obtain ⟨⟨px,_⟩,_,py⟩ := vert H.early_mem
  obtain ⟨⟨_,vx⟩,vy,_⟩ := vert H.late_mem
  obtain ⟨l,r,h₁,h₂,h₃,h₄,hx,hw⟩ := align_interval f px vx H.wide
  obtain ⟨b,t,e₁,e₂,e₃,e₄,hy,hh⟩ := align_interval f vy py H.tall
  exact ⟨⟨l,r,b,t⟩,⟨h₁,h₂,e₁,e₂⟩,⟨hx,hy,hw,hh⟩,⟨h₃,h₄,e₃,e₄⟩⟩

end
end E101.RankLocal
