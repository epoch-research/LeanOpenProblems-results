import Submission.E101.Geometry.RankLocalSeed

/-! # A heavily occupied row (or column) of the last tile strip

The extreme middle counts on that one row differ by more than the cost of
moving the anchor by two tiles. The site on the high-count side is strictly
above the new point; on the low-count side weak comparison is sufficient,
even if arbitrarily many middle knots tie at the new corner.
-/
namespace E101.RankLocal
noncomputable section
open Finset RankBill

inductive Axis | row | col
namespace Axis

def put : Axis → ℕ → ℕ → Addr
  | row, x, y => (x,y)
  | col, x, y => (y,x)

def short : Axis → Addr → ℕ
  | row, p => p.2
  | col, p => p.1

/-- Long direction `[l,r)`; short direction `[j,j+1)` (tile units). -/
def strip : Axis → ℕ → ℕ → ℕ → Rect
  | row, l, r, j => ⟨l,r,j,j+1⟩
  | col, l, r, j => ⟨j,j+1,l,r⟩

theorem mem_strip (a : Axis) {l r j h : ℕ} {p : Addr}
    (hp : p ∈ ((a.strip l r j).scale h).cells) :
    a.put (l*h) (j*h) ≤ p ∧ p ≤ a.put (r*h) ((j+1)*h) ∧ a.short p ∈ Ico (j*h) ((j+1)*h) := by
  cases a <;> simp only [Rect.mem_cells, Rect.scale, strip] at hp <;>
    simp only [put, short, Prod.le_def, mem_Ico] <;> omega

theorem close (a : Axis) (x j h : ℕ) :
    let p := a.put x (j*h); let v := a.put x ((j+2)*h)
    max (Nat.dist p.1 v.1) (Nat.dist p.2 v.2) ≤ 3*h := by
  cases a <;> simp [put, Nat.dist_eq_max_sub_min, add_mul] <;> omega

end Axis

variable {G : Chart} {W : Window} {F : Finset Addr} {d U : ℝ}

/-- Some single row of the strip has at least `d (r-l) h` sites. Injecting it
into the interval of its middle counts gives the following actual two sites. -/
theorem Pass.strip_spread (H : Pass G W F d U) (f : Fine W d U) (a : Axis) {l r j : ℕ}
    (hl : l ≤ r) (hin : Fits (a.strip l r j) W.S) (hbig : 10*U+1 < d*((r:ℝ)-l)) :
    let D := occupied F ((a.strip l r j).scale W.h)
    ∃ p ∈ D, ∃ v ∈ D, 10*U*W.h < (G.count v:ℝ) - G.count p := by
  intro D
  let I := Ico (j*W.h) ((j+1)*W.h)
  have hI : I.card = W.h := by simp [I,Nat.card_Ico,add_mul]
  have hi : I.Nonempty := card_pos.mp (hI ▸ W.hh)
  have rc : (a.strip l r j).cells.card = r-l := by cases a <;> simp [Axis.strip]
  have hmass := H.mass_lower (hin.trans W.S_fits)
  rw [rc, Nat.cast_sub hl] at hmass
  have hmap (p) (hp : p ∈ D) : a.short p ∈ I := (a.mem_strip (mem_occupied.mp hp).1).2.2
  have hmean : I.card • (d*((r:ℝ)-l)*W.h) ≤ (D.card:ℝ) := by
    rw [nsmul_eq_mul, hI]; linarith only [hmass]
  obtain ⟨b,_,hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hi hmean
  let K := D.filter (fun p => a.short p = b)
  change d*((r:ℝ)-l)*W.h ≤ (K.card:ℝ) at hb
  have hr : 10*U*W.h+1 < (K.card:ℝ) := by
    have hs := mul_lt_mul_of_pos_right hbig (Nat.cast_pos.mpr W.hh : (0:ℝ)<W.h)
    linarith only [hs,hb,(Nat.one_le_cast.mpr W.hh : (1:ℝ)≤W.h)]
  have hnon : 0 ≤ 10*U*W.h := by have := f.hU; positivity
  have hK : K.Nonempty := card_pos.mp (Nat.cast_pos.mp (by linarith only [hr,hnon] : (0:ℝ)<K.card))
  obtain ⟨p,hp,hmin⟩ := K.exists_min_image G.count hK
  obtain ⟨v,hv,hmax⟩ := K.exists_max_image G.count hK
  have spec {z} (hz : z ∈ K) : z ∈ D ∧ a.short z = b := mem_filter.mp hz
  have site {z} (hz : z ∈ K) := H.sites z (mem_occupied.mp (spec hz).1).2
  have inj : Set.InjOn G.count (K : Set Addr) := by
    intro z hz z' hz' he
    apply G.site_eq_of_coord (site hz) (site hz') he
    have h := (spec hz).2.trans (spec hz').2.symm
    cases a with
    | row => exact Or.inr h
    | col => exact Or.inl h
  have hc := Nat.cast_le (α := ℝ).mpr (card_le_card_of_injOn G.count (t := Icc (G.count p) (G.count v))
    (fun z hz => mem_Icc.mpr ⟨hmin z hz,hmax z hz⟩) inj)
  have hlv := hmin v hv
  rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hc
  exact ⟨p,(spec hp).1,v,(spec hv).1,by linarith only [hr,hc]⟩

/-- Anchor at the low end of the long interval, extending the high side. -/
theorem Pass.high_site (H : Pass G W F d U) (f : Fine W d U) (a : Axis) {l r j : ℕ}
    (hl : l ≤ r) (hin : Fits (a.strip l r j) W.S) (hbig : 10*U+1 < d*((r:ℝ)-l))
    (ht : a.put (l*W.h) ((j+2)*W.h) ∈ (W.S.scale W.h).vertices) :
    ∃ v ∈ occupied F ((a.strip l r j).scale W.h), G.count (a.put (l*W.h) ((j+2)*W.h)) < G.count v := by
  obtain ⟨p,hp,v,hv,hh⟩ := H.strip_spread f a hl hin hbig
  have hsw : a.put (l*W.h) (j*W.h) ∈ ((a.strip l r j).scale W.h).vertices := by
    have hx := Nat.mul_le_mul_right W.h hl
    cases a <;> simp [Axis.put,Axis.strip,Rect.scale,add_mul,hx]
  have osc := H.short (zero_le_one.trans f.hU) ((hin.scale W.h).vertices hsw) ht (a.close ..)
  have hmono := Nat.cast_le (α := ℝ).mpr (G.count_mono (a.mem_strip (mem_occupied.mp hp).1).1)
  refine ⟨v,hv,(Nat.cast_lt (α := ℝ)).mp ?_⟩
  linarith only [hh, (abs_le.mp osc).1, hmono]

/-- Anchor at the high end of the long interval, extending the low side. -/
theorem Pass.low_site (H : Pass G W F d U) (f : Fine W d U) (a : Axis) {l r j : ℕ}
    (hl : l ≤ r) (hin : Fits (a.strip l r (j+1)) W.S) (hbig : 10*U+1 < d*((r:ℝ)-l))
    (ht : a.put (r*W.h) (j*W.h) ∈ (W.S.scale W.h).vertices) :
    ∃ p ∈ occupied F ((a.strip l r (j+1)).scale W.h), G.count p < G.count (a.put (r*W.h) (j*W.h)) := by
  obtain ⟨p,hp,v,hv,hh⟩ := H.strip_spread f a hl hin hbig
  have hne : a.put (r*W.h) ((j+2)*W.h) ∈ ((a.strip l r (j+1)).scale W.h).vertices := by
    have hx := Nat.mul_le_mul_right W.h hl
    cases a <;> simp [Axis.put,Axis.strip,Rect.scale,add_mul,hx] <;> omega
  have osc := H.short (zero_le_one.trans f.hU) ht ((hin.scale W.h).vertices hne) (a.close ..)
  have hmono := Nat.cast_le (α := ℝ).mpr (G.count_mono (a.mem_strip (mem_occupied.mp hv).1).2.1)
  refine ⟨p,hp,(Nat.cast_lt (α := ℝ)).mp ?_⟩
  linarith only [hh, (abs_le.mp osc).1, hmono]

end
end E101.RankLocal
