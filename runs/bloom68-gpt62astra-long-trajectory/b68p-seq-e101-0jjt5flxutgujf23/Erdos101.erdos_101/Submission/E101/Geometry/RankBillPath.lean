import Submission.E101.Geometry.RankBillRect

/-!
# Averaging a path between bracketing cells

No unit-cell bound is needed. Average the *whole horizontal bill* over the `h`
rows of a southern strip, and independently the whole vertical bill over the `h`
columns of an eastern strip. A light row and a light column meet. Starting near
SW, follow the row to that column, then follow the column to NE. Monotonicity
brackets the values at **all closed vertices** of the core rectangle by the two
path endpoints. This deterministic averaging uses just two strips of test cells.
-/

namespace E101.RankBill
open Finset

/-- Upper density test in **every** side-`h` tile of `T.scale h`. `T` is a
rectangle of tile addresses, not a rectangle in unit-cell coordinates. -/
def TileBound (T : Rect) (h : ℕ) (w : ℕ × ℕ → ℝ) (U : ℝ) : Prop :=
  ∀ a ∈ T.cells, (Rect.tile h a).mass w ≤ U * (h : ℝ)^2

namespace Rect

theorem tile_subset_scale {a : ℕ × ℕ} {T : Rect} (ha : a ∈ T.cells) (h : ℕ) :
    (tile h a).cells ⊆ (T.scale h).cells := by
  obtain ⟨⟨hl,hr⟩,hb,ht⟩ := mem_cells.mp ha
  exact cells_subset (Nat.mul_le_mul_right h hl) (Nat.mul_le_mul_right h hr)
    (Nat.mul_le_mul_right h hb) (Nat.mul_le_mul_right h ht)

/-- The margins actually used by the row-then-column paths: `R` fits in `T`
with one spare tile on the south and east. All endpoints here are tile indices. -/
structure PathMargin (R T : Rect) : Prop where
  left : T.xLo ≤ R.xLo
  right : R.xHi < T.xHi
  bottom : T.yLo < R.yLo
  top : R.yHi ≤ T.yHi

end Rect

namespace TileBound
variable {T R : Rect} {h : ℕ} {w v : ℕ × ℕ → ℝ} {U : ℝ}

theorem restrict (ht : TileBound T h w U) (hsub : R.cells ⊆ T.cells) : TileBound R h w U :=
  fun a ha => ht a (hsub ha)

/-- E.g. discard extra flag tokens from a bill before using the oscillation estimate.
Domination need only hold on the tested unit cells. -/
theorem of_le (ht : TileBound T h w U) (hle : ∀ z ∈ (T.scale h).cells, v z ≤ w z) :
    TileBound T h v U := fun a ha =>
  (Rect.mass_mono fun z hz => hle z (Rect.tile_subset_scale ha h hz)).trans (ht a ha)

theorem mass_scale_le (ht : TileBound T h w U) :
    (T.scale h).mass w ≤ (T.cells.card : ℝ) * (U * (h : ℝ)^2) := by
  rw [Rect.mass_scale]
  exact (sum_le_sum ht).trans_eq (by simp [nsmul_eq_mul])

/-- Some row of a one-tile-high strip costs at most the strip bill divided by `h`. -/
theorem exists_light_row {l r b : ℕ} (hh : 0 < h) (ht : TileBound ⟨l,r,b,b+1⟩ h w U) :
    ∃ y ∈ Ico (b*h) ((b+1)*h),
      (∑ x ∈ Ico (l*h) (r*h), w (x,y)) ≤ (r-l : ℕ)*U*h := by
  apply exists_le_of_sum_le (g := fun _ => (r-l : ℕ)*U*h)
    ⟨b*h, mem_Ico.mpr ⟨le_rfl,Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) hh⟩⟩
  have H := ht.mass_scale_le
  rw [Rect.mass_rows] at H
  exact H.trans_eq (by simp [nsmul_eq_mul, Nat.card_Ico, Nat.succ_mul]; ring)

/-- Independent column selection in a one-tile-wide strip. -/
theorem exists_light_col {b t r : ℕ} (hh : 0 < h) (ht : TileBound ⟨r,r+1,b,t⟩ h w U) :
    ∃ x ∈ Ico (r*h) ((r+1)*h),
      (∑ y ∈ Ico (b*h) (t*h), w (x,y)) ≤ (t-b : ℕ)*U*h := by
  apply exists_le_of_sum_le (g := fun _ => (t-b : ℕ)*U*h)
    ⟨r*h, mem_Ico.mpr ⟨le_rfl,Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self r) hh⟩⟩
  have H := ht.mass_scale_le
  rw [Rect.mass_cols] at H
  exact H.trans_eq (by simp [nsmul_eq_mul, Nat.card_Ico, Nat.succ_mul]; ring)

end TileBound

/-- Count change along the horizontal-then-vertical path from `(l,y)` via
`(x,y)` to `(x,t)`. One can pay with the *full* row `[l,r)` and column `[b,t)`;
final vertices may be on an excluded upper edge. -/
theorem corner_path_bill {c : ℕ × ℕ → ℕ} (hc : Monotone c) {l r b t x y : ℕ}
    (hx : l ≤ x ∧ x ≤ r) (hy : b ≤ y ∧ y ≤ t) : c (x,t) - c (l,y) ≤
      (∑ i ∈ Ico l r, bill c (i,y)) + ∑ j ∈ Ico b t, bill c (x,j) := by
  have hrow : (∑ i ∈ Ico l r, dx c (i,y)) ≤ ∑ i ∈ Ico l r, bill c (i,y) :=
    sum_le_sum fun _ _ => Nat.le_add_right ..
  have hcol : (∑ j ∈ Ico b t, dy c (x,j)) ≤ ∑ j ∈ Ico b t, bill c (x,j) :=
    sum_le_sum fun _ _ => Nat.le_add_left ..
  rw [sum_dx hc] at hrow
  rw [sum_dy hc] at hcol
  have h₁ : c (x,y) ≤ c (r,y) := hc ⟨hx.2,le_rfl⟩
  have h₂ : c (x,b) ≤ c (x,y) := hc ⟨le_rfl,hy.1⟩
  omega

/-- Oscillation on a closed rectangular core. Only one spare tile to the south
and one to the east are needed. The constant counts the lengths (in tiles) of
the two strips, *not* the area of the core. -/
theorem oscillation_on_rect {c : ℕ × ℕ → ℕ} (hc : Monotone c) {h : ℕ} (hh : 0 < h)
    {U : ℝ} {R T : Rect} (hm : R.PathMargin T)
    (ht : TileBound T h (fun z => (bill c z : ℝ)) U) {p p' : ℕ × ℕ}
    (hp : p ∈ (R.scale h).vertices) (hp' : p' ∈ (R.scale h).vertices) :
    |(c p : ℝ) - c p'| ≤ (R.xHi - R.xLo + (R.yHi - R.yLo) + 2 : ℕ) * U * h := by
  obtain ⟨⟨pxl,pxr⟩,pyb,pyt⟩ := Rect.mem_vertices.mp hp
  obtain ⟨⟨pxl',pxr'⟩,pyb',pyt'⟩ := Rect.mem_vertices.mp hp'
  simp only [Rect.scale] at pxl pxr pyb pyt pxl' pxr' pyb' pyt'
  have hxr := Nat.le_of_mul_le_mul_right (pxl.trans pxr) hh
  have hyt := Nat.le_of_mul_le_mul_right (pyb.trans pyt) hh
  let b := R.yLo - 1
  have hb : b+1 = R.yLo := by have := hm.bottom; dsimp [b]; omega
  let South : Rect := ⟨R.xLo,R.xHi+1,b,b+1⟩
  let East : Rect := ⟨R.xHi,R.xHi+1,b,R.yHi⟩
  have hbs : T.yLo ≤ b := by have := hm.bottom; omega
  have hs : South.cells ⊆ T.cells := Rect.cells_subset hm.left hm.right hbs (by change b+1 ≤ T.yHi; rw [hb]; exact hyt.trans hm.top)
  have he : East.cells ⊆ T.cells := Rect.cells_subset (hm.left.trans hxr) hm.right hbs hm.top
  obtain ⟨y,hy,ry⟩ := (ht.restrict hs).exists_light_row hh
  obtain ⟨x,hx,cx⟩ := (ht.restrict he).exists_light_col hh
  obtain ⟨yb,yt⟩ := mem_Ico.mp hy
  obtain ⟨xl,xr⟩ := mem_Ico.mp hx
  rw [hb] at yt
  have lower (u : ℕ × ℕ) (hu : u ∈ (R.scale h).vertices) : c (R.xLo*h,y) ≤ c u :=
    hc ⟨(Rect.mem_vertices.mp hu).1.1, yt.le.trans (Rect.mem_vertices.mp hu).2.1⟩
  have upper (u : ℕ × ℕ) (hu : u ∈ (R.scale h).vertices) : c u ≤ c (x,R.yHi*h) :=
    hc ⟨(Rect.mem_vertices.mp hu).1.2.trans xl, (Rect.mem_vertices.mp hu).2.2⟩
  have hpath := corner_path_bill hc ⟨pxl.trans (pxr.trans xl),xr.le⟩ ⟨yb,yt.le.trans (pyb.trans pyt)⟩
  have hpath' := Nat.cast_le (α := ℝ) |>.2 hpath
  rw [Nat.cast_sub ((lower p hp).trans (upper p hp)), Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at hpath'
  calc
    _ ≤ (c (x,R.yHi*h) : ℝ) - c (R.xLo*h,y) := abs_sub_le_of_le_of_le
      (Nat.cast_le.mpr (lower p hp)) (Nat.cast_le.mpr (upper p hp))
      (Nat.cast_le.mpr (lower p' hp')) (Nat.cast_le.mpr (upper p' hp'))
    _ ≤ _ := hpath'.trans (add_le_add ry cx)
    _ = _ := by
      have heq : R.xHi+1-R.xLo + (R.yHi-b) = R.xHi-R.xLo + (R.yHi-R.yLo) + 2 := by omega
      rw [← heq, Nat.cast_add]; ring

end E101.RankBill
