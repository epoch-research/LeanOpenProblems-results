import Submission.E101.Geometry.RankBillPath

/-!
# Short oscillation from aligned tile tests

For a pair of closed lattice vertices take floor of their coordinate minima,
**ceiling** of their maxima. A maximum on a tile boundary requires no extra
core tile. If the sup-distance is `≤ 3h`, this core has widths at most four
tiles; the south and east strips cost at most five tiles each. The bound is
`10 U h`, with no factor depending on the subdivision `q`. Applying the same
strip estimate to the full square gives `4 U r`, `r=q*h`.
-/

namespace E101.RankBill
open Finset

namespace Rect

/-- Smallest aligned *closed* rectangle enclosing the pair, in units of `h`.
It can have width zero (e.g. two vertices on the same aligned vertical edge). -/
def coverPair (h : ℕ) (p s : ℕ × ℕ) : Rect :=
  ⟨min p.1 s.1 / h, max p.1 s.1 ⌈/⌉ h, min p.2 s.2 / h, max p.2 s.2 ⌈/⌉ h⟩

private theorem le_ceil_mul {h : ℕ} (hh : 0 < h) (x : ℕ) : x ≤ (x ⌈/⌉ h)*h := by
  simpa only [Nat.mul_comm h] using ((ceilDiv_le_iff_le_mul hh).1 (le_refl (x ⌈/⌉ h)))

theorem mem_coverPair {h : ℕ} (hh : 0 < h) (p s : ℕ × ℕ) :
    p ∈ ((coverPair h p s).scale h).vertices ∧ s ∈ ((coverPair h p s).scale h).vertices := by
  have xlo := Nat.div_mul_le_self (min p.1 s.1) h
  have xhi := le_ceil_mul hh (max p.1 s.1)
  have ylo := Nat.div_mul_le_self (min p.2 s.2) h
  have yhi := le_ceil_mul hh (max p.2 s.2)
  simp only [mem_vertices, coverPair, scale]
  exact ⟨⟨⟨xlo.trans (min_le_left ..), (le_max_left ..).trans xhi⟩,
    ylo.trans (min_le_left ..), (le_max_left ..).trans yhi⟩,
    ⟨xlo.trans (min_le_right ..), (le_max_right ..).trans xhi⟩,
    ylo.trans (min_le_right ..), (le_max_right ..).trans yhi⟩

/-- No need to postulate the existence of bracketing test tiles: taking the
aligned hull of two vertices of `R` preserves its path margins. -/
theorem coverPair_pathMargin {h : ℕ} (hh : 0 < h) {R T : Rect} (hm : R.PathMargin T)
    {p s : ℕ × ℕ} (hp : p ∈ (R.scale h).vertices) (hs : s ∈ (R.scale h).vertices) :
    (coverPair h p s).PathMargin T := by
  have one {l r x y : ℕ} (hx : l*h ≤ x ∧ x ≤ r*h) (hy : l*h ≤ y ∧ y ≤ r*h) :
      l ≤ min x y / h ∧ (max x y ⌈/⌉ h) ≤ r := by
    refine ⟨(Nat.le_div_iff_mul_le hh).2 (le_min hx.1 hy.1), (ceilDiv_le_iff_le_mul hh).2 ?_⟩
    rw [Nat.mul_comm]; exact max_le hx.2 hy.2
  have X := one (mem_vertices.mp hp).1 (mem_vertices.mp hs).1
  have Y := one (mem_vertices.mp hp).2 (mem_vertices.mp hs).2
  exact ⟨hm.left.trans X.1, X.2.trans_lt hm.right, hm.bottom.trans_le Y.1, Y.2.trans hm.top⟩

private theorem ceil_sub_floor_le {h x y d : ℕ} (hh : 0 < h) (hd : Nat.dist x y ≤ d*h) :
    (max x y ⌈/⌉ h) - (min x y / h) ≤ d+1 := by
  rw [Nat.dist_eq_max_sub_min] at hd
  have hlo : min x y < (min x y / h + 1)*h := by
    simpa only [Nat.mul_comm h] using Nat.lt_mul_div_succ (min x y) hh
  have hb : max x y ⌈/⌉ h ≤ min x y / h + (d+1) := (ceilDiv_le_iff_le_mul hh).2 (calc
    max x y ≤ min x y + d*h := by omega
    _ ≤ (min x y / h + 1)*h + d*h := Nat.add_le_add_right hlo.le _
    _ = _ := by ring)
  omega

theorem coverPair_widths {h d : ℕ} (hh : 0 < h) {p s : ℕ × ℕ}
    (hd : max (Nat.dist p.1 s.1) (Nat.dist p.2 s.2) ≤ d*h) :
    (coverPair h p s).xHi - (coverPair h p s).xLo ≤ d+1 ∧
    (coverPair h p s).yHi - (coverPair h p s).yLo ≤ d+1 :=
  ⟨ceil_sub_floor_le hh (max_le_iff.mp hd).1, ceil_sub_floor_le hh (max_le_iff.mp hd).2⟩

/-- In tile units: if `a` is the lower left corner of `3S`, this is `S`.
Consequently the *unit*-side of `S` after `scale h` is `r=q*h`. Specifying `a`
instead of subtracting `r` from a natural origin avoids clipping `3S` at zero. -/
def center (a : ℕ × ℕ) (q : ℕ) : Rect := square (a.1+q) (a.2+q) q

theorem center_pathMargin (a : ℕ × ℕ) {q : ℕ} (hq : 0 < q) :
    (center a q).PathMargin (square a.1 a.2 (3*q)) := by
  constructor <;> dsimp [center, square] <;> omega

end Rect

/-- Local form for any integer rank rectangle with the indicated margins. For
vertices within `d*h` in sup-norm the constant does not involve the size of `R`. -/
theorem oscillation_near {c : ℕ × ℕ → ℕ} (hc : Monotone c) {h : ℕ} (hh : 0 < h)
    {U : ℝ} (hU : 0 ≤ U) {R T : Rect} (hm : R.PathMargin T)
    (ht : TileBound T h (fun z => (bill c z : ℝ)) U) {p s : ℕ × ℕ}
    (hp : p ∈ (R.scale h).vertices) (hs : s ∈ (R.scale h).vertices) {d : ℕ}
    (hd : max (Nat.dist p.1 s.1) (Nat.dist p.2 s.2) ≤ d*h) :
    |(c p : ℝ) - c s| ≤ (2*d+4 : ℕ)*U*h := by
  obtain ⟨hp',hs'⟩ := Rect.mem_coverPair hh p s
  have H := oscillation_on_rect hc hh (Rect.coverPair_pathMargin hh hm hp hs) ht hp' hs'
  obtain ⟨hw,hh'⟩ := Rect.coverPair_widths hh hd
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg h)
  apply mul_le_mul_of_nonneg_right _ hU
  exact Nat.cast_le.mpr (by omega)

/-- The short oscillation test of the audit, including on the north/east edges
of `S`. Only tile sums are bounded; no per-vertex bill bound is assumed. -/
theorem short_oscillation {c : ℕ × ℕ → ℕ} (hc : Monotone c) {a : ℕ × ℕ} {q h : ℕ}
    (hq : 0 < q) (hh : 0 < h) {U : ℝ} (hU : 0 ≤ U)
    (ht : TileBound (Rect.square a.1 a.2 (3*q)) h (fun z => (bill c z : ℝ)) U) {p s : ℕ × ℕ}
    (hp : p ∈ ((Rect.center a q).scale h).vertices) (hs : s ∈ ((Rect.center a q).scale h).vertices)
    (hd : max (Nat.dist p.1 s.1) (Nat.dist p.2 s.2) ≤ 3*h) :
    |(c p : ℝ) - c s| ≤ 10*U*h := by
  exact oscillation_near hc hh hU (Rect.center_pathMargin a hq) ht hp hs hd

/-- Full oscillation on the same square: `4 U r`. This follows directly by
averaging two longer strips, so not even a chaining/rounding loss is needed. -/
theorem square_oscillation {c : ℕ × ℕ → ℕ} (hc : Monotone c) {a : ℕ × ℕ} {q h : ℕ}
    (hq : 0 < q) (hh : 0 < h) {U : ℝ} (hU : 0 ≤ U)
    (ht : TileBound (Rect.square a.1 a.2 (3*q)) h (fun z => (bill c z : ℝ)) U) {p s : ℕ × ℕ}
    (hp : p ∈ ((Rect.center a q).scale h).vertices) (hs : s ∈ ((Rect.center a q).scale h).vertices) :
    |(c p : ℝ) - c s| ≤ 4*U*(q*h : ℕ) := by
  have H := oscillation_on_rect hc hh (Rect.center_pathMargin a hq) ht hp hs
  calc
    _ ≤ (q+q+2 : ℕ)*U*h := by simpa only [Rect.center, Rect.square, Nat.add_sub_cancel_left] using H
    _ ≤ (4*q : ℕ)*U*h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hU) (Nat.cast_nonneg h)
    _ = _ := by push_cast; ring

end E101.RankBill
