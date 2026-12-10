import Submission.Proof.MixedMinorHeightLaw
import Submission.Proof.FollowLocalBar
import Mathlib.Tactic

/-! Split Euclidean gauge and prices of the actual solutions of two range
equations. No field extension, real structure, or choice of a square root. -/
namespace HeightCalibrate
open Audit104.FollowLocal MixedMinor
noncomputable section
variable {F : Type*} [Field F]
abbrev Pt := Point

def D (a b : Pt F) := (a.x-b.x)*(a.y-b.y)
theorem D_symm (a b : Pt F) : D a b = D b a := by unfold D; ring

def chart (a b p : Pt F) : Pt F := ⟨(p.x-a.x)/(b.x-a.x),(p.y-a.y)*(b.x-a.x)⟩
theorem chart_D {a b : Pt F} (nz : b.x ≠ a.x) (p q : Pt F) : D (chart a b p) (chart a b q) = D p q := by
  unfold D chart; dsimp; field_simp [sub_ne_zero.mpr nz]; ring

variable (H : HeightLaw F)
def Cap (B : ℕ) (p : Pt F) := H.H p.x ≤ B ∧ H.H p.y ≤ B

variable {H} in
theorem Cap.mono {B C : ℕ} {p : Pt F} (h : Cap H B p) (le : B ≤ C) : Cap H C p := ⟨h.1.trans le,h.2.trans le⟩
theorem sub_le (a b : F) : H.H (a-b) ≤ H.H a + H.H b := by simpa [sub_eq_add_neg,H.neg] using H.add a (-b)
theorem div_le (a b : F) : H.H (a/b) ≤ H.H a + H.H b := by simpa [div_eq_mul_inv,H.inv] using H.mul a b⁻¹

section Rules
variable {H} {a b : F} {m n j : ℕ} (ha : H.H a ≤ m*j) (hb : H.H b ≤ n*j)
include ha hb
theorem priceMul : H.H (a*b) ≤ (m+n)*j := (H.mul a b).trans (add_mul m n j ▸ Nat.add_le_add ha hb)
theorem priceAdd : H.H (a+b) ≤ (m+n)*j := (H.add a b).trans (add_mul m n j ▸ Nat.add_le_add ha hb)
theorem priceSub : H.H (a-b) ≤ (m+n)*j := (sub_le H a b).trans (add_mul m n j ▸ Nat.add_le_add ha hb)
theorem priceDiv : H.H (a/b) ≤ (m+n)*j := (div_le H a b).trans (add_mul m n j ▸ Nat.add_le_add ha hb)
omit hb
theorem priceNeg : H.H (-a) ≤ m*j := by simpa [H.neg] using ha
end Rules

theorem root₂ {x u v : F} (he : x^2 = u*x+v) : H.H x ≤ H.H u + H.H v := by
  have h := H.root x ![v,u] (by simpa [Fin.sum_univ_two,add_comm] using he)
  simpa [Fin.sum_univ_two,add_comm] using h

theorem twoRange {x a b : Pt F} {B : ℕ} (ab : D b a ≠ 0) (ha : Cap H B a) (hb : Cap H B b)
    (u : H.H (D x a) ≤ B) (v : H.H (D x b) ≤ B) : Cap H (40*B) x := by
  let U := b.x-a.x; let V := b.y-a.y; let L := D x a-D x b+D b a
  have nz : U ≠ 0 ∧ V ≠ 0 := mul_ne_zero_iff.mp ab
  have hu := (sub_le H b.x a.x).trans (add_le_add hb.1 ha.1)
  have hv := (sub_le H b.y a.y).trans (add_le_add hb.2 ha.2)
  change H.H U ≤ _ at hu; change H.H V ≤ _ at hv
  have hD := (H.mul U V).trans (add_le_add hu hv)
  have hL := (H.add (D x a-D x b) (U*V)).trans (add_le_add ((sub_le H ..).trans (add_le_add u v)) hD)
  change H.H L ≤ _ at hL
  have coord (w z t r : F) (eq : z^2 = (L/w)*z + -(t*(D x a)/w))
      (cw : H.H w ≤ B+B) (ct : H.H t ≤ B+B) (cr : H.H r ≤ B) : H.H (z+r) ≤ 40*B := by
    have h := root₂ H eq; rw [H.neg] at h
    have aw := div_le H L w; have bw := div_le H (t*D x a) w; have c := H.mul t (D x a); have k := H.add z r; omega
  constructor
  · simpa only [sub_add_cancel] using coord V (x.x-a.x) U a.x (by
      dsimp [L,D,U,V]; field_simp [show b.y-a.y ≠ 0 from nz.2]; ring) hv hu ha.1
  · simpa only [sub_add_cancel] using coord U (x.y-a.y) V a.y (by
      dsimp [L,D,U,V]; field_simp [show b.x-a.x ≠ 0 from nz.1]; ring) hu hv ha.2

theorem chart_seed {a b x : Pt F} {B : ℕ} (ab : D b a ≠ 0) (hb : H.H (D b a) ≤ B)
    (u : H.H (D x a) ≤ B) (v : H.H (D x b) ≤ B) : Cap H (40*B) (chart a b x) := by
  have nz := sub_ne_zero.mp (mul_ne_zero_iff.mp ab).1
  apply twoRange H (by rwa [chart_D nz]) _ _ (by rwa [chart_D nz]) (by rwa [chart_D nz])
  · simp [Cap,chart,H.zero]
  · simpa [Cap,chart,sub_ne_zero.mpr nz,H.one,D,mul_comm] using hb

theorem norm_price {p q : Pt F} {B : ℕ} (hp : Cap H B p) (hq : Cap H B q) : H.H (D p q) ≤ 4*B := by
  have := (H.mul (p.x-q.x) (p.y-q.y)).trans (add_le_add (sub_le H ..) (sub_le H ..)); unfold D; obtain ⟨_,_⟩ := hp; obtain ⟨_,_⟩ := hq; omega

/-- The denominators are coordinates of a single unit spoke. In the ORIGINAL
site=0, pin=(1,1) gauge, these quotients are the original functions themselves. -/
theorem return_bar {a b o p x : Pt F} (ab : b.x ≠ a.x) (ox : o.x = 0) (oy : o.y = 0)
    (px : p.x = 1) (py : p.y = 1) {B : ℕ} (co : Cap H B (chart a b o))
    (cp : Cap H B (chart a b p)) (cx : Cap H B (chart a b x)) : Cap H (4*B) x := by
  have unit : D (chart a b p) (chart a b o) = 1 := by rw [chart_D ab]; simp [D,ox,oy,px,py]
  have nx := (mul_ne_zero_iff.mp (unit ▸ one_ne_zero : D (chart a b p) (chart a b o) ≠ 0)).1
  have ny := (mul_ne_zero_iff.mp (unit ▸ one_ne_zero : D (chart a b p) (chart a b o) ≠ 0)).2
  have read {u v w r : F} (eq : r = (u-w)/(v-w)) (cu : H.H u ≤ B) (cv : H.H v ≤ B) (cw : H.H w ≤ B) : H.H r ≤ 4*B := by
    rw [eq]; have := (div_le H (u-w) (v-w)).trans (add_le_add (sub_le H ..) (sub_le H ..)); omega
  constructor
  · apply read _ cx.1 cp.1 co.1; apply (eq_div_iff nx).2; simp [chart,px,ox]; ring
  · apply read _ cx.2 cp.2 co.2; apply (eq_div_iff ny).2; simp [chart,py,oy]; ring
end
end HeightCalibrate
