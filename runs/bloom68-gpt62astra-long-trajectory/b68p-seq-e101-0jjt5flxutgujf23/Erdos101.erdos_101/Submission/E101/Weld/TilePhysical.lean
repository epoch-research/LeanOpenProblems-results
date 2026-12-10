import Submission.E101.Weld.Tiles
import Submission.E101.Stationary.CrossGeometry
import Mathlib.Tactic

/-! # The actual finite drawing and its half-open physical tiles

The lab units are those of `Process.Valid`: speeds in `[-1,1]`, sup-spacing
at least one. The finite bank can be the union of the full offset strips in
the needed halo. It is **not** required to be a four-capped drawing, to have
distinct speeds, or to preserve any unmarked crossing in a later lift.
Tile `z` has lower left corner `s*z`; the offset strip is read at that corner.
-/
namespace E101.Weld
open Finset
open scoped Classical
noncomputable section

structure Patch (W P : Type*) where
  bank : Finset W
  sites : Finset P
  vel : W → ℝ
  off : W → ℝ
  pos : P → ℝ × ℝ
  role : W → Fin 4
  slot : P → Fin 4 → W
  live : ∀ p ∈ sites, ∀ a, slot p a ∈ bank
  port : ∀ p ∈ sites, ∀ a, role (slot p a) = a
  speed : ∀ i ∈ bank, |vel i| ≤ 1
  onWire : ∀ p ∈ sites, ∀ a, (pos p).2 = off (slot p a) + vel (slot p a)*(pos p).1
  separated : ∀ p ∈ sites, ∀ q ∈ sites, p ≠ q → 1 ≤ dist (pos p) (pos q)

/-- One address even for a site or a many-way crossing on the grid boundary. -/
def addr (s : ℕ) (p : ℝ × ℝ) : Tile := (⌊p.1/s⌋, ⌊p.2/s⌋)

def side (s n : ℕ) := (2*n+1)*s

private theorem axis {s : ℕ} (hs : 0 < s) {x : ℝ} {z : ℤ} {n : ℕ}
    (h : z-n ≤ ⌊x/s⌋ ∧ ⌊x/s⌋ ≤ z+n) :
    ((z-n : ℤ) : ℝ)*s ≤ x ∧ x < ((z+n+1 : ℤ) : ℝ)*s := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  exact ⟨(le_div_iff₀ hp).mp (Int.le_floor.mp h.1),
    (div_lt_iff₀ hp).mp (Int.floor_lt.mp (show ⌊x/s⌋ < z+n+1 by omega))⟩

private theorem axis_abs {s : ℕ} (hs : 0 < s) {x : ℝ} {z : ℤ} {n : ℕ}
    (h : z-n ≤ ⌊x/s⌋ ∧ ⌊x/s⌋ ≤ z+n) : |x-(z:ℝ)*s| ≤ side s n := by
  obtain ⟨a,b⟩ := axis hs h
  push_cast at a b
  simp only [side,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) s)]

theorem within {s n : ℕ} (hs : 0 < s) {q : ℝ × ℝ} {z : Tile} (h : addr s q ∈ square z n) :
    |q.1-(z.1:ℝ)*s| ≤ side s n ∧ |q.2-(z.2:ℝ)*s| ≤ side s n :=
  ⟨axis_abs hs (mem_square.mp h).1,axis_abs hs (mem_square.mp h).2⟩

namespace Patch
variable {W P : Type*} (D : Patch W P)

def rows (s : ℕ) (z : Tile) := D.sites.filter fun p => addr s (D.pos p) = z

def wires (A : ℝ) (s : ℕ) (z : Tile) := D.bank.filter fun i =>
  |D.off i + D.vel i*((z.1:ℝ)*s) - (z.2:ℝ)*s| ≤ A*s

def On (q : ℝ × ℝ) (i : W) : Prop := q.2 = D.off i + D.vel i*q.1

theorem offset_bound {s n : ℕ} (hs : 0 < s) {z : Tile} {q : ℝ × ℝ} (hq : addr s q ∈ square z n)
    {i : W} (hi : i ∈ D.bank) (hit : D.On q i) :
    |D.off i + D.vel i*((z.1:ℝ)*s) - (z.2:ℝ)*s| ≤ 2 * side s n := by
  obtain ⟨t,y⟩ := within hs hq
  calc _ = |(q.2-(z.2:ℝ)*s) - D.vel i*(q.1-(z.1:ℝ)*s)| := by rw [hit]; ring_nf
       _ ≤ |q.2-(z.2:ℝ)*s| + |D.vel i*(q.1-(z.1:ℝ)*s)| := abs_sub ..
       _ ≤ side s n + 1 * side s n := add_le_add y (by rw [abs_mul]; gcongr; exact D.speed i hi)
       _ = _ := by ring

theorem listed {A : ℝ} (hA : 2 ≤ A) {s : ℕ} (hs : 0 < s) {q : ℝ × ℝ} {i : W}
    (hi : i ∈ D.bank) (hit : D.On q i) : i ∈ D.wires A s (addr s q) := by
  refine mem_filter.mpr ⟨hi,?_⟩
  have h := D.offset_bound hs (z := addr s q) (n := 0) (by simp) hi hit
  simpa [side] using h.trans (by simp [side]; gcongr : 2*(side s 0 : ℝ) ≤ A*s)

theorem slot_listed {A : ℝ} (hA : 2 ≤ A) {s : ℕ} (hs : 0 < s) {z : Tile} {p : P}
    (hp : p ∈ D.rows s z) (a : Fin 4) : D.slot p a ∈ D.wires A s z := by
  obtain ⟨h,e⟩ := mem_filter.mp hp
  exact e ▸ D.listed hA hs (D.live p h a) (D.onWire p h a)

/-- A whole wire has at most `L` separated sites in a physical square of
integer side `L`. Count the half-open *unit time bins*, not tile visits. -/
theorem wire_load {s n : ℕ} (hs : 0 < s) {z : Tile} {F : Finset P} {i : W}
    (hi : i ∈ D.bank) (sub : F ⊆ D.sites) (box : ∀ p ∈ F, addr s (D.pos p) ∈ square z n)
    (hits : ∀ p ∈ F, D.On (D.pos p) i) : F.card ≤ side s n := by
  let bins := Ico ((z.1-n)*(s:ℤ)) ((z.1+n+1)*(s:ℤ))
  have range' (p) (hp : p ∈ F) : ⌊(D.pos p).1⌋ ∈ bins := by
    obtain ⟨l,r⟩ := axis hs (mem_square.mp (box p hp)).1
    exact mem_Ico.mpr ⟨Int.le_floor.mpr (by push_cast at *; exact l),
      Int.floor_lt.mpr (by push_cast at *; exact r)⟩
  have inj : Set.InjOn (fun p => ⌊(D.pos p).1⌋) F := by
    intro p hp q hq eqn
    by_contra ne
    have lb := D.separated p (sub hp) q (sub hq) ne
    have ht : |(D.pos p).1-(D.pos q).1| < 1 := by
      have a := Int.floor_le (D.pos p).1; have b := Int.lt_floor_add_one (D.pos p).1
      change ⌊(D.pos p).1⌋ = ⌊(D.pos q).1⌋ at eqn
      rw [eqn] at a b
      rw [abs_lt]; constructor <;> linarith [Int.floor_le (D.pos q).1,Int.lt_floor_add_one (D.pos q).1]
    have hh : |(D.pos p).2-(D.pos q).2| < 1 := calc
      _ = |D.vel i| * |(D.pos p).1-(D.pos q).1| := by rw [hits p hp,hits q hq,← abs_mul]; ring_nf
      _ ≤ 1 * |(D.pos p).1-(D.pos q).1| := by gcongr; exact D.speed _ hi
      _ < _ := by simpa using ht
    exact (not_lt_of_ge lb) (max_lt ht hh)
  apply (card_le_card_of_injOn _ range' inj).trans
  simp only [bins,Int.card_Ico,side]
  rw [show (z.1+n+1)*(s:ℤ)-(z.1-n)*s = (2*(n:ℤ)+1)*s by ring]
  simp

/-- Inverse gap in integer units; `4 ≤ d*gap` suffices. Only the two
indicated ports are compared; parallel names inside a port are legal. -/
def PortGap (d : ℕ) : Prop := ∀ i ∈ D.bank, D.role i = 0 → ∀ j ∈ D.bank, D.role j = 1 →
  4 ≤ (d:ℝ)*|D.vel i-D.vel j|

def cross (ij : W × W) := Stationary.crossPoint (D.vel ij.1) (D.vel ij.2) (D.off ij.1) (D.off ij.2)

def radius (d n : ℕ) := (d+2)*(2*n+1)

private theorem axis_addr {s k : ℕ} (hs : 0 < s) {x : ℝ} {z : ℤ}
    (hd : |x-(z:ℝ)*s| ≤ (k:ℝ)*s) : z-k ≤ ⌊x/s⌋ ∧ ⌊x/s⌋ ≤ z+k := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  obtain ⟨l,r⟩ := abs_le.mp hd
  constructor
  · apply Int.le_floor.mpr; rw [le_div_iff₀ hp]; push_cast; linarith
  · apply Int.le_of_lt_add_one; apply Int.floor_lt.mpr; rw [div_lt_iff₀ hp]; push_cast; nlinarith

/-- Two possibly different sites in the original square supply two whole
wires. Their *unmarked* intersection is assigned to the enlarged square. -/
theorem cross_addr {d s n : ℕ} (gap : D.PortGap d) (hs : 0 < s) {z : Tile} {p q : ℝ × ℝ}
    (hp : addr s p ∈ square z n) (hq : addr s q ∈ square z n)
    {i j : W} (hi : i ∈ D.bank) (ri : D.role i = 0) (hj : j ∈ D.bank) (rj : D.role j = 1)
    (hit : D.On p i) (hit' : D.On q j) : addr s (D.cross (i,j)) ∈ square z (radius d n) := by
  let t := (z.1:ℝ)*s; let y := (z.2:ℝ)*s; let L : ℝ := side s n
  let a := D.off i + D.vel i*t-y; let b := D.off j + D.vel j*t-y
  have ha : |a| ≤ 2*L := D.offset_bound hs hp hi hit
  have hb : |b| ≤ 2*L := D.offset_bound hs hq hj hit'
  have hgap := gap i hi ri j hj rj
  have ne : D.vel i ≠ D.vel j := by rintro he; norm_num [he] at hgap
  let c := D.cross (i,j)
  obtain ⟨e,f⟩ : D.On c i ∧ D.On c j := Stationary.crossPoint_solves ne _ _
  have hg : 0 < |D.vel i-D.vel j| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have prod : |c.1-t| * |D.vel i-D.vel j| = |b-a| := by
    rw [← abs_mul]; congr 1; dsimp [a,b]; change c.2 = _ at e f; linear_combination f-e
  have ct : |c.1-t| ≤ (d:ℝ)*L := by
    apply le_of_mul_le_mul_right _ hg
    calc _ = |b-a| := prod
         _ ≤ 2*L + 2*L := (abs_sub ..).trans (add_le_add hb ha)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hgap (show 0 ≤ L by positivity)]
  have cy : |c.2-y| ≤ ((d:ℝ)+2)*L := calc
    _ = |a + D.vel i*(c.1-t)| := by rw [e]; dsimp [a]; ring_nf
    _ ≤ |a| + |D.vel i| * |c.1-t| := by rw [← abs_mul]; exact abs_add_le ..
    _ ≤ 2*L + 1*((d:ℝ)*L) := add_le_add ha (mul_le_mul (D.speed _ hi) ct (abs_nonneg _) zero_le_one)
    _ = _ := by ring
  have scale : ((d:ℝ)+2)*L = (radius d n : ℝ)*s := by simp [radius,L,side]; ring
  apply mem_square.mpr
  exact ⟨axis_addr hs (ct.trans (by rw [← scale]; nlinarith [show 0 ≤ L by positivity])),
    axis_addr hs (cy.trans_eq scale)⟩

end Patch
end
end E101.Weld
