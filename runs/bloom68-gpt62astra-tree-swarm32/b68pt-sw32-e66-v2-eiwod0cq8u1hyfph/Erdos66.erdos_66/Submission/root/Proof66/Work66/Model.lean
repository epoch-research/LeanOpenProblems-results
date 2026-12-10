import FormalConjecturesUtil

/-! Finite digit masks and the cell-state model. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66
structure Slot where
  p : ℕ
  S : ℕ
  C : ℕ
  hp : 1 < p
  hS : 1 < S
  hC : 0 < C
  val : ℕ → ℕ → ℕ
  col : ℕ → ℕ → ℕ
  hval : ∀ u x, val u x < p
  hcol : ∀ u x, col u x < C

namespace Slot
def size (l : Slot) := l.p * l.S * l.p * l.S
def x (l : Slot) (z : ℕ) := z % l.p
def gx (l : Slot) (z : ℕ) := z / l.p % l.S
def y (l : Slot) (z : ℕ) := z / l.p / l.S % l.p
def gy (l : Slot) (z : ℕ) := z / l.p / l.S / l.p % l.S
def mask (l : Slot) (u z : ℕ) : Prop := l.y z = l.val u (l.x z)
abbrev Obs (l : Slot) := (Fin l.S × Fin l.S) × Fin l.C
def obs (l : Slot) (u z : ℕ) : l.Obs :=
  ((⟨l.gx z, Nat.mod_lt _ (Nat.zero_lt_one.trans l.hS)⟩, ⟨l.gy z, Nat.mod_lt _ (Nat.zero_lt_one.trans l.hS)⟩),
   ⟨l.col u (l.x z), l.hcol _ _⟩)
theorem size_gt_one (l : Slot) : 1 < l.size := by
  exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le l.hp l.hS.le) l.hp.le) l.hS.le
end Slot

structure Layout where
  slot : ℕ → Slot
  bot : ℕ → ℕ
  J : ℕ → ℕ
  bot_le : ∀ i, bot i ≤ i
  hJ : ∀ i, 0 < J i

namespace Layout
def M (L : Layout) (i : ℕ) := ∏ s ∈ range i, (L.slot s).size
def D (L : Layout) (i : ℕ) := L.M (L.bot i)
def active (L : Layout) (i : ℕ) := Ico (L.bot i) i
def P (L : Layout) (i : ℕ) := ∏ s ∈ L.active i, (L.slot s).p
def N (L : Layout) (i : ℕ) := L.M (i+4)
def dig (L : Layout) (s a : ℕ) := a / L.M s % (L.slot s).size
def tag (L : Layout) (i a : ℕ) := a % L.J i
def eligible (L : Layout) (i a : ℕ) : Prop := ∀ s ∈ L.active i, (L.slot s).mask (L.tag i a) (L.dig s a)
abbrev State (L : Layout) (i : ℕ) := Fin (L.D i) × ((s : L.active i) → (L.slot s).Obs)
theorem M_pos (L : Layout) (i : ℕ) : 0 < L.M i := Finset.prod_pos fun s _ => (L.slot s).size_gt_one.le.trans_lt' Nat.zero_lt_one
def want (L : Layout) (i a : ℕ) : L.State i :=
  (⟨a % L.D i, Nat.mod_lt _ (L.M_pos _)⟩, fun s => (L.slot s).obs (L.tag i a) (L.dig s a))
def cell (L : Layout) (i a : ℕ) := a / L.M i
def InStage (L : Layout) (i a : ℕ) : Prop := L.N i ≤ a ∧ a < L.N (i+1)
def stage (L : Layout) (a : ℕ) := Nat.findGreatest (fun i => L.N i ≤ a) a
abbrev Sample (L : Layout) := (z : ℕ × ℕ) → Option (L.State z.1)
def realization (L : Layout) (ω : L.Sample) : Set ℕ :=
  {a | let i := L.stage a; L.InStage i a ∧ L.eligible i a ∧ ω (i,L.cell i a) = some (L.want i a)}
end Layout
end E66
