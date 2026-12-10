import Submission.Tables.Wheel

/-! The two counterexample queries. A value at a wheel site is a *whole*
5-bit mask. The extra selector site is an index at which the words differ,
not a mask/point of the wheel. In the phase query it is unused.

Use 0,1 for the members of the first internal pair; name 4 is exterior.
In the parity query slots 0 and 1 are both internal (hence complementary).
In the phase query word 0 is internal on even slots, word 1 on odd slots.
Neither query fixes the remainder of either word or enumerates any orbits. -/

namespace Erdos508.Tables.Checked

inductive Site where
  | fixed (i : Fin 7)
  | cell (a : Fin 2) (i : Fin 7) (k : Fin 6)
  | selector
  deriving DecidableEq, Lean.ToExpr

def Site.id : Site → Nat
  | .fixed i => i.val
  | .cell a i k => 7+42*a.val+6*i.val+k.val
  | .selector => 91

theorem Site.id_injective : Function.Injective Site.id := by
  intro x y h
  cases x <;> cases y <;> simp [id] at * <;> omega

abbrev Code := Fin 32
abbrev Assignment := Site → Code

def bit (i : Nat) := 2^i

def dom (flip : Bool) : Site → Nat
  | .selector => 63
  | .fixed i => if i = 6 then bit 15 else 0x7ffffffe
  | .cell a i k =>
    if i ≠ 6 then 0x117177e -- nonempty lists of size ≤ 2
    else if a = 0 ∧ k = 0 then bit 3
    else if !flip && (a == 0) && (k == 1) then bit 12
    else if !flip then 0x1171668 -- pairs or the singleton exterior
    else if a.val = k.val % 2 then 0x1668 -- internal pairs
    else 0x1170000 -- regular lists containing the exterior

def two (m : Nat) : Bool := m &&& (m-1) != 0
def pinB (m n : Nat) := (m &&& n == 0) || (two m && two n)
def coneB (p m n : Nat) := !two (p &&& (p-1)) || two (p ^^^ (p &&& (m ||| n)))
def subB (m n : Nat) := m &&& n == m

inductive Edge where
  | pin (a : Fin 2) (i : Fin 7) (k : Fin 6)
  | row (a : Fin 2) (i : Fin 7) (k : Fin 6)
  | rim (a : Fin 2) (i k : Fin 6)
  | spoke (a : Fin 2) (i k : Fin 6)
  | inclusion (a : Fin 2) (r : Return)
  | menu (a : Fin 2) (r : Return) (b : Fin 2) (l : Fin 6)
  | hubCone (a : Fin 2) (k : Fin 6)
  deriving Lean.ToExpr

structure Binary where
  s : Site
  t : Site
  ok : Nat → Nat → Bool

def Edge.rule : Edge → Binary
  | .pin a i k => ⟨.cell a i k, .fixed i, pinB⟩
  | .row a i k => ⟨.cell a i k, .cell a i (k+1), fun m n => m &&& n == 0⟩
  | .rim a i k => ⟨.cell a i.castSucc k, .cell a (i+1).castSucc k, fun m n => m &&& n == 0⟩
  | .spoke a i k => ⟨.cell a i.castSucc k, .cell a 6 k, fun m n => m &&& n == 0⟩
  | .inclusion a r => ⟨.cell a r.row r.col, .fixed r.dest, subB⟩
  | .menu a r b l => ⟨.cell a r.row r.col, .cell b r.dest l, fun m n => !subB n m⟩
  | .hubCone a k => ⟨.cell a 6 k, .cell a 6 (k+3), coneB 15⟩

inductive Triple where
  | cone (a : Fin 2) (i k : Fin 6)
  | change (k : Fin 6)
  | diverse (a : Fin 2)
  deriving Lean.ToExpr

structure Ternary where
  p : Site
  s : Site
  t : Site
  ok : Nat → Nat → Nat → Bool

def Triple.rule (flip : Bool) : Triple → Ternary
  | .cone a i k => ⟨.fixed i.castSucc, .cell a i.castSucc k, .cell a i.castSucc (k+3), coneB⟩
  | .change k => ⟨.selector, .cell 0 6 k, .cell 1 6 k, fun j m n => flip || (j != k.val) || (m != n)⟩
  | .diverse a =>
    let k : Fin 6 := a.castLE (by decide)
    ⟨.cell a 6 k, .cell a 6 (k+2), .cell a 6 (k+4), fun m n p => !flip || (m != n) || (m != p)⟩

structure Model (flip : Bool) (X : Assignment) : Prop where
  domain : ∀ s, (dom flip s).testBit (X s).val = true
  binary : ∀ e : Edge, let r := e.rule; r.ok (X r.s) (X r.t) = true
  ternary : ∀ e : Triple, let r := e.rule flip; r.ok (X r.p) (X r.s) (X r.t) = true

end Erdos508.Tables.Checked
