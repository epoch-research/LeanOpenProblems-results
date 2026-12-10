import Mathlib

/-! # Binary decision trees with successful and unsuccessful leaves -/
namespace RotorWalk

inductive Prog where
  | leaf (ok : Bool)
  | fork (plus minus : Prog)
  deriving DecidableEq

namespace Prog

def Site : Prog → Type
  | .leaf _ => Empty
  | .fork p m => Unit ⊕ (Site p ⊕ Site m)

instance siteFinite : (t : Prog) → Fintype t.Site
  | .leaf _ => inferInstanceAs (Fintype Empty)
  | .fork p m => by
    letI := siteFinite p
    letI := siteFinite m
    exact inferInstanceAs (Fintype (Unit ⊕ (p.Site ⊕ m.Site)))

instance siteDecEq : (t : Prog) → DecidableEq t.Site
  | .leaf _ => inferInstanceAs (DecidableEq Empty)
  | .fork p m => by
    letI := siteDecEq p
    letI := siteDecEq m
    exact inferInstanceAs (DecidableEq (Unit ⊕ (p.Site ⊕ m.Site)))

def start : (t : Prog) → t.Site ⊕ Bool
  | .leaf b => .inr b
  | .fork _ _ => .inl (.inl ())

/-- A transition within the tree, or a Boolean terminal. -/
def dest : (t : Prog) → t.Site → Bool → t.Site ⊕ Bool
  | .leaf _, i, _ => i.elim
  | .fork p m, .inl _, b => if b then p.start.map (Sum.inr ∘ Sum.inl) id
                                      else m.start.map (Sum.inr ∘ Sum.inr) id
  | .fork p _, .inr (.inl i), b => (p.dest i b).map (Sum.inr ∘ Sum.inl) id
  | .fork _ m, .inr (.inr i), b => (m.dest i b).map (Sum.inr ∘ Sum.inr) id

/-- Successful leaves return to the root; failed leaves drain to a sink. -/
def edge (t : Prog) (root : t.Site) (b : Bool) (i : t.Site) : Option t.Site :=
  match t.dest i b with
  | .inl j => some j
  | .inr ok => if ok then some root else none

/-- Run one walk without resetting, using one bit at each internal vertex. -/
def run : (t : Prog) → (t.Site → Bool) → Bool
  | .leaf b, _ => b
  | .fork p m, x => if x (.inl ()) then p.run (fun i => x (.inr (.inl i)))
                    else m.run (fun i => x (.inr (.inr i)))

/-- Probability of success for a fair independent branch choice. -/
noncomputable def prob : Prog → ℝ
  | .leaf b => if b then 1 else 0
  | .fork p m => (prob p + prob m) / 2

/-- Along every successful root-to-leaf path, the sum of step signs equals `h`. -/
def Good : Prog → ℤ → Prop
  | .leaf b, h => b = true → h = 0
  | .fork p m, h => p.Good (h-1) ∧ m.Good (h+1)

end Prog
end RotorWalk
