import Submission.E101.Additive.PivotData

/-! The fixed inner core of `A,B,C,D,D`. A word is written in base three,
most significant digit first. Slot names are *formal keys*, not values
obtained by specializing at some convenient ratio. -/
namespace E101.Terminal.Pivot

inductive Role | A | B | C | D deriving Repr, DecidableEq, Inhabited
open Role
instance : Fintype Role := ⟨{A,B,C,D}, by intro r; cases r <;> decide⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def Role.num : Role → Nat | A => 0 | B => 1 | C => 2 | D => 3
def Role.count : Role → Nat | D => 63 | _ => 45
abbrev Slot (r : Role) := Fin r.count
abbrev Cell := Fin 225
abbrev Factor := Fin 5

def out (b : Bool) : Role := if b then D else C
def digit (w : Nat) (i : Factor) : Fin 3 := Fin.ofNat 3 (w / 3^(4-i.val))

inductive Atom | zero | one | negOne | z | negZ | zm1 | oneMz | zmz2
  deriving Repr, DecidableEq, Inhabited

/-- The coefficients of `x`, `y`, `x+y`, `x+zy` on a factor. -/
def tag (r : Role) (i : Factor) (d : Fin 3) : Atom := Id.run do
  if d = 0 then return .zero
  let first := d == 1
  match r,i.val with
  | A,0 => return if first then .negOne else .negZ
  | A,1 => return .z
  | A,2 => return if first then .z else .zero
  | A,_ => return if first then .one else .zero
  | B,0 => return .one
  | B,1 => return if first then .negZ else .negOne
  | B,_ => return if first then .zero else .one
  | C,0 => return if first then .zero else .oneMz
  | C,1 => return if first then .zero else .zm1
  | C,2 => return if first then .z else .one
  | C,_ => return .one
  | D,0 => return if first then .zm1 else .zero
  | D,1 => return if first then .zmz2 else .zero
  | D,2 => return .z
  | D,_ => return if first then .one else .z

def word (i : Cell) := words[i.val]?.getD 0
def rep (r : Role) (j : Slot r) := (reps[r.num]?.getD #[])[j.val]?.getD 0
def slot (r : Role) (i : Cell) : Slot r :=
  ⟨(slots[r.num]?.getD #[])[i.val]?.getD 0, by revert r i; decide +kernel⟩
def key (r : Role) (j : Slot r) (a : Factor) := tag r a (digit (rep r j) a)

theorem key_slot (r : Role) (i : Cell) (a : Factor) :
    key r (slot r i) a = tag r a (digit (word i) a) := by revert r i a; decide +kernel

/-- In the untrimmed product a fiber size is the product of its five
per-factor multiplicities. A wire is a leaf exactly when none repeat. -/
def passes (w : Nat) := decide (∀ r : Role, ∃ i : Factor, ∃ e : Fin 3,
  e ≠ digit w i ∧ tag r i e = tag r i (digit w i))

theorem trimmed_words : words.toList = (List.range 243).filter passes := by decide +kernel

theorem core_stable (r : Role) (j : Slot r) : ∃ i k : Cell, i ≠ k ∧ slot r i = j ∧ slot r k = j := by
  let p := ((twoSites[r.num]?.getD #[])[j.val]?).getD (0,0)
  refine ⟨Fin.ofNat 225 p.1,Fin.ofNat 225 p.2,?_⟩
  dsimp only [p]; revert r j; decide +kernel

theorem key_inj (r : Role) {i j : Slot r} (h : ∀ f, key r i f = key r j f) : i = j := by
  let f (j : Slot r) := List.ofFn (key r j)
  have hn : (List.ofFn f).Nodup := by dsimp only [f]; clear h i j; revert r; decide +kernel
  exact List.nodup_ofFn.mp hn (congrArg List.ofFn (funext h))

def pairSites (b : Bool) (j : Slot (out b)) : Cell × Cell :=
  let p := ((fibers[b.toNat]?.getD #[])[j.val]?).getD (0,0)
  (Fin.ofNat 225 p.1, Fin.ofNat 225 p.2)

theorem pairSites_spec (b : Bool) (j : Slot (out b)) :
    let (u,v) := pairSites b j
    slot (out b) u = j ∧ slot (out b) v = j ∧ slot B u ≠ slot B v := by revert b j; decide +kernel

def triple (i : Fin 234) : Bool × Cell × Cell × Cell :=
  let (r,u,v,w) := triples[i.val]?.getD (2,0,0,0)
  (r == 3, Fin.ofNat 225 u, Fin.ofNat 225 v, Fin.ofNat 225 w)

theorem triple_spec (i : Fin 234) :
    let (b,u,v,w) := triple i
    slot (out b) u = slot (out b) w ∧ slot (out b) v = slot (out b) w := by revert i; decide +kernel

end E101.Terminal.Pivot
