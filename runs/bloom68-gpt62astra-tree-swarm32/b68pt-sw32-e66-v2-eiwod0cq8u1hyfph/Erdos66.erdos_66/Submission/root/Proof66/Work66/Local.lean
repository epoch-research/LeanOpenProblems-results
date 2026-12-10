import Submission.Proof66.Work66.Model
/-! Local solution tables. A pair of field coordinates can have two possible overflow bits. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Slot
variable (l : Slot)
/-- Solutions of simultaneous horizontal and vertical addition in one field chart,
with `sx, sy` the two prescribed field sums (not the integer digits before carry correction). -/
def roots (u v sx sy : ℕ) : Finset (ℕ × ℕ) :=
  ((range l.p) ×ˢ (range l.p)).filter fun q =>
    (q.1 + q.2) % l.p = sx ∧ (l.val u q.1 + l.val v q.2) % l.p = sy

theorem mem_roots {u v sx sy x x' : ℕ} : (x,x') ∈ l.roots u v sx sy ↔
    x < l.p ∧ x' < l.p ∧ (x+x')%l.p = sx ∧ (l.val u x + l.val v x') % l.p = sy := by
  simp [roots,and_assoc]

def regular (u v sx sy : ℕ) : Prop :=
  Set.InjOn (fun q : ℕ × ℕ => l.col u q.1) ↑(l.roots u v sx sy)

/-- The carry bits over a boundary of size `d`; for `a+b=n` this is the incoming carry
into the portion above that boundary. -/
def carry (d a b : ℕ) : ℕ := if d ≤ a%d + b%d then 1 else 0

/-- Undo one incoming bit before interpreting a field digit as a modular target. -/
def shift (d e z : ℕ) := (z + d - e) % d

def incomingX (s M a b : ℕ) := carry M a b

def incomingY (M a b : ℕ) := carry (M*l.p*l.S) a b

abbrev Rec := ℕ × ℕ × ℕ × ℕ
/-- Root record: two colour values and the two overflow bits after restoring the inputs. -/
def recOf (u v ex ey : ℕ) (q : ℕ × ℕ) : Rec :=
  (l.col u q.1, l.col v q.2, (q.1+q.2+ex)/l.p, (l.val u q.1+l.val v q.2+ey)/l.p)

def recordSet (u v ex ey z : ℕ) : Finset Rec :=
  (l.roots u v (shift l.p ex (l.x z)) (shift l.p ey (l.y z))).image (l.recOf u v ex ey)

theorem card_recordSet_le {u v ex ey z : ℕ} (h : ∀ sx sy,(l.roots u v sx sy).card ≤ 2) :
    (l.recordSet u v ex ey z).card ≤ 2 := card_image_le.trans (h _ _)
end E66.Slot

namespace E66.Layout
open E66.Slot
variable (L : Layout)
/-- For a representation `(a,b)` with summand stages `i,j`, every shared slot uses uniquely
coloured horizontal roots on the actual modular target. -/
def regularPair (i j a b : ℕ) : Prop := ∀ s ∈ L.active i ∩ L.active j,
  (L.slot s).regular (L.tag i a) (L.tag j b)
    (((L.slot s).x (L.dig s a) + (L.slot s).x (L.dig s b)) % (L.slot s).p)
    (((L.slot s).y (L.dig s a) + (L.slot s).y (L.dig s b)) % (L.slot s).p)
end E66.Layout
