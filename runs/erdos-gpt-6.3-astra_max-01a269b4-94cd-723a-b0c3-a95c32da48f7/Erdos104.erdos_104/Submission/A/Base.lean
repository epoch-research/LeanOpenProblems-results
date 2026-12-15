import Submission.D.Sparse

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu
abbrev Pt := Cu.Point

def sq (v : Pt) : ℝ := v.1^2 + v.2^2
def len (v : Pt) := Real.sqrt (sq v)
def dot (v w : Pt) := v.1*w.1 + v.2*w.2
def det (v w : Pt) := v.1*w.2 - v.2*w.1
def ang (p a b : Pt) := |det (p-a) (p-b)|
def gap (p a b c : Pt) := min (ang p a b) (min (ang p b c) (ang p c a))
def cmp (K x y : ℝ) := 0 < y ∧ x ≤ K*y ∧ y ≤ K*x

def miss (a p : Pt) := |sq (p-a)-1|

/-- Two points on the first circle; actual intersections where possible. -/
def foot (a c : Pt) (i : Bool) : Pt :=
  let u := c-a
  let n := len u
  let x := min (n/2) 1
  let y := (if i then (1:ℝ) else -1) * Real.sqrt (1-x^2)
  a + ((x*u.1-y*u.2)/n,(x*u.2+y*u.1)/n)

structure Draw where
  a : ℕ → Pt
  b : ℕ → Pt
  c : ℕ → Pt
  p : Edge → Pt

abbrev Draw.x (d : Draw) (e : Edge) := d.a (fst e)
abbrev Draw.y (d : Draw) (e : Edge) := d.b (mid e)
abbrev Draw.z (d : Draw) (e : Edge) := d.c (lst e)
abbrev Draw.g (d : Draw) (e : Edge) := gap (d.p e) (d.x e) (d.y e) (d.z e)

structure Good (d : Draw) (E : System) : Prop where
  slim : Slim E
  ia : Set.InjOn d.a ↑(E.image fst)
  ib : Set.InjOn d.b ↑(E.image mid)
  ic : Set.InjOn d.c ↑(E.image lst)
  ip : Set.InjOn d.p ↑E
  reg : ∀ e ∈ E, Regular (d.p e) (d.x e) (d.y e) (d.z e)

theorem Good.real {d E} (h : Good d E) : Realized E :=
  ⟨d.a,d.b,d.c,d.p,h.ia,h.ib,h.ic,h.ip,h.reg⟩

theorem Good.sub {d E F} (h : Good d E) (s : F ⊆ E) : Good d F :=
  ⟨h.slim.sub s, h.ia.mono (Finset.image_subset_image s),h.ib.mono (Finset.image_subset_image s),
    h.ic.mono (Finset.image_subset_image s),h.ip.mono s,fun e he => h.reg e (s he)⟩

def Dense (P : Draw → System → Prop) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, ∃ d E, Good d E ∧ P d E ∧ L ≤ N E ∧ Large δ E

/-- A window in which the relative minimum gap is controlled. -/
def Band (K : ℝ) (d : Draw) (E : System) :=
  ∃ t : ℝ, 0 < t ∧ ∀ e ∈ E, cmp K (d.g e) t

def Banded := ∃ K : ℝ, 1 ≤ K ∧ Dense (Band K)

/-- A fan: the first centers are tightly clustered relative to the varying gap assigned
to the second center; the second circles have either the same or opposite orientation. -/
structure Tip (K R : ℝ) (rev : Bool) (o q : Pt) (t : ℝ) (p a b c : Pt) : Prop where
  reg : Regular p a b c
  small : t * R ≤ 1
  wide : cmp K (gap p a b c) t
  first : len (a-o) * R ≤ t
  mode : if rev then len (a+b-2•p) ≤ K*t ∧ len (p-q)*R ≤ t
    else len (a-b) ≤ K*t ∧ len (p-q)*R ≤ 1

def Fan (K R : ℝ) (d : Draw) (E : System) :=
  ∃ (rev : Bool) (o q : Pt) (v : ℕ → ℝ), ∀ e ∈ E,
    Tip K R rev o q (v (mid e)) (d.p e) (d.x e) (d.y e) (d.z e)

end Erdos104.A
