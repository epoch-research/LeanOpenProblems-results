import Submission.E101.Additive.PivotTile
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Arithmetic recipes for the two Jacobian tests. The same recipes are
interpreted over the reals, over the free start/step polynomial ring, and by
the integer certificate checker. Columns 18–20 of a packet use the invertible
change of defect units `λ(λ−1)`, as in `terminal-circuit-check.py`. -/
namespace E101.Terminal.Pivot
open Role

structure Point (R : Type) where
  z : R
  h : Factor → R
  s : R
  t : R

inductive Expr where
  | zero | one | ratio | step (f : Factor) | left | right
  | neg (x : Expr) | add (x y : Expr) | sub (x y : Expr) | mul (x y : Expr)
instance : Zero Expr := ⟨.zero⟩
instance : One Expr := ⟨.one⟩
instance : Neg Expr := ⟨.neg⟩
instance : Add Expr := ⟨.add⟩
instance : Sub Expr := ⟨.sub⟩
instance : Mul Expr := ⟨.mul⟩

def Point.eval {R} [CommRing R] (p : Point R) : Expr → R
  | .zero => 0 | .one => 1 | .ratio => p.z | .step i => p.h i | .left => p.s | .right => p.t
  | .neg x => -p.eval x | .add x y => p.eval x + p.eval y
  | .sub x y => p.eval x - p.eval y | .mul x y => p.eval x * p.eval y

@[simp] theorem Point.ev_zero {R} [CommRing R] (p : Point R) : p.eval 0 = 0 := rfl
@[simp] theorem Point.ev_one {R} [CommRing R] (p : Point R) : p.eval 1 = 1 := rfl
@[simp] theorem Point.ev_neg {R} [CommRing R] (p : Point R) (x) : p.eval (-x) = -p.eval x := rfl
@[simp] theorem Point.ev_add {R} [CommRing R] (p : Point R) (x y) : p.eval (x+y) = p.eval x+p.eval y := rfl
@[simp] theorem Point.ev_sub {R} [CommRing R] (p : Point R) (x y) : p.eval (x-y) = p.eval x-p.eval y := rfl
@[simp] theorem Point.ev_mul {R} [CommRing R] (p : Point R) (x y) : p.eval (x*y) = p.eval x*p.eval y := rfl

def Atom.val : Atom → Expr
  | .zero => 0 | .one => 1 | .negOne => -1 | .z => .ratio | .negZ => -Expr.ratio
  | .zm1 => Expr.ratio-1 | .oneMz => 1-Expr.ratio | .zmz2 => Expr.ratio-Expr.ratio*Expr.ratio

def Atom.der : Atom → Expr
  | .z | .zm1 => 1 | .negZ | .oneMz => -1 | .zmz2 => 1-(1+1)*Expr.ratio | _ => 0

def sum5 {T} [Add T] (g : Factor → T) := g 0 + g 1 + g 2 + g 3 + g 4

def phi (r) (j : Slot r) (f) := (key r j f).val
def start : Role → Expr | A => .left | B => .right | C => .left+.right | D => .left+Expr.ratio*.right
def levelAt (k : Expr) (r) (j : Slot r) := k + sum5 (fun f => phi r j f * .step f)
def level (r) (j : Slot r) := levelAt (start r) r j
def derivKey (r) (j : Slot r) := sum5 (fun f => (key r j f).der * .step f)
def rho (b : Bool) : Expr := if b then .ratio else 1
def qWire : Role → Expr | A => 0 | D => .ratio | _ => 1
def pWire (r : Role) : Expr := if r = B then 0 else 1
def dq (r : Role) : Expr := if r = D then 1 else 0

def x (i : Cell) := level A (slot A i)
def y (i : Cell) := level B (slot B i)

def ai (i : Slot A) (k : Fin 2) : Fin 180 := ⟨2*i.val+k.val, by have := i.isLt; change _ < 45 at this; omega⟩
def bi (i : Slot B) (k : Fin 2) : Fin 180 := ⟨90+2*i.val+k.val, by have := i.isLt; change _ < 45 at this; omega⟩

/-- Weighted contribution from one site, in the axis intercept/slope chart. -/
def siteRow (b : Bool) (i : Cell) (w : Expr) : List (Fin 180 × Expr) :=
  [(ai (slot A i) 0,w), (ai (slot A i) 1,w*y i),
   (bi (slot B i) 0,w*rho b), (bi (slot B i) 1,w*rho b*x i)]

def axisRow (n : Fin 234) :=
  let (b,i,j,k) := triple n
  siteRow b i (y j-y k) ++ siteRow b j (y k-y i) ++ siteRow b k (y i-y j)

def entry {ι} [DecidableEq ι] (j : ι) : List (ι × Expr) → Expr
  | [] => 0
  | (i,e)::l => if i=j then e+entry j l else entry j l

def axis (i : Fin 234) (j : Fin 180) := entry j (axisRow i)

def chart (r : Role) (k w : Expr) : Expr × Expr :=
  if r = B then (w,k) else (k-qWire r*w,w)

/-- Formula (1) by columns, at *any* station, in denominator-cleared units. -/
def reading (r) (j : Slot r) (X Y : Expr) (col : Fin 21) : Expr :=
  if col.val < 18 then
    (if col.val < 3 then 1 else phi r j (Fin.ofNat 5 (col.val/3-1))) *
      (if col.val%3 = 0 then -X else if col.val%3 = 1 then -Y else 1)
  else
    let den := Expr.ratio * (Expr.ratio-1)
    let delta := derivKey r j - dq r*Y
    let quad := pWire r*X*X - qWire r*Y*Y
    if col.val = 18 then den*delta else if col.val = 19 then den*X*delta-Expr.ratio*quad
    else den*Y*delta+quad

/-- Only `k0`, the start of this packet, enters either reading. -/
def packetAt (r : Role) (k0 : Expr) (i : Fin (2*r.count)) (c : Fin 21) :=
  let j : Slot r := ⟨i.val/2, by omega⟩
  let v := chart r (levelAt k0 r j) (if i.val%2=0 then 0 else 1)
  reading r j v.1 v.2 c

def packet (r) := packetAt r (start r)

def matrix {m n : Type} {R} [CommRing R] (p : Point R) (a : m → n → Expr) : Matrix m n R :=
  fun i j => p.eval (a i j)

end E101.Terminal.Pivot
