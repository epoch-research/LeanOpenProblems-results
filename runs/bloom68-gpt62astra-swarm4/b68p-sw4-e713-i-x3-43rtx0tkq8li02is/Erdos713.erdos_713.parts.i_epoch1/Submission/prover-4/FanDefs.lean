import FormalConjecturesUtil

/-! # A bipartite forbidden graph encoding the split complete quadrangle -/

namespace Erdos713.Fan
set_option backward.isDefEq.respectTransparency false

inductive Row | u | v | a | b | c | d deriving DecidableEq, Fintype
inductive Col | w | z₁ | z₂ deriving DecidableEq, Fintype
inductive Line | uvw | uab | ucd | vac | vbd | wad deriving DecidableEq, Fintype
abbrev Bundle := Row ⊕ Col

def rowInc : Row → Line → Bool
  | .u, .uvw | .v, .uvw | .u, .uab | .a, .uab | .b, .uab
  | .u, .ucd | .c, .ucd | .d, .ucd | .v, .vac | .a, .vac | .c, .vac
  | .v, .vbd | .b, .vbd | .d, .vbd | .a, .wad | .d, .wad => true
  | _, _ => false

def hasW : Line → Bool
  | .uvw | .wad => true
  | _ => false

def isGuard : Row → Col → Bool
  | .u, .w | .b, .w | .c, .w | _, .z₁ | _, .z₂ => true
  | _, _ => false

abbrev Flag := {p : Row × Line // rowInc p.1 p.2 = true}
abbrev Guard := {p : Row × Col // isGuard p.1 p.2 = true}
inductive OddSlot | flag (f : Flag) | guard (g : Guard) | w₀ deriving DecidableEq, Fintype

def OddSlot.owner : OddSlot → Bundle
  | .flag f => .inl f.1.1
  | .guard g => .inl g.1.1
  | .w₀ => .inr .w

def t (r : ℕ) := r^2
abbrev EvenSlot (r : ℕ) := Guard × Fin (t r)

def rowOf (e : Guard) := e.1.1
def colOf (e : Guard) := e.1.2

inductive Clone (r : ℕ) : Type
  | anchor (B : Bundle)
  | odd (o : OddSlot)
  | even (e : EvenSlot r)
  | olayer (o : OddSlot) (l : Fin 2) (i : Fin r)
  | elayer (e : EvenSlot r) (l : Fin 3) (i : Fin r)
  deriving DecidableEq, Fintype

def Clone.owner {r} : Clone r → Bundle
  | .anchor b => b
  | .odd o | .olayer o .. => o.owner
  | .even e | .elayer e .. => .inr (colOf e.1)

/-- Local edges of the skeleton; each means `m r` distinct common-neighbor labels. -/
inductive Port (r : ℕ) : Type
  | ostart (o : OddSlot) (i : Fin r)
  | omid (o : OddSlot) (i j : Fin r)
  | oend (o : OddSlot) (i : Fin r)
  | estart (e : EvenSlot r) (i : Fin r)
  | emid (e : EvenSlot r) (l : Fin 2) (i j : Fin r)
  | eend (e : EvenSlot r) (i : Fin r)
  deriving DecidableEq, Fintype

def Port.src {r} : Port r → Clone r
  | .ostart o _ => .anchor o.owner
  | .omid o i _ => .olayer o 0 i
  | .oend o i => .olayer o 1 i
  | .estart e _ => .anchor (.inr (colOf e.1))
  | .emid e l i _ => .elayer e l.castSucc i
  | .eend e i => .elayer e 2 i

def Port.dst {r} : Port r → Clone r
  | .ostart o i => .olayer o 0 i
  | .omid o _ j => .olayer o 1 j
  | .oend o _ => .odd o
  | .estart e i => .elayer e 0 i
  | .emid e l _ j => .elayer e l.succ j
  | .eend e _ => .even e

def s (r : ℕ) := 8 + 32*(1+2*r) + 15*t r*(1+3*r)
def m (r : ℕ) := s r / r + 1
def m₀ (r : ℕ) := 24*(r+1)
def h (r : ℕ) := t r * m₀ r

inductive Right (r : ℕ) : Type
  | center (B : Bundle)
  | line (l : Line)
  | fan (e : EvenSlot r) (u : Fin (m₀ r))
  | loc (p : Port r) (u : Fin (m r))
  deriving DecidableEq, Fintype

def rel {r : ℕ} (a : Clone r) : Right r → Prop
  | .center B => a.owner = B
  | .line l => (∃ f : Flag, f.1.2 = l ∧ a = .odd (.flag f)) ∨ (hasW l = true ∧ a = .odd .w₀)
  | .fan e _ => a = .odd (.guard e.1) ∨ a = .even e
  | .loc p _ => a = p.src ∨ a = p.dst

abbrev V (r : ℕ) := Clone r ⊕ Right r

def G (r : ℕ) : SimpleGraph (V r) := SimpleGraph.fromRel (fun a b : V r ↦
  match a,b with
  | .inl x, .inr y => rel x y
  | _,_ => False)

@[simp] theorem adj_lr {r} (a : Clone r) (b : Right r) :
    (G r).Adj (.inl a) (.inr b) ↔ rel a b := by simp [G,SimpleGraph.fromRel]

end Erdos713.Fan
