import FormalConjecturesUtil

/-! Finite rooted patterns and two-apex expansions. -/

namespace E571
open SimpleGraph

/-- A finite bipartite pattern with ordered, labelled edges. -/
structure Pattern where
  V : Type
  E : Type
  [vfin : Fintype V]
  [efin : Fintype E]
  src : E → V
  dst : E → V
  side : V → Bool
  src_side : ∀ e, side (src e) = false
  dst_side : ∀ e, side (dst e) = true
  distinct : Function.Injective fun e => (src e, dst e)

attribute [instance] Pattern.vfin Pattern.efin

namespace Pattern

def graph (P : Pattern) : SimpleGraph P.V := SimpleGraph.fromRel fun u v =>
  ∃ e, P.src e = u ∧ P.dst e = v

/-- Vertices and edges of the two-apex, length-(k+1) expansion. -/
abbrev QV (P : Pattern) (k : ℕ) := Bool ⊕ (P.V ⊕ (P.E × Fin k))
abbrev QE (P : Pattern) (k : ℕ) := P.V ⊕ (P.E × Fin (k+1))

def pos (P : Pattern) (k : ℕ) (e : P.E) (j : ℕ) : P.QV k :=
  if h0 : j = 0 then .inr (.inl (P.src e)) else if h : j ≤ k then
    .inr (.inr (e, ⟨j-1, by omega⟩)) else .inr (.inl (P.dst e))

def qfrom (P : Pattern) (k : ℕ) : P.QE k → P.QV k
  | .inl v => .inl (P.side v)
  | .inr (e,j) => P.pos k e j

def qto (P : Pattern) (k : ℕ) : P.QE k → P.QV k
  | .inl v => .inr (.inl v)
  | .inr (e,j) => P.pos k e (j.val+1)

def qgraph (P : Pattern) (k : ℕ) : SimpleGraph (P.QV k) := SimpleGraph.fromRel fun u v =>
  ∃ e, P.qfrom k e = u ∧ P.qto k e = v

end Pattern

/-- One repeated block, with `r` root labels and `a` private labels. No edge between roots. -/
structure Atom where
  r : ℕ
  a : ℕ
  b : ℕ
  src : Fin b → Fin r ⊕ Fin a
  dst : Fin b → Fin r ⊕ Fin a
  side : Fin r ⊕ Fin a → Bool
  src_side : ∀ e, side (src e) = false
  dst_side : ∀ e, side (dst e) = true
  distinct : Function.Injective fun e => (src e, dst e)
  independent : ∀ e, (src e).isRight ∨ (dst e).isRight

namespace Atom
abbrev PV (A : Atom) (p : ℕ) := Fin A.r ⊕ (Fin p × Fin A.a)

def liftV (A : Atom) {p : ℕ} (i : Fin p) : Fin A.r ⊕ Fin A.a → A.PV p :=
  Sum.map id (i, ·)

def graph (A : Atom) (p : ℕ) : SimpleGraph (A.PV p) := SimpleGraph.fromRel fun u v =>
  ∃ (i : Fin p) (e : Fin A.b), A.liftV i (A.src e) = u ∧ A.liftV i (A.dst e) = v
end Atom

open Filter Asymptotics

def Upper {V : Type} (H : SimpleGraph V) (y : ℝ) :=
  IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ) ^ (1+y))

def Lower {V : Type} (H : SimpleGraph V) (y : ℝ) :=
  IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (1+y)) (fun n : ℕ => (extremalNumber n H : ℝ))

/-- Colored version of the upper estimate, allowing a global interchange of the classes. -/
def CUpper (P : Pattern) (y : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Bool), (∀ ⦃x z⦄, G.Adj x z → col x ≠ col z) →
    C * (Fintype.card V : ℝ) ^ (1+y) < G.edgeFinset.card →
    ∃ (f : SimpleGraph.Copy P.graph G) (h : Bool), ∀ x, col (f x) = (P.side x ^^ h)

def Transfer : Prop := ∀ (P : Pattern) (k : ℕ) (y : ℝ), 0 ≤ y → y < 1 →
  CUpper P y → Upper (P.qgraph k) (1 / ((k : ℝ) + 2 - y))

def AlgebraicLower : Prop := ∀ (A : Atom), 0 < A.a → A.a ≤ A.b →
  ∃ p : ℕ, 0 < p ∧ Lower (A.graph p) (1 - (A.a : ℝ) / A.b)

end E571
