import FormalConjecturesUtil

/-! # Finite bipartite patterns, paths, and two-apex layouts

A layout realizes all old pattern edges by paths of the same length, with private
interiors, and places each old vertex in the neighborhood of its designated apex.
-/

namespace E571
open Finset Function SimpleGraph

/-- A finite simple bipartite pattern, with a name and a fixed orientation for each edge. -/
structure Pattern where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  a : E → V
  b : E → V
  side : V → Bool
  side_a : ∀ e, side (a e) = false
  side_b : ∀ e, side (b e) = true
  edge_inj : Injective fun e => (a e, b e)

attribute [instance] Pattern.fv Pattern.fe

namespace Pattern

def graph (P : Pattern) : SimpleGraph P.V where
  Adj u v := ∃ e, (u = P.a e ∧ v = P.b e) ∨ (v = P.a e ∧ u = P.b e)
  symm := ⟨by rintro u v ⟨e, h⟩; exact ⟨e, h.symm⟩⟩
  loopless := ⟨by
    rintro u ⟨e, h|h⟩ <;> have := congrArg P.side (h.1.symm.trans h.2) <;>
      simp [P.side_a, P.side_b] at this⟩

def Upper (P : Pattern) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n P.graph : ℝ) ≤ C * (n : ℝ) ^ (1 + s)

abbrev PatchV (P : Pattern) (k : ℕ) := P.V ⊕ (Bool ⊕ P.E × Fin (k-1))

end Pattern

/-- An oriented simple path of prescribed length. -/
@[ext] structure PathN {V : Type} (G : SimpleGraph V) (k : ℕ) where
  v : Fin (k+1) → V
  inj : Injective v
  adj : ∀ j : Fin k, G.Adj (v j.castSucc) (v j.succ)

namespace PathN
variable {V : Type} {G : SimpleGraph V} {k : ℕ}

noncomputable instance [Fintype V] : Fintype (PathN G k) :=
  Fintype.ofInjective v fun _ _ e => PathN.ext e

def start (p : PathN G k) : V := p.v 0

def finish (p : PathN G k) : V := p.v (Fin.last k)

def middle (p : PathN G k) (j : Fin (k-1)) : V :=
  p.v ⟨j.val+1, by omega⟩

def sub (p : PathN G k) (s l : ℕ) (h : s+l ≤ k) : PathN G l where
  v j := p.v ⟨s+j.val, by omega⟩
  inj := by intro j i he; have := congrArg Fin.val (p.inj he); apply Fin.ext; dsimp at this; omega
  adj j := p.adj ⟨s+j.val, by omega⟩

def Ends (p : PathN G k) (u v : V) : Prop := p.start = u ∧ p.finish = v

open scoped Classical in
noncomputable def fiber (S : Finset (PathN G k)) (u v : V) : Finset (PathN G k) :=
  S.filter fun p => p.Ends u v

open scoped Classical in
noncomputable def pieces (S : Finset (PathN G k)) (s l : ℕ) (h : s+l ≤ k) : Finset (PathN G l) :=
  S.image fun p => p.sub s l h

def PieceBound (S : Finset (PathN G k)) (f : ℕ) : Prop :=
  ∀ (s l : ℕ) (h : s+l ≤ k), 0 < l → l < k → ∀ u v : V, (fiber (pieces S s l h) u v).card ≤ f

open scoped Classical in
noncomputable def heavy (S : Finset (PathN G k)) (f : ℕ) :=
  S.filter fun p => f < (fiber S p.start p.finish).card

end PathN

variable {V : Type} {G : SimpleGraph V}

/-- Maps of the old vertices, the two pins, and the path interiors, on a common domain. -/
def layMap (P : Pattern) (k : ℕ) (old : P.V → V) (pin : Bool → V) (path : P.E → PathN G k) :
    P.PatchV k → V :=
  Sum.elim old (Sum.elim pin fun t => (path t.1).middle t.2)

/-- A realization of the two-apex, length-k substitution in a host. -/
structure Layout (P : Pattern) (k : ℕ) (G : SimpleGraph V) where
  old : P.V → V
  pin : Bool → V
  path : P.E → PathN G k
  src : ∀ e, (path e).start = old (P.a e)
  dst : ∀ e, (path e).finish = old (P.b e)
  spoke : ∀ u, G.Adj (pin (P.side u)) (old u)
  inj : Function.Injective (layMap P k old pin path)

end E571
