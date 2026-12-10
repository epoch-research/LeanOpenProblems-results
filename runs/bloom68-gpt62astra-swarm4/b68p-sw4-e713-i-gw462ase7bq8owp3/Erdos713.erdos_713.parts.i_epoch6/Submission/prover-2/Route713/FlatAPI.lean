import Submission.Route713.NonFanoGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation

namespace Route713
open SimpleGraph Finset NonFano

variable {V : Type*}

/-- Any two distinct points have at most one common line, in the one-sorted adjacency relation. -/
def Linear (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y a b : V⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b

/-- Missing pairs are ordered pairs with no unique proper join, including the diagonal. -/
def Joined (G : SimpleGraph V) (x y : V) : Prop := x ≠ y ∧ ∃ a, G.Adj x a ∧ G.Adj y a

open Classical in noncomputable def missing (G : SimpleGraph V) [Fintype V] : ℕ :=
  #(univ.filter fun t : V × V => ¬ Joined G t.1 t.2)

abbrev Corner (V : Type*) := Fin 4 → V

def pts (P : Point → V) : Corner V := ![P .p1, P .p2, P .p3, P .p4]

def IsDiag : Line → Prop
  | .j12 | .j13 => True
  | _ => False

/-- All named sides are distinct, including distinct from both diagonal joins.
The diagonal joins need not be distinct: equality is precisely the desired outcome. -/
structure Picture (G : SimpleGraph V) (P : Point → V) (L : Line → V) : Prop where
  injP : Function.Injective P
  injS : ∀ i j : Line, i ≠ j → ¬ (IsDiag i ∧ IsDiag j) → L i ≠ L j
  inc : ∀ p l, Inc p l → G.Adj (P p) (L l)

/-- The four ordered corners have a nondegenerate Fano completion. -/
def Flat (G : SimpleGraph V) (u : Corner V) : Prop :=
  ∃ (P : Point → V) (L : Line → V), pts P = u ∧ Picture G P L ∧ L .j12 = L .j13

open Classical in noncomputable def flatCount (G : SimpleGraph V) [Fintype V] : ℕ :=
  #(univ.filter fun u : Corner V => Flat G u)

end Route713
