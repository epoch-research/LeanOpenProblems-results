import Mathlib

open scoped Classical

namespace Erdos571

/-- Private paths with endpoints in the neighborhoods of two distinct poles.
`k` is the number of internal vertices on each path (length `k+1`). -/
structure Router {V : Type} (G : SimpleGraph V) (k : ℕ) where
  a : V
  b : V
  X : Finset V
  Y : Finset V
  links : Finset (V × V)
  mid : {p // p ∈ links} → Fin k → V
  hAB : a ≠ b
  sep : Disjoint X Y
  outA : a ∉ X ∪ Y
  outB : b ∉ X ∪ Y
  onX : ∀ x ∈ X, G.Adj a x
  onY : ∀ y ∈ Y, G.Adj b y
  ends : ∀ p ∈ links, p.1 ∈ X ∧ p.2 ∈ Y
  privateMid : Function.Injective (Function.uncurry mid)
  outMid : ∀ e i, mid e i ≠ a ∧ mid e i ≠ b ∧ mid e i ∉ X ∪ Y
  chain : ∀ e : {p // p ∈ links}, (e.val.1 :: (List.ofFn (mid e) ++ [e.val.2])).IsChain G.Adj

/-- A scale at which a graph has comparable minimum and maximum degree. -/
def BetweenDegrees {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d D : ℕ) :=
  ∀ v, d ≤ G.degree v ∧ G.degree v ≤ D

end Erdos571
