import Submission.LiftDefs

namespace Erdos571.Lift
open SimpleGraph Finset Fintype

/-- A rich pair supports many internally disjoint paths. -/
def Rich {V : Type} (G : SimpleGraph V) (j L : ℕ) (x y : V) : Prop :=
  ∃ S : Finset (Row V j), L ≤ S.card ∧
    (∀ p ∈ S, Row.isPath G p ∧ p.first = x ∧ p.last = y) ∧
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint p.inner q.inner

/-- A light collection at a single length. The total number of discarded paths
is small; between each ordered pair there are a bounded number of retained paths. -/
def LightAt {V : Type} [Fintype V] (G : SimpleGraph V) (j M S D : ℕ) : Prop := by
  classical exact ∃ P : Finset (Row V j), P ⊆ Row.paths G j ∧
    S * ((Row.paths G j) \ P).card ≤ Fintype.card V * D^j ∧
    ∀ u v, (P.filter fun p => p.first = u ∧ p.last = v).card ≤ M

/-- An abstract regular-host obstruction to many heavy paths. -/
def BlockForbidden {V : Type} (G : SimpleGraph V) (j A C L δ : ℕ) : Prop :=
  ¬ ∃ u : V, ∃ X Y : Finset V, A ≤ X.card ∧ δ^(j-1) ≤ C*Y.card ∧
    Disjoint X Y ∧ u ∉ Y ∧ (∀ x ∈ X, G.Adj u x) ∧ ∀ x ∈ X, ∀ y ∈ Y, Rich G j L x y

/-- A simple endpoint graph with reserved connectors. -/
structure Cloud {V : Type} (G : SimpleGraph V) (k : ℕ) where
  a : Bool ↪ V
  X : Finset V
  Y : Finset V
  xy : Disjoint X Y
  ax : ∀ c, a c ∉ X
  ay : ∀ c, a c ∉ Y
  sx : ∀ x ∈ X, G.Adj (a false) x
  sy : ∀ y ∈ Y, G.Adj (a true) y
  edges : Finset (V × V)
  ends : ∀ e ∈ edges, e.1 ∈ X ∧ e.2 ∈ Y
  p : ↥edges → Row V k
  walk : ∀ e, Row.isPath G (p e)
  left : ∀ e, (p e).first = e.val.1
  right : ∀ e, (p e).last = e.val.2
  ia : ∀ e c, a c ∉ (p e).inner
  ix : ∀ e, Disjoint X (p e).inner
  iy : ∀ e, Disjoint Y (p e).inner
  ii : ∀ e f, e ≠ f → Disjoint (p e).inner (p f).inner

end Erdos571.Lift
