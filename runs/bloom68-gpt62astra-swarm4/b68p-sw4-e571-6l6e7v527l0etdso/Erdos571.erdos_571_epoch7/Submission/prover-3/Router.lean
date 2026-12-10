import FormalConjecturesUtil

/-! # Simple paths and routed subdivisions with two apices -/

namespace E571

abbrev PFrame (V : Type*) (k : ℕ) := Fin (k+1) → V

def IsSP {V : Type*} (G : SimpleGraph V) {k : ℕ} (p : PFrame V k) : Prop :=
  Function.Injective p ∧ ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)

def Internal {k : ℕ} (i : Fin (k+1)) : Prop := 0 < i.val ∧ i.val < k

def CenterLabel (S T : Type*) := Bool ⊕ (S ⊕ T)

/-- A simple `k`-path for each edge of a finite bipartite relation. There are two extra vertices,
respectively adjacent to all the starts and to all the ends. The path interiors are disjoint from
one another and avoid the apices and all the branch vertices. -/
structure Routed {S T V : Type*} (G : SimpleGraph V) (k : ℕ) (B : S → T → Prop) where
  nodes : (Bool ⊕ (S ⊕ T)) ↪ V
  leftAdj : ∀ s, G.Adj (nodes (.inl false)) (nodes (.inr (.inl s)))
  rightAdj : ∀ t, G.Adj (nodes (.inl true)) (nodes (.inr (.inr t)))
  path : ∀ e : {p : S × T // B p.1 p.2}, PFrame V k
  good : ∀ e, IsSP G (path e)
  start : ∀ e, path e 0 = nodes (.inr (.inl e.val.1))
  finish : ∀ e, path e (Fin.last k) = nodes (.inr (.inr e.val.2))
  avoid : ∀ e i, Internal i → ∀ v, path e i ≠ nodes v
  sep : ∀ e f, e ≠ f → ∀ i j, Internal i → Internal j → path e i ≠ path f j

/-- Linkage of multiplicity `M` by internally vertex-disjoint paths of a common length. -/
def RichPair {V : Type*} (G : SimpleGraph V) (j M : ℕ) (x y : V) : Prop :=
  ∃ p : Fin M → PFrame V j,
    (∀ u, IsSP G (p u) ∧ p u 0 = x ∧ p u (Fin.last j) = y) ∧
    ∀ u v, u ≠ v → ∀ i t, Internal i → Internal t → p u i ≠ p v t

end E571
