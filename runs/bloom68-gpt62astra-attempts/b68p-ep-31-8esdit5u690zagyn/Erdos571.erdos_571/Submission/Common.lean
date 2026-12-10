import Mathlib

/-! Basic types for the two-hub construction. -/
namespace Erdos571.Work

open SimpleGraph Finset

/-- An ordered bipartite edge pattern, with a finite set of fixed vertices and a finite
set of vertices to be repeated. Each edge touches a repeated vertex. -/
structure Pattern where
  R : Type
  A : Type
  E : Type
  [finR : Fintype R]
  [finA : Fintype A]
  [finE : Fintype E]
  color : R ⊕ A → Bool
  x : E → R ⊕ A
  y : E → R ⊕ A
  hx : ∀ i, color (x i) = false
  hy : ∀ i, color (y i) = true
  inj : Function.Injective fun i => (x i, y i)
  touch : ∀ i, (∃ u, x i = .inr u) ∨ (∃ u, y i = .inr u)

attribute [instance] Pattern.finR Pattern.finA Pattern.finE

namespace Pattern
abbrev V (P : Pattern) (t : ℕ) := P.R ⊕ (Fin t × P.A)

def loc (P : Pattern) {t : ℕ} (j : Fin t) : P.R ⊕ P.A → P.V t
  | .inl r => .inl r
  | .inr a => .inr (j,a)

def col (P : Pattern) {t : ℕ} : P.V t → Bool
  | .inl r => P.color (.inl r)
  | .inr (_,a) => P.color (.inr a)

@[simp] lemma col_loc (P : Pattern) {t : ℕ} (j : Fin t) (v : P.R ⊕ P.A) :
    P.col (P.loc j v) = P.color v := by cases v <;> rfl

def graph (P : Pattern) (t : ℕ) : SimpleGraph (P.V t) where
  Adj u v := ∃ j : Fin t, ∃ i : P.E,
    (P.loc j (P.x i) = u ∧ P.loc j (P.y i) = v) ∨
    (P.loc j (P.x i) = v ∧ P.loc j (P.y i) = u)
  symm := by constructor; rintro u v ⟨j, i, h⟩; exact ⟨j, i, h.symm⟩
  loopless := by
    constructor
    rintro u ⟨j,i,h⟩
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      have he := congrArg P.col (h₁.trans h₂.symm) <;> simp [P.hx, P.hy] at he

end Pattern

/-- A chain of k+1 edges between a pair of terminals. -/
structure Chain {U : Type} (G : SimpleGraph U) (k : ℕ) (s t : U) where
  pt : Fin (k + 2) → U
  first : pt 0 = s
  last : pt (Fin.last (k+1)) = t
  adj : ∀ i : Fin (k+1), G.Adj (pt i.castSucc) (pt i.succ)

def Chain.mid {U : Type} {G : SimpleGraph U} {k : ℕ} {s t : U}
    (c : Chain G k s t) (i : Fin k) := c.pt i.succ.castSucc

/-- An arbitrary graph of terminal pairs, with private paths and a hub for each side. -/
structure Web {U : Type} (G : SimpleGraph U) (k : ℕ) where
  u : U
  v : U
  uv : u ≠ v
  pairs : Finset (U × U)
  leftNbr : ∀ p ∈ pairs, G.Adj u p.1
  rightNbr : ∀ p ∈ pairs, G.Adj v p.2
  leftNotV : ∀ p ∈ pairs, p.1 ≠ v
  rightNotU : ∀ p ∈ pairs, p.2 ≠ u
  separate : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2
  paths : ∀ p : ↥pairs, Chain G k p.val.1 p.val.2
  privateMid : Function.Injective (fun z : ↥pairs × Fin k => (paths z.1).mid z.2)
  midOff : ∀ (p : ↥pairs) (i : Fin k), (paths p).mid i ≠ u ∧ (paths p).mid i ≠ v ∧
       ∀ q ∈ pairs, (paths p).mid i ≠ q.1 ∧ (paths p).mid i ≠ q.2

def Web.Full {U : Type} {G : SimpleGraph U} {k : ℕ} (w : Web G k) (s : ℕ) :=
  ∃ X Y : Finset U, X.card = s ∧ Y.card = s ∧ X ×ˢ Y ⊆ w.pairs

end Erdos571.Work
