import Mathlib

namespace E571
open SimpleGraph Finset
open scoped Classical

/-- A word of `k+1` vertices, with `k` steps. -/
abbrev Word (V : Type) (k : ℕ) := Fin (k+1) → V

def WalkWord {V : Type} (G : SimpleGraph V) {k : ℕ} (p : Word V k) : Prop :=
  ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)

noncomputable def walks {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Finset (Word V k) :=
  univ.filter (WalkWord G)

/-- A dense bipartite graph on branch vertices, routed by paths of length `k` in `G`,
with two additional vertices adjacent to all branch vertices on their respective sides. -/
structure Frame {V : Type} (G : SimpleGraph V) (k : ℕ) where
  left : Finset V
  right : Finset V
  a : V
  b : V
  ab : a ≠ b
  disj : Disjoint left right
  aout : a ∉ left ∪ right
  bout : b ∉ left ∪ right
  starL : ∀ x ∈ left, G.Adj a x
  starR : ∀ y ∈ right, G.Adj b y
  edges : Finset (V × V)
  ends : ∀ e ∈ edges, e.1 ∈ left ∧ e.2 ∈ right
  route : (e : ↥edges) → Word V k
  walk : ∀ e, WalkWord G (route e)
  start : ∀ e, route e 0 = e.val.1
  stop : ∀ e, route e (Fin.last k) = e.val.2
  outside : ∀ e (i : Fin (k+1)), 0 < i.val → i.val < k →
    route e i ∉ insert a (insert b (left ∪ right))
  distinct : ∀ e f (i j : Fin (k+1)), 0 < i.val → i.val < k → 0 < j.val → j.val < k →
    route e i = route f j → e = f ∧ i = j

/-- The host contains the two-anchored, length-`k` subdivision of a complete biclique. -/
def Full {V : Type} (G : SimpleGraph V) (k t : ℕ) : Prop :=
  ∃ F : Frame G k, t ≤ F.left.card ∧ t ≤ F.right.card ∧ F.edges = F.left ×ˢ F.right

/-- A contiguous subword. -/
def piece {V : Type} {j : ℕ} (p : Word V j) (offset len : ℕ) (h : offset+len ≤ j) : Word V len :=
  fun i => p ⟨offset+i.val, by have := i.isLt; omega⟩

/-- Shorter pieces with fixed ends have bounded multiplicity (counting distinct subwords). -/
def Prepared {V : Type} (G : SimpleGraph V) (j D : ℕ) (A : Finset (Word V j)) : Prop :=
  (∀ p ∈ A, WalkWord G p ∧ Function.Injective p) ∧
  ∀ (len offset : ℕ) (_ : 0 < len) (_ : len < j) (h : offset+len ≤ j) (x y : V),
    ((A.image (fun p => piece p offset len h)).filter (fun w => w 0 = x ∧ w (Fin.last len) = y)).card ≤ D

noncomputable def heavy {V : Type} {j : ℕ} (A : Finset (Word V j)) (L : ℕ) : Finset (Word V j) :=
  A.filter fun p => L ≤ (A.filter fun w => w 0 = p 0 ∧ w (Fin.last j) = p (Fin.last j)).card

end E571
