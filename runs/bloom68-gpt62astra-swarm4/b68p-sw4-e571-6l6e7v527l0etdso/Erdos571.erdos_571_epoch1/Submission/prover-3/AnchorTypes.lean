import FormalConjecturesUtil

namespace Erdos571.Anchor

/-- An ordered sequence of `l` steps. -/
abbrev Seq (V : Type*) (l : ℕ) := Fin (l+1) → V

namespace Seq
variable {V : Type*} {l : ℕ}

def first (p : Seq V l) := p 0

def last (p : Seq V l) := p (Fin.last l)

def seg (p : Seq V l) (a n : ℕ) (h : a + n ≤ l) : Seq V n :=
  fun i => p ⟨a + i.val, by have := i.isLt; omega⟩

def Steps (G : SimpleGraph V) (p : Seq V l) := ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)

def Ints [DecidableEq V] (p : Seq V l) : Finset V :=
  (Finset.univ.filter (fun i : Fin (l+1) => 0 < i.val ∧ i.val < l)).image p

def Vertices [DecidableEq V] (p : Seq V l) : Finset V := Finset.univ.image p

end Seq

/-- Two neighbourhoods whose vertices are linked by a complete system of disjoint routes of length `l`. -/
structure System {V : Type*} (G : SimpleGraph V) (l : ℕ) (s t : ℕ) where
  leftAnchor : V
  rightAnchor : V
  left : Fin s → V
  right : Fin t → V
  via : Fin s → Fin t → Seq V l
  left_adj : ∀ i, G.Adj leftAnchor (left i)
  right_adj : ∀ j, G.Adj rightAnchor (right j)
  linked : ∀ i j, (via i j).Steps G
  start : ∀ i j, (via i j).first = left i
  stop : ∀ i j, (via i j).last = right j
  clean : Function.Injective (Sum.elim (fun b : Bool => if b then leftAnchor else rightAnchor)
    (Sum.elim left (Sum.elim right (fun u : Fin s × Fin t × Fin (l-1) =>
      via u.1 u.2.1 ⟨u.2.2.val+1, by have := u.2.2.isLt; omega⟩))))

end Erdos571.Anchor
