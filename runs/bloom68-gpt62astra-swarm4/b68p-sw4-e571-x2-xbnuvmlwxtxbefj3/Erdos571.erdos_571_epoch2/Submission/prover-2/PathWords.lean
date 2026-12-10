import FormalConjecturesUtil

/-! # Fixed length ordered paths as indexed words -/

namespace Erdos571.Routing
open Function SimpleGraph Finset

/-- A vertex list with `l` steps. -/
abbrev Word (V : Type*) (l : ℕ) := Fin (l+1) → V

namespace Word
variable {V : Type*} {l : ℕ}

/-- All entries distinct, with consecutive entries adjacent in the host. -/
def Valid (G : SimpleGraph V) (p : Word V l) : Prop := Injective p ∧
  ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)

def ends (p : Word V l) : V × V := (p 0, p (Fin.last l))

/-- `z` occurs at some proper interior position. -/
def Through (p : Word V l) (z : V) : Prop := ∃ i : Fin (l+1), 0 < i.val ∧ i.val < l ∧ p i = z

/-- Consecutive subword of length `m` starting at `i`. -/
def seg (p : Word V l) (i m : ℕ) (hi : i + m ≤ l) : Word V m :=
  fun t ↦ p ⟨i + t.val, by omega⟩

theorem Valid.seg {G : SimpleGraph V} {p : Word V l} (hp : Valid G p)
    (i m : ℕ) (hi : i+m ≤ l) : Valid G (seg p i m hi) := by
  constructor
  · intro u v huv
    have h := congrArg Fin.val (hp.1 huv)
    simp only at h; exact Fin.ext (by omega)
  · intro u
    exact hp.2 ⟨i+u.val, by omega⟩

end Word

/-- Simple route with prescribed endpoints, all proper interiors excluding `S`. -/
def Fresh {V : Type*} (G : SimpleGraph V) (l : ℕ) (x y : V) (S : Finset V) : Prop :=
  ∃ p : Word V l, Word.Valid G p ∧ Word.ends p = (x,y) ∧ ∀ z ∈ S, ¬ Word.Through p z

end Erdos571.Routing
