import Submission.NonFano.Mass

/-! # Fixed-arity star configurations and their separation conditions -/
namespace NonFano
namespace StarTest

structure Star (b : ℕ) (V : Type*) where
  center : V
  red : V
  blue : Fin b → V
  deriving Fintype, DecidableEq

abbrev Branch (r b : ℕ) := Fin r × Option (Fin b)
abbrev Slot (r b : ℕ) := Fin r × Option (Option (Fin b))
abbrev Sample (r b : ℕ) (V : Type*) := Fin r → Star b V

variable {r b : ℕ} {V : Type*}

def Star.leaf (s : Star b V) : Option (Fin b) → V := Option.elim' s.red s.blue

def branch (a : Sample r b V) (p : Branch r b) : V := (a p.1).leaf p.2

def slot (a : Sample r b V) (p : Slot r b) : V :=
  Option.elim' (a p.1).center (a p.1).leaf p.2

structure Separated (G : SimpleGraph V) (a : Sample r b V) : Prop where
  injective : Function.Injective (slot a)
  incident : ∀ p : Branch r b, G.Adj (a p.1).center (branch a p)
  noBranchAdj : ∀ p q, ¬G.Adj (branch a p) (branch a q)
  noOtherCenter : ∀ i (p : Branch r b), i ≠ p.1 → ¬G.Adj (a i).center (branch a p)
  noMixedTriple : ∀ p q s, p ≠ q → p ≠ s → q ≠ s → ¬(p.1 = q.1 ∧ p.1 = s.1) →
    ¬∃ z, G.Adj z (branch a p) ∧ G.Adj z (branch a q) ∧ G.Adj z (branch a s)

def Rich [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Sample r b V) (k : ℕ) := ∀ i j u, k ≤ ThickUI.codeg G (a i).red ((a j).blue u)

end StarTest
end NonFano
