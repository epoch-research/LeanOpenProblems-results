import Submission.Basic
namespace Erdos74Finite
open SimpleGraph
universe u
variable {V : Type u}

def annulus (G : SimpleGraph V) (level : V → ℕ) (r : ℕ) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ r ≤ level v ∧ level v ≤ r + 3 ∧
    r ≤ level w ∧ level w ≤ r + 3
  symm := ⟨by intro v w h; exact ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩⟩
  loopless := ⟨by intro v h; exact G.irrefl h.1⟩

abbrev CapVertex (G : SimpleGraph V) (level : V → ℕ) (r : ℕ) :=
  {v // level v ≤ r} ⊕ (annulus G level r).ConnectedComponent

def cap (G : SimpleGraph V) (level : V → ℕ) (r : ℕ) :
    SimpleGraph (CapVertex G level r) where
  Adj
    | .inl v, .inl w => G.Adj v.val w.val
    | .inl v, .inr C => level v.val = r ∧ (annulus G level r).connectedComponentMk v.val = C
    | .inr C, .inl v => level v.val = r ∧ (annulus G level r).connectedComponentMk v.val = C
    | .inr _, .inr _ => False
  symm := ⟨by intro v w; cases v <;> cases w <;> simp_all; exact fun h => h.symm⟩
  loopless := ⟨by intro v; cases v <;> simp [G.irrefl]⟩

def capLevel (G : SimpleGraph V) (level : V → ℕ) (r : ℕ) : CapVertex G level r → ℕ
  | .inl v => level v.val
  | .inr _ => r+1

end Erdos74Finite
