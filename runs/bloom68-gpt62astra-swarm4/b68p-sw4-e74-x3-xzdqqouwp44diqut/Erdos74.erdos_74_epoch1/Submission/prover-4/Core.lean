import Mathlib

namespace Erdos74

open SimpleGraph

universe u
variable {V : Type u}

def ballN (G : SimpleGraph V) (D : Finset V) : ℕ → Set V
  | 0 => D
  | n+1 => ballN G D n ∪ {v | ∃ w ∈ ballN G D n, G.Adj w v}

def GoodOn (G : SimpleGraph V) (S : Set V) (c : V → Bool) : Prop :=
  ∀ ⦃v w⦄, v ∈ S → w ∈ S → G.Adj v w → c v ≠ c w

def FewOn (G : SimpleGraph V) (S : Set V) (k : ℕ) : Prop :=
  ∃ (c : V → Bool) (bad : Finset (Sym2 V)), bad.card ≤ k ∧
    ∀ ⦃v w⦄, v ∈ S → w ∈ S → G.Adj v w → c v = c w → s(v,w) ∈ bad

end Erdos74
