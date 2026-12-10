import Mathlib

namespace Erdos126Aux

/-- Sum and absolute difference after removing the common gcd. -/
def rs (a b : ℕ) : ℕ := (a + b) / a.gcd b
def rd (a b : ℕ) : ℕ := Nat.dist a b / a.gcd b

/-- The first congruence level for 2 does not distinguish a unit from its negative. -/
def skip (p : ℕ) : ℕ := if p = 2 then 1 else 0

noncomputable section

def tag (p k a : ℕ) : ℕ × ZMod (p ^ k) :=
  (a.factorization p, (ordCompl[p] a : ℕ))

def flip {q : ℕ} (z : ℕ × ZMod q) : ℕ × ZMod q := (z.1, -z.2)

def entry (p k a b : ℕ) : ℝ := by
  classical
  exact (if tag p k a = tag p k b then 1 else 0) -
    (if tag p k a = flip (tag p k b) then 1 else 0)

def layer (p H a b : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.log p H), entry p (i+1) a b

def score (S : Finset ℕ) (H a b : ℕ) : ℝ :=
  ∑ p ∈ S, layer p H a b * Real.log p

end
end Erdos126Aux
