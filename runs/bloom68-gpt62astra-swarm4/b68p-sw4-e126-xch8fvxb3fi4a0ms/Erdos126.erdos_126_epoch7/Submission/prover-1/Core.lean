import FormalConjecturesUtil

/-! Normalized pairwise sums and truncated weights counting equal and opposite
prime-power residue classes. For `p = 2` we omit the first level, where the two
residue classes would coincide. -/

namespace Erdos126
open scoped BigOperators

/-- Normalized numerator of a sum. -/
def normSum (a b : ℕ) : ℕ := (a+b) / a.gcd b

def startLvl (p : ℕ) : ℕ := if p = 2 then 2 else 1

def levels (p T : ℕ) : Finset ℕ := Finset.Icc (startLvl p) (Nat.log p T)

/-- Prefix (up to sign) of the p-adic expansion after removing its valuation. -/
def unitRes (p j a : ℕ) : ZMod (p^j) := (ordCompl[p] a : ℕ)

def hitPlus (p j a b : ℕ) : Prop :=
  a.factorization p = b.factorization p ∧ unitRes p j a = -unitRes p j b

def hitMinus (p j a b : ℕ) : Prop :=
  a.factorization p = b.factorization p ∧ unitRes p j a = unitRes p j b

noncomputable def wPlus (p T a b : ℕ) : ℝ := by
  classical
  exact ((levels p T).filter (fun j => hitPlus p j a b)).card * Real.log p

noncomputable def wMinus (p T a b : ℕ) : ℝ := by
  classical
  exact ((levels p T).filter (fun j => hitMinus p j a b)).card * Real.log p

end Erdos126
