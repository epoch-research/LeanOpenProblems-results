import FormalConjecturesUtil
namespace Erdos126
noncomputable section
def nsum (a b : ℕ) : ℕ := (a+b) / a.gcd b
def ndiff (a b : ℕ) : ℕ := Nat.dist a b / a.gcd b
def punit (p a : ℕ) : ℕ := a / p^(a.factorization p)
def kern (p a b : ℕ) : ℝ := (((ndiff a b).factorization p : ℝ) - ((nsum a b).factorization p : ℝ)) * Real.log p
def depth (p x y : ℕ) : ℕ := (nsum x y).factorization p - (if p = 2 then 1 else 0)
def score (p x y : ℕ) : ℝ := (depth p x y : ℝ) * Real.log p
def primeSet (A : Finset ℕ) : Finset ℕ := (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors
end
end Erdos126
