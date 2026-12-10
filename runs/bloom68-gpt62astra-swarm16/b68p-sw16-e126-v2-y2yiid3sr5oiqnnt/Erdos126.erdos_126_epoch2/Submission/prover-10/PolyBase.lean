import FormalConjecturesUtil

/-! # Truncated valuation kernel for the difference and sum -/

noncomputable section
namespace Erdos126.Poly

def wt (p n : ℕ) : ℝ := (n.factorization p : ℝ) * Real.log p
def ht (M : ℕ) : ℝ := Real.log ((2 * M : ℕ) : ℝ)
def cut (p M : ℕ) : ℕ := Nat.log p (2 * M)
def lev (m x y : ℕ) : ℝ := (if Nat.ModEq m x y then (1 : ℝ) else 0) - (if m ∣ x+y then (1 : ℝ) else 0)
noncomputable def ker (p M x y : ℕ) : ℝ := (∑ i ∈ Finset.range (cut p M), lev (p^(i+1)) x y) * Real.log p
noncomputable def energy (B : Finset ℕ) (p M : ℕ) : ℝ := ∑ x ∈ B, ∑ y ∈ B, ker p M x y
def Exc (M K p x b : ℕ) : Prop := wt p (2*x) + ht M / (K : ℝ) < wt p (x+b)

end Erdos126.Poly
