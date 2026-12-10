import FormalConjecturesUtil

/-! Normalized ratio heights, pair sums and differences, and their weighted valuations. -/

namespace E126

def ht (a b : ℕ) : ℕ := max (a / a.gcd b) (b / a.gcd b)
def plus (a b : ℕ) : ℕ := (a + b) / a.gcd b
def minus (a b : ℕ) : ℕ := (a.dist b) / a.gcd b
def vp (p a : ℕ) : ℕ := a.factorization p
def wp (p a b : ℕ) : ℕ := vp p (plus a b)
def wm (p a b : ℕ) : ℕ := vp p (minus a b)
noncomputable def L (p : ℕ) : ℝ := Real.log (p:ℝ)
noncomputable def W (p a b : ℕ) : ℝ := ((wm p a b:ℝ) - (wp p a b:ℝ)) * L p
def supp (A : Finset ℕ) : Finset ℕ := (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors

end E126
