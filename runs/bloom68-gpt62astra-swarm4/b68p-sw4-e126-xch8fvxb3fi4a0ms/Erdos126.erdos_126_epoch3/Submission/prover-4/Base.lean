import FormalConjecturesUtil

/-! # Normalized prime valuations of sums and differences and their logarithmic height. -/

namespace E126

def ep (p a b : ℕ) : ℕ := (a+b).factorization p - min (a.factorization p) (b.factorization p)
def ed (p a b : ℕ) : ℕ := (Nat.dist a b).factorization p - min (a.factorization p) (b.factorization p)
noncomputable def lam (p a b : ℕ) : ℝ := ep p a b * Real.log (p:ℝ)
noncomputable def del (p a b : ℕ) : ℝ := ed p a b * Real.log (p:ℝ)
noncomputable def E (a b : ℕ) : ℝ := Real.log ((a+b) / ((a.gcd b : ℕ):ℝ))
end E126
