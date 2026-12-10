import FormalConjecturesUtil

/-! Heights and local contributions from the prime factors of pair sums and differences. -/

namespace Erdos126Aux

noncomputable def height (a b : ℕ) : ℝ :=
  Real.log ((max a b : ℕ) : ℝ) - Real.log ((a.gcd b : ℕ) : ℝ)

def plusDepth (p a b : ℕ) : ℕ :=
  (a + b).factorization p - min (a.factorization p) (b.factorization p)

def minusDepth (p a b : ℕ) : ℕ :=
  (Nat.dist a b).factorization p - min (a.factorization p) (b.factorization p)

noncomputable def weight (p a b : ℕ) : ℝ := (plusDepth p a b : ℝ) * Real.log p
noncomputable def diffWeight (p a b : ℕ) : ℝ := (minusDepth p a b : ℝ) * Real.log p

/-- The signed local kernel, with an upper cutoff on its diagonal. -/
noncomputable def kern (T : ℝ) (p a b : ℕ) : ℝ :=
  if a = b then T else diffWeight p a b - weight p a b

end Erdos126Aux
