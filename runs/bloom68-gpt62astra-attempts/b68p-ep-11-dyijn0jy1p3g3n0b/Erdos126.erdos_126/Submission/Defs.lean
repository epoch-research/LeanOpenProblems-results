import FormalConjecturesUtil

/-! # Reduced ratio heights and valuation codes for pair sums -/

namespace Erdos126

/-- Sum of the numerator and denominator of the reduced ratio. -/
def ht (a b : ℕ) : ℕ := (a + b) / a.gcd b

/-- Absolute difference of the numerator and denominator of the reduced ratio. -/
def dt (a b : ℕ) : ℕ := Nat.dist a b / a.gcd b

abbrev E (p a b : ℕ) : ℕ := (ht a b).factorization p
abbrev D (p a b : ℕ) : ℕ := (dt a b).factorization p

/-- A valuation and a residue of the corresponding unit part. -/
def code (p k a : ℕ) : ℕ × ZMod (p ^ k) :=
  (a.factorization p, ((a / p ^ a.factorization p : ℕ) : ZMod (p ^ k)))

def flip {p k : ℕ} (x : ℕ × ZMod (p ^ k)) : ℕ × ZMod (p ^ k) := (x.1, -x.2)

end Erdos126
