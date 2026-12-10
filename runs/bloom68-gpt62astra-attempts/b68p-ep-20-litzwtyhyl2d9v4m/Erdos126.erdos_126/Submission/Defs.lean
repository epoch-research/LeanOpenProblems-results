import Mathlib

/-! Local and global quantities for the product of restricted pair sums. -/
namespace Erdos126

/-- Sum after reducing the pair by its gcd. -/
def rs (x y : ℕ) : ℕ := x / x.gcd y + y / x.gcd y

/-- Distance after reducing the pair by its gcd. -/
def rd (x y : ℕ) : ℕ := Nat.dist (x / x.gcd y) (y / x.gcd y)

/-- Logarithmic height of the reduced ratio. -/
noncomputable def ht (x y : ℕ) : ℝ :=
  Real.log (max (x / x.gcd y) (y / x.gcd y) : ℕ)

/-- At level `e` we record both the valuation and the residue of the unit part. -/
def tag (p e x : ℕ) : ℕ × ZMod (p ^ e) := (x.factorization p, (ordCompl[p] x : ℕ))

def opp {q : ℕ} (u : ℕ × ZMod q) : ℕ × ZMod q := (u.1, -u.2)

def delta (p : ℕ) : ℕ := if p = 2 then 1 else 0

noncomputable def mass (p n : ℕ) : ℝ := (n.factorization p : ℝ) * Real.log p

/-- The local gain of a sum compared with the absolute difference. -/
noncomputable def gap (p x y : ℕ) : ℝ := mass p (rs x y) - mass p (rd x y)

end Erdos126
