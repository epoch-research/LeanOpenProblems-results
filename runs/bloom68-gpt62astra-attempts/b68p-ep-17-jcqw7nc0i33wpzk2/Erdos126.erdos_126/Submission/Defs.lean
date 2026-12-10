import FormalConjecturesUtil

/-! # Reduced heights, prime-power labels, and signed congruence kernels -/

namespace Erdos126
namespace Smooth

/-- Numerator of a reduced positive fraction. -/
def num (x y : ℕ) : ℕ := x / x.gcd y

def ht (x y : ℕ) : ℕ := max (num x y) (num y x)
def rsum (x y : ℕ) : ℕ := num x y + num y x
def rdiff (x y : ℕ) : ℕ := max (num x y) (num y x) - min (num x y) (num y x)

def eps (p : ℕ) : ℕ := if p = 2 then 1 else 0

def unitPart (p x : ℕ) : ℕ := x / p ^ (x.factorization p)

/-- A layer records the valuation and the unit modulo a prime power. -/
def lab (p j x : ℕ) : ℕ × ZMod (p ^ j) :=
  (x.factorization p, (unitPart p x : ZMod (p ^ j)))

def opp {m : ℕ} (z : ℕ × ZMod m) : ℕ × ZMod m := (z.1, -z.2)

noncomputable def ker (p j x y : ℕ) : ℝ :=
  (if lab p j x = lab p j y then (1 : ℝ) else 0) -
  (if lab p j x = opp (lab p j y) then (1 : ℝ) else 0)

end Smooth
end Erdos126
