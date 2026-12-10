import Submission.Core

/-! # Interfaces for the three coloring tables

The rates for the last two sparse perturbations may be arbitrarily small constants.
Their protection constraints count flips over full progressions. Creation constraints,
by contrast, only use the compressed label, medium, and large words, respectively.
-/
namespace E138

noncomputable def lastRate (q : ℝ) : ℝ := q / Real.exp (-q)

/-- Cost bounds, with entropy budgets `YB, MB, BB` for the compressed tests
and `AB` for the number of actual progressions. -/
structure Budget (k l YB MB BB AB : ℕ) (q : ℝ) : Prop where
  smallCost : (2 : ℝ)*YB*Real.exp (-(Real.exp (-1)) * ((k : ℝ)/4) / (4*l)) < 1
  medCost : (2 : ℝ)*MB*Real.exp (-(Real.exp (-q)) * ((k : ℝ)/4) / (4*2)) +
    AB*Real.exp ((k : ℝ) - q * ((k : ℝ)/1000) / 2) < 1
  bigCost : (2 : ℝ)*BB*Real.exp (-(Real.exp (-(lastRate q))) * ((k : ℝ)/4) / (4*2)) +
    AB*Real.exp ((k : ℝ) - (lastRate q) * (Real.exp (-q)*(k : ℝ)/1000) / 2) < 1

/-- Number of distinct reduced label words allowed by the carry code. -/
def labelBound (k r b : ℕ) := (b^r)^2 * ((k+2)^20)^r

def midColor (f : ℕ → Bool) (g : ℕ × ℕ → Bool) (v : ℕ × ℕ) := xor (f v.1) (g v)

def fullColor (P : ℕ → ℕ) (f : ℕ → Bool) (g j : ℕ × ℕ → Bool) (v : ℕ × ℕ) :=
  xor (midColor f g (v.1, v.2 % P v.1)) (j v)

structure Certificates {k : ℕ} (l u : ℕ) (q : ℝ) (P : ℕ → ℕ) (C : ℕ) (y e : Fin k → ℕ)
    (f : ℕ → Bool) (g j : ℕ × ℕ → Bool) : Prop where
  smallHits : (k : ℝ)/4 ≤ mass (small l y) → ∀ c : Bool,
    Real.exp (-1)*((k : ℝ)/4)/4 ≤ (hits (small l y) f c : ℝ)
  medHits : (k : ℝ)/4 ≤ mass (med l u P C y e) → ∀ c : Bool,
    Real.exp (-q)*((k : ℝ)/4)/4 ≤ (hits (med l u P C y e) (midColor f g) c : ℝ)
  bigHits : (k : ℝ)/4 ≤ mass (big u y e) → ∀ c : Bool,
    Real.exp (-(lastRate q))*((k : ℝ)/4)/4 ≤ (hits (big u y e) (fullColor P f g j) c : ℝ)
  gFlips : (hits (residue P C y e) g true : ℝ) ≤ (k : ℝ)/1000
  jFlips : (hits (exactWord y e) j true : ℝ) ≤ Real.exp (-q)*(k : ℝ)/1000

end E138
