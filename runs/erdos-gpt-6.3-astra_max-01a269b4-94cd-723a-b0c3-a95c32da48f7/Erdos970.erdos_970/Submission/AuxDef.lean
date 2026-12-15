import Submission.SelDef

/-! Interfaces for estimates used in the interval sieve. -/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

/-- An effective version of Mertens' first theorem. -/
def Mert : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ v : ℝ, 0 ≤ v →
    |(∑ p ∈ pr 0 (exp v), log p / (p:ℝ)) - v| ≤ C

/-- Ratio of the elementary Euler products. -/
def MertProd : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℕ in atTop,
    ∀ x : ℝ, (z:ℝ) ≤ x →
    (∏ p ∈ (pr 0 x).filter (fun p ↦ z ≤ p), ((p:ℝ) / (p-1))) ≤ (1+ε)*log x/log z

/-- Convenient counts in dyadic blocks. -/
def Blocks : Prop := ∀ᶠ x : ℝ in atTop,
    0.99 * x ≤ ((block x).card:ℝ) * log x ∧ ((block x).card:ℝ) * log x ≤ 1.01*x

/-- Useful estimates for the counting function. -/
def PC : Prop := ∀ᶠ x : ℝ in atTop,
    x/log x - 2*x/(log x)^2 ≤ ((pr 0 x).card:ℝ) ∧ ((pr 0 x).card:ℝ) ≤ 2*x/log x

/-- The mixed model for the sieve on a family of aligned progressions.
At primes in `D` the excluded residue is 0, elsewhere the exclusion is uniform
on the nonzero residues. -/
def mixFac (D : Finset ℕ) (q n : ℕ) : ℝ :=
  if q ∈ D then (if q ∣ n then 0 else 1)
  else if q ∣ n then 1 else 1 - 1/((q:ℝ)-1)

def mixWt (z : ℕ) (D : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ q ∈ Nat.primesBelow z, mixFac D q n

/-- Harmonic sum bound by the full Euler product. -/
def MixEuler : Prop := ∀ (x : ℝ) (z : ℕ), (z:ℝ) ≤ x → ∀ D : Finset ℕ,
    ∑ n ∈ seg x, mixWt z D n / n ≤
      ∏ p ∈ (pr 0 x).filter (fun p ↦ z ≤ p), ((p:ℝ) / (p-1))

/-- Uniform estimate on arbitrary subintervals, with a small additive error. -/
def MixBound : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℕ in atTop,
    ∀ x : ℝ, (z:ℝ) ≤ x → ∀ D : Finset ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ x →
    (∑ n ∈ (seg b \ seg a), mixWt z D n) * log z ≤ (1+ε)*(b-a) + ε*x

/-- A family of small monomials on the primes below z. -/
def monoSet (z K : ℕ) := (seg ((z:ℝ)^K)).filter fun d ↦
      Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z

/-- Elementary upper sieve at a sufficiently large fixed power level. -/
def UpperProd : Prop := ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ z : ℕ in atTop, ∀ g : ℕ → ℝ,
    (∀ q ∈ Nat.primesBelow z, 0 ≤ g q ∧ g q ≤ 1/((q:ℝ)-1)) →
    ∃ w : ℕ → ℝ, (∀ d ∈ monoSet z K, |w d| ≤ (z:ℝ)^K) ∧
    (∀ A : Finset ℕ, (if Disjoint A (Nat.primesBelow z) then (1:ℝ) else 0) ≤
      ∑ d ∈ monoSet z K, w d * (if d.primeFactors ⊆ A then 1 else 0)) ∧
    ∑ d ∈ monoSet z K, w d * (∏ q ∈ d.primeFactors, g q) ≤
      1.001 * ∏ q ∈ Nat.primesBelow z, (1 - g q)

/-- Centered count with a common translation. -/
def dev (x : ℝ) (a : ℕ) (d : ℕ) := countMod x (a:ℤ) d - (⌊x⌋₊:ℝ)/d

def cov (x : ℝ) (m n : ℕ) : ℝ :=
  (∑ a ∈ range (Nat.lcm m n), dev x a m * dev x a n) / (Nat.lcm m n : ℝ)

/-- A weak but sufficient variance bound over all small pairs. -/
def CovBound : Prop := ∀ᶠ x : ℝ in atTop,
   ∑ m ∈ seg (x^2), ∑ n ∈ seg (x^2), |cov x m n| ≤ x ^ (1.5:ℝ)

end E970
