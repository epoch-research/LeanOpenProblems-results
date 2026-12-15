import Submission.AuxDef
import Submission.LocDef

/-!
# Aligned residue classes at large heights

We can afford to average the *variance* over all integers r. Write η=Va−U.
If r divides η, and V is coprime to r, the residue of `shift a r` modulo d
can be read from the translated interval of length V in `reads` below.
The same formula defines a residue (for each d coprime to r) without requiring
r to divide η. This extension makes the averaging particularly simple.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset Filter

/-- The initial portion of a block; no primality restriction. -/
def initial (R : ℝ) := seg (1.2*R) \ seg R

def reads (η : ℤ) (V d r : ℕ) (s : ℤ) : Prop :=
  r.Coprime (V*d) ∧ ∃ w ∈ Ico s (s + (V:ℤ)), ((V*d:ℕ):ℤ) ∣ r*w + η

instance (η : ℤ) (V d r : ℕ) (s : ℤ) : Decidable (reads η V d r s) := by
  unfold reads; infer_instance

def matchesAt (U η : ℤ) (V d r j : ℕ) : Prop :=
  reads η V d r (shift U r - (V:ℤ)*j)

instance (U η : ℤ) (V d r j : ℕ) : Decidable (matchesAt U η V d r j) := by
  unfold matchesAt; infer_instance

def periodSum (η : ℤ) (V d : ℕ) (s : ℤ) : ℝ :=
  (((range (V*d)).filter fun r ↦ reads η V d r s).card:ℝ)

def freq (R : ℝ) (U η : ℤ) (V d j : ℕ) : ℝ :=
  (((initial R).filter fun r ↦ matchesAt U η V d r j).card:ℝ)

/-- A single period is insensitive to the start of the interval. -/
def UnitDiff : Prop := ∀ η : ℤ, ∀ V d : ℕ, 0 < V → 0 < d → V.Coprime η.natAbs →
    ∀ s t : ℤ, |periodSum η V d s - periodSum η V d t| ≤
      4 * d * ((V*d).divisors.card:ℝ)^2

/-- Approximation by a complete-period average for each start value. -/
def Flat : Prop := ∀ᶠ R : ℝ in atTop, ∀ U η : ℤ, ∀ V d j : ℕ, 0 < V → 0 < d →
    ((V*d:ℕ):ℝ) ≤ R^(0.04:ℝ) → |(U:ℝ)| ≤ R^(1.03:ℝ) →
    |freq R U η V d j -
      ∑ r ∈ initial R, periodSum η V d (shift U r - (V:ℤ)*j) / (V*d:ℕ)| ≤ Real.sqrt R

/-- If U is large, changing the start by a small translation does not change
its empirical distribution significantly. -/
def ShiftFlat : Prop := ∀ᶠ R : ℝ in atTop, ∀ y : ℝ, 10 ≤ y → y^200 ≤ Real.sqrt R →
    ∀ U D : ℤ, R*y^1000 < |(U:ℝ)| → |(U:ℝ)| ≤ R^(1.03:ℝ) → |(D:ℝ)| ≤ y^110 →
    ∀ f : ℤ → ℝ, (∀ s, 0 ≤ f s ∧ f s ≤ 1) →
    |(∑ r ∈ initial R, f (shift U r + D)) - (∑ r ∈ initial R, f (shift U r))| ≤ R/y^100

/-- Uniformity of the congruences up to a small power. -/
def Uniform : Prop := ∀ C : ℕ, ∀ᶠ R : ℝ in atTop, ∀ y : ℝ, ∀ z : ℕ,
    ∀ a U : ℤ, ∀ V : ℕ, Params C R y z U V →
    (y^100 < (V:ℝ) ∨ R*y^1000 < |(U:ℝ)|) →
    ∀ d ∈ seg (y^6), ∀ j k : ℕ, j < d → k < d →
      |freq R U (V*a-U) V d j - freq R U (V*a-U) V d k| ≤ R/y^30

/-- Discrepancy determined by the residue above, extended by zero for
noninvertible moduli. -/
def fluct (x : ℝ) (U η : ℤ) (V r m : ℕ) :=
  ∑ j ∈ range m with matchesAt U η V m r j, dev x j m

/-- Identification of this discrepancy and compatibility of the residues. -/
structure Matching : Prop where
  at_most_one : ∀ U η : ℤ, ∀ V d r : ℕ, 0 < V → 0 < d → 0 < r →
    ((range d).filter (matchesAt U η V d r)).card ≤ 1
  pair : ∀ x : ℝ, ∀ U η : ℤ, ∀ V r m n : ℕ, 0 < V → 0 < r → 0 < m → 0 < n →
    fluct x U η V r m * fluct x U η V r n =
      ∑ j ∈ range (Nat.lcm m n) with matchesAt U η V (Nat.lcm m n) r j, dev x j m * dev x j n
  actual : ∀ x : ℝ, ∀ a U : ℤ, ∀ V r m : ℕ, 0 < V → 0 < r → 0 < m →
    r.Coprime (V*m) → (r:ℤ) ∣ (V:ℤ)*a - U →
    fluct x U (V*a-U) V r m = countMod x (shift a r) m - (⌊x⌋₊:ℝ)/m

/-- The variance of an extended Selberg test. -/
def Variance : Prop := ∀ C : ℕ, ∀ᶠ R : ℝ in atTop, ∀ y : ℝ, ∀ z : ℕ,
    ∀ a U : ℤ, ∀ V : ℕ, Params C R y z U V →
    (y^100 < (V:ℝ) ∨ R*y^1000 < |(U:ℝ)|) →
    ∀ w : ℕ → ℝ, (∀ m ∈ seg (y^3), |w m| ≤ y^(0.01:ℝ)) →
    ∑ r ∈ initial R, (∑ m ∈ seg (y^3),
      w m * fluct (1.05*y) U (V*a-U) V r m)^2 ≤ R*y^(1.7:ℝ)

/-- Exceptional columns give large values of the extended test. -/
def Detect : Prop := ∀ C : ℕ, ∀ᶠ R : ℝ in atTop, ∀ y : ℝ, ∀ z : ℕ,
    ∀ a U : ℤ, ∀ V : ℕ, Params C R y z U V →
    ∃ w : ℕ → ℝ, (∀ m ∈ seg (y^3), |w m| ≤ y^(0.01:ℝ)) ∧
    ∀ r ∈ initial R, r.Prime → exceptional R y z a U V r →
      y^(0.95:ℝ) ≤ ∑ m ∈ seg (y^3), w m * fluct (1.05*y) U (V*a-U) V r m

end E970.RatCol
