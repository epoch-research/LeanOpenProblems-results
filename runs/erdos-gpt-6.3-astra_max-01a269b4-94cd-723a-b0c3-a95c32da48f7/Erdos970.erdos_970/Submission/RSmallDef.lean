import Submission.AuxDef
import Submission.LocDef

/-!
# Averaging the aligned progressions: small heights

Write `η = V*a - U`. In a column having the rational residue `U/V`,
use the variable `m` given by `V*n = U + r*m` and average over primes r.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset Filter

/-- Length in the first prime, divided by the scale R; m > 0. -/
def width (l h : ℝ) (m : ℕ) := max 0 (min 2 (h/m) - max 1 (l/m))

def strip (R l h : ℝ) (m : ℕ) := (block R).filter fun r : ℕ ↦
    R*l ≤ (r:ℝ)*m ∧ (r:ℝ)*m ≤ R*h

def ok (η m : ℤ) (V z r : ℕ) : Prop :=
  (V:ℤ) ∣ m*r - η ∧ ∀ q ∈ Nat.primesBelow z, ¬ (V:ℤ)*q ∣ m*r - η

instance (η m : ℤ) (V z r : ℕ) : Decidable (ok η m V z r) := by unfold ok; infer_instance

def inner (R l h : ℝ) (η m : ℤ) (V z : ℕ) : ℝ :=
  ∑ r ∈ strip R l h m.natAbs with ok η m V z r, log r

/-- Elementary geometry combined with the mixed-model interval estimate. -/
def WeightedWidth : Prop := ∀ᶠ z : ℕ in atTop, ∀ D : Finset ℕ, ∀ l h : ℝ,
    0 ≤ l → l ≤ h →
    (∑ m ∈ seg h, mixWt z D m * width l h m) * log z ≤ 0.70*(h-l) + 0.001*z

/-- Local densities when testing primes r with r*m ≡ η (mod V).
Used when V is coprime to m and η, and no q < z divides m and η. -/
def dens (V : ℕ) (η m : ℤ) (q : ℕ) : ℝ :=
  if (q:ℤ) ∣ η ∨ (q:ℤ) ∣ m then 0 else if q ∣ V then 1/(q:ℝ) else 1/((q:ℝ)-1)

def alignedSet (V : ℕ) (η : ℤ) (z : ℕ) :=
  (Nat.primesBelow z).filter (fun q ↦ q ∣ V ∨ (q:ℤ) ∣ η)

def Usable (V z : ℕ) (η m : ℤ) : Prop :=
  V.Coprime η.natAbs ∧ V.Coprime m.natAbs ∧
    ∀ q ∈ Nat.primesBelow z, ¬ ((q:ℤ) ∣ η ∧ (q:ℤ) ∣ m)

def LocalDens : Prop := ∀ᶠ z : ℕ in atTop, ∀ V : ℕ, 0 < V → V ≤ z^2000 →
    ∀ η m : ℤ, Usable V z η m →
    (∀ q ∈ Nat.primesBelow z, 0 ≤ dens V η m q ∧ dens V η m q ≤ 1/((q:ℝ)-1)) ∧
    (1/(V.totient:ℝ)) * (∏ q ∈ Nat.primesBelow z, (1 - dens V η m q)) ≤
      1.001 / V * mixWt z (alignedSet V η z) m.natAbs

/-- Applying SW to the baseline and simultaneous hits. -/
def HitEstimate : Prop := ∀ C K A : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ z V : ℕ, 2 ≤ z → (z:ℝ) ≤ (log R)^C → 0 < V → V ≤ z^2000 →
    ∀ η m : ℤ, Usable V z η m → m ≠ 0 → ∀ l h : ℝ, 0 ≤ l → l ≤ h →
    ∀ d ∈ monoSet z K,
    |(∑ r ∈ strip R l h m.natAbs with (V:ℤ)*d ∣ m*(r:ℕ) - η, log r) -
      R * width l h m.natAbs * (1/(V.totient:ℝ)) *
        (∏ q ∈ d.primeFactors, dens V η m q)| ≤ R / (log R)^A

/-- An upper bound after sifting on the prime variable. -/
def SmallInner : Prop := ∀ C A : ℕ, ∃ Z : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ z V : ℕ, Z ≤ z → (z:ℝ) ≤ (log R)^C → 0 < V → V ≤ z^2000 →
    ∀ η m : ℤ, V.Coprime η.natAbs → m ≠ 0 → ∀ l h : ℝ, 0 ≤ l → l ≤ h →
      inner R l h η m V z ≤
        (1.005 * R / V) * (mixWt z (alignedSet V η z) m.natAbs * width l h m.natAbs) +
          R / (log R)^A

/-- Positive and negative cofactor lengths after the switching of variables. -/
def loP (R : ℝ) (U : ℤ) := max 0 (-(U:ℝ)/R)
def hiP (R y : ℝ) (U : ℤ) (V : ℕ) := max 0 ((V:ℝ)*y - (U:ℝ)/R)
def loN (R y : ℝ) (U : ℤ) (V : ℕ) := max 0 ((U:ℝ)/R - (V:ℝ)*y)
def hiN (R : ℝ) (U : ℤ) := max 0 ((U:ℝ)/R)

def Switching : Prop := ∀ R y : ℝ, 1 < R → 1 < y → ∀ a U : ℤ, ∀ V z : ℕ,
    0 < V →
    let η := (V:ℤ)*a - U
    ∑ r ∈ (block R).filter (exceptional R y z a U V), log r * col (R*y) a r z ≤
      (∑ r ∈ block R, log r) +
      (∑ m ∈ seg (hiP R y U V), inner R (loP R U) (hiP R y U V) η m V z) +
      (∑ m ∈ seg (hiN R U), inner R (loN R y U V) (hiN R U) η (-m) V z)

/-- The small-height part of the required bound. -/
def SmallCase : Prop := ∀ C : ℕ, ∀ᶠ R : ℝ in atTop, ∀ y : ℝ, ∀ z : ℕ,
    ∀ a U : ℤ, ∀ V : ℕ, Params C R y z U V →
    (V:ℝ) ≤ y^100 → |(U:ℝ)| ≤ R*y^1000 →
    (((block R).filter (exceptional R y z a U V)).card:ℝ) ≤ 0.95 * (block R).card

end E970.RatCol
