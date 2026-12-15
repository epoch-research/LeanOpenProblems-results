import Submission.WaveData
import Submission.GaussUnit
import Submission.VdcWeighted

/-! # Angular sampling and the signed sieve for Gaussian units -/
noncomputable section
namespace E773.GM
open Filter Finset

/-- Integer grid in the complex plane. -/
def emb (x : ZZ) : ℂ := (x.1:ℂ) + x.2 * Complex.I

def turn (x : ZZ) : ZZ := (-x.2, x.1)

def atom (x : ZZ) : ℝ := 1 / ‖emb x‖^2
def baseMass (r : ℕ) : ℝ := ∑ x ∈ shell r, atom x

def modeTerm (j : ℤ) (x : ZZ) : ℂ := (atom x:ℂ) * Vdc.mode j (emb x)
def modeSum (r : ℕ) (j : ℤ) : ℂ := ∑ x ∈ shell r, modeTerm j x

def clsSum (r : ℕ) (W : ZZ → ℝ) (j : ℤ) {m : ℕ} [NeZero m] (z : GU.Pair m) : ℂ :=
  ∑ x ∈ (shell r).filter (fun x => GU.ofInt m x = z), (W x:ℂ) * modeTerm j x

def mainTerm (j : ℤ) {m : ℕ} [NeZero m] (z : GU.Pair m) : ℂ :=
  if j = 0 ∧ GU.IsU z then ((GU.units m).card : ℂ)⁻¹ else 0

def liftPair (q : ℕ) (z : GU.Pair q) : ZZ := ((z.1.val:ℤ), (z.2.val:ℤ))

def resAvg (q : ℕ) (f : ZZ → ℂ) : ℂ :=
  if h : q ≠ 0 then
    letI : NeZero q := ⟨h⟩
    GU.avgPairs q (fun z => f (liftPair q z))
  else 0

def factor (p : ℕ) (x : ZZ) : ℝ :=
  if h : p ≠ 0 then
    letI : NeZero p := ⟨h⟩
    (if GU.IsU (GU.ofInt p x) then (p:ℝ)^2 / (GU.units p).card else 0) - 1
  else 0

def block (q : ℕ) (x : ZZ) : ℝ := ∏ p ∈ q.primeFactors, factor p x

def squarefrees (y : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 y).filter Squarefree

def sieve (y : ℕ) (x : ZZ) : ℝ := ∑ q ∈ squarefrees y, block q x

def weight (r y : ℕ) (x : ZZ) : ℝ := sieve y x / baseMass r

/-- Square shell, cut into four congruent sectors with half-open sides. -/
def Sectors : Prop := ∀ (r : ℕ), 0 < r → ∀ (f : ZZ → ℂ),
  ∑ x ∈ shell r, f x = ∑ k ∈ range 4, ∑ c ∈ Ico (r:ℤ) (2*r),
    ∑ d ∈ Ico (-c) c, f ((turn^[k]) (c,d))

def Normalization : Prop := ∀ r : ℕ, 0 < r → 1/100 ≤ baseMass r ∧ baseMass r ≤ 100

/-- Exact action on small periodic tests, by finite independence. -/
def SieveIdentity : Prop := ∀ (y m : ℕ) [NeZero m], m ≤ y → ∀ f : GU.Pair m → ℂ,
  (∑ q ∈ squarefrees y, resAvg (m*q) (fun x => (block q x:ℂ) * f (GU.ofInt m x))) = GU.avgUnits m f

def PeriodBlock : Prop := ∀ (q : ℕ) [NeZero q], ∀ x y : ZZ,
  GU.ofInt q x = GU.ofInt q y → block q x = block q y

variable [Scale]

def LowTotal : Prop := ∀ j : ℕ → ℤ, (∀ᶠ i in U, |(j i:ℝ)| ≤ (R i:ℝ)^(1/4:ℝ)) →
  Tiny (vc fun i => modeSum (R i) (j i) - if j i = 0 then (baseMass (R i) : ℂ) else 0)

def LowResidue : Prop := ∀ (j : ℕ → ℤ) (m : ℕ → ℕ) [∀ i, NeZero (m i)]
    (z : ∀ i, GU.Pair (m i)), Mild (vn m) →
    (∀ᶠ i in U, |(j i:ℝ)| ≤ (R i:ℝ)^(1/4:ℝ)) →
    Tiny (vc fun i => clsSum (R i) 1 (j i) (z i) - modeSum (R i) (j i) / (m i:ℂ)^2)

def HighResidue : Prop := ∀ (j : ℕ → ℤ) (m : ℕ → ℕ) [∀ i, NeZero (m i)]
    (z : ∀ i, GU.Pair (m i)), Mild (vn m) →
    (∀ᶠ i in U, (R i:ℝ)^(1/4:ℝ) ≤ |(j i:ℝ)| ∧ |(j i:ℝ)| ≤ (R i:ℝ)^50000) →
    Tiny (vc fun i => clsSum (R i) 1 (j i) (z i))

def RawAngles : Prop := ∀ (j : ℕ → ℤ) (m : ℕ → ℕ) [∀ i, NeZero (m i)]
    (z : ∀ i, GU.Pair (m i)), Mild (vn m) →
    (∀ᶠ i in U, |(j i:ℝ)| ≤ (R i:ℝ)^50000) →
    Tiny (vc fun i => clsSum (R i) 1 (j i) (z i) -
      if j i = 0 then (baseMass (R i) : ℂ) / (m i:ℂ)^2 else 0)

def Angular (W : Weights) : Prop := ∀ (j : ℕ → ℤ) (m : ℕ → ℕ) [∀ i, NeZero (m i)]
    (z : ∀ i, GU.Pair (m i)), Mild (vn m) →
    (∀ᶠ i in U, |(j i:ℝ)| ≤ (R i:ℝ)^50000) →
    Tiny (vc fun i => clsSum (R i) (W i) (j i) (z i) - mainTerm (j i) (z i))

def BlockSize : Prop := ∃ k : ℕ → ℝ, Mild (val k) ∧ ∀ᶠ i in U, ∀ x ∈ shell (R i),
  (∑ q ∈ squarefrees (R i), |block q x|) ≤ k i

end E773.GM
