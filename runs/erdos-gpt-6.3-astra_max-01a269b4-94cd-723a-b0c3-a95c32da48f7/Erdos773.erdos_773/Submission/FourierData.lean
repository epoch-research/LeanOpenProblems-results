import Submission.Stage

/-! # Sampled Fourier data used in the inverse argument

All circle integrals required in the first inverse step are exact on finite grids.
In particular, `corr` is a fourth moment on a grid, with a frequency offset.
-/
noncomputable section
namespace E773.FI
open Finset Filter

def tri (T : ℕ) (p : ZZ) (f g h : Fn) : ℂ :=
  ∑ a ∈ box T, f (P1 p a) * star (g (P2 p a)) * star (h (P3 p a))

def triD (T : ℕ) (p : ZZ) (t : ℤ) (f g h : Fn) : ℂ :=
  tri T p (diff f (pyU p * (2*t))) (diff g (pyV p * (2*t))) (diff h (pyW p * (2*t)))

def grid (n : ℕ) := 16*n+1

def corr (n : ℕ) (f : Fn) (b : ℝ) : ℝ :=
  (n : ℝ) / grid n * ∑ j ∈ range (grid n),
    ‖ft n f ((j:ℝ) / grid n)‖^2 * ‖ft n f ((j:ℝ) / grid n + b)‖^2

def high (m T : ℕ) : Finset ℕ := (range m).filter fun j => T < m / j.gcd m

def aliasTail (n : ℕ) (f : Fn) (m T : ℕ) : ℝ :=
  ∑ j ∈ high m T, corr n f ((j:ℝ)/m)

def scaleLen (p : ZZ) : ℕ := (pyU p).natAbs * (pyV p).natAbs * (pyW p).natAbs

def m1 (p : ZZ) := (pyV p).natAbs * (pyW p).natAbs
def m2 (p : ZZ) := (pyU p).natAbs * (pyW p).natAbs
def m3 (p : ZZ) := (pyU p).natAbs * (pyV p).natAbs

def angle (n : ℕ) (p : ZZ) (j k : ℕ) := ((k:ℝ) + (j:ℝ)/grid n) / scaleLen p

def scan (n : ℕ) (p : ZZ) (f g h : Fn) (a b c : ℝ) : ℝ :=
  ∑ j ∈ range (grid n), ∑ k ∈ range (scaleLen p),
    ‖ft n f (a + (pyU p:ℝ) * angle n p j k)‖ *
    ‖ft n g (b + (pyV p:ℝ) * angle n p j k)‖ *
    ‖ft n h (c + (pyW p:ℝ) * angle n p j k)‖

/-- Sample on a coset of the order-m subgroup. Assume s=1 or s=−1. -/
def site (n m : ℕ) (s a : ℝ) (j k : ℕ) : ℝ :=
  a + s * (((k:ℝ) + (j:ℝ)/grid n)/m)

def mass (n : ℕ) (f : Fn) (m : ℕ) (s a : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range m, ‖ft n f (site n m s a j k)‖^2

def smallMass (n : ℕ) (f : Fn) (m : ℕ) (s a η : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range m, if ‖ft n f (site n m s a j k)‖ ≤ η then ‖ft n f (site n m s a j k)‖^2 else 0

/-- A simultaneous spectral witness at small rational translates of a common angle. -/
def Witness (n K : ℕ) (p : ZZ) (t : ℤ) (f g h : Fn) : Prop :=
  ∃ (θ a b c : ℝ) (l : ℕ), 0 < l ∧ l ≤ K ∧
    (∃ x : ℤ, (l:ℝ)*a = x) ∧ (∃ y : ℤ, (l:ℝ)*b = y) ∧ (∃ z : ℤ, (l:ℝ)*c = z) ∧
    1 ≤ (K:ℝ) * ‖amb n f (pyU p * (2*t)) (a + (pyU p:ℝ) * θ)‖ ∧
    1 ≤ (K:ℝ) * ‖amb n g (pyV p * (2*t)) (b + (pyV p:ℝ) * θ)‖ ∧
    1 ≤ (K:ℝ) * ‖amb n h (pyW p * (2*t)) (c + (pyW p:ℝ) * θ)‖

variable [Scale]

def TriHot (f g h : Fam) : Prop :=
  ∃ (S : ℕ → Finset (ZZ × ℤ)) (K : ℕ → ℕ), Mild (vn K) ∧ nH ≪ₛ sz S ∧
    ∀ᶠ i in U, ∀ a ∈ S i,
      Good (R i) (K i) a.1 ∧ a.2 ∈ bM i ∧ a.2 ≠ 0 ∧
      (spanR i : ℝ)^2 ≤ K i * ‖triD (extent i) a.1 a.2 (f i) (g i) (h i)‖

/-- Joint high denominator tail at one of the three shifted inputs. -/
def tail (f : Fam) (T : ℕ → ℕ) (u : ZZ → ℤ) (m : ZZ → ℕ) (i : ℕ) (s : ZZ × ℤ) : ℝ :=
  aliasTail (N i) (diff (f i) (u s.1 * (2*s.2))) (m s.1) (T i)

def Aliases (u : ZZ → ℤ) (m : ZZ → ℕ) : Prop :=
  ∀ (f : Fam), Bdd f → ∀ (T K : ℕ → ℕ), ¬Mild (vn T) → Mild (vn K) →
  ∀ S : ℕ → Finset (ZZ × ℤ), (∀ᶠ i in U, ∀ s ∈ S i, Good (R i) (K i) s.1 ∧ s.2 ∈ bM i) →
    Tiny ((val fun i => ∑ s ∈ S i, tail f T u m i s) / nH)

def Matched (f g h : Fam) : Prop :=
  ∃ (S : ℕ → Finset (ZZ × ℤ)) (K : ℕ → ℕ), Mild (vn K) ∧ nH ≪ₛ sz S ∧
    ∀ᶠ i in U, ∀ a ∈ S i, Good (R i) (K i) a.1 ∧ a.2 ∈ bM i ∧ a.2 ≠ 0 ∧
      Witness (N i) (K i) a.1 a.2 (f i) (g i) (h i)

end E773.FI
