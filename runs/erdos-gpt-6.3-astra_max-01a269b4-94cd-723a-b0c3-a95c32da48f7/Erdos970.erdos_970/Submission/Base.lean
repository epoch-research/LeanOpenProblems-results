import Mathlib

/-!
Basic notation for the interval sieve. The interval is always left-open,
right-closed. `a` is the residue *removed*, and need not be positive.
-/

noncomputable section
namespace E970
open Finset Filter Real

/-- The integers in (0,x]. -/
def seg (x : ℝ) : Finset ℕ := Ioc 0 ⌊x⌋₊

@[simp] theorem mem_seg {x : ℝ} {n : ℕ} : n ∈ seg x ↔ 0 < n ∧ (n:ℝ) ≤ x := by
  rw [seg, mem_Ioc]
  by_cases hx : 0 ≤ x
  · rw [Nat.le_floor_iff hx]
  · rw [Nat.floor_of_nonpos (by linarith)]
    simp [show ¬ (n:ℝ) ≤ x by linarith [Nat.cast_nonneg (α := ℝ) n]]; omega

/-- The primes in (x,y]. -/
def pr (x y : ℝ) : Finset ℕ := (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ x < (p:ℝ))

@[simp] theorem mem_pr {x y : ℝ} {p : ℕ} : p ∈ pr x y ↔ p.Prime ∧ x < p ∧ (p:ℝ) ≤ y := by
  simp only [pr, mem_filter, Nat.mem_primesLE]
  by_cases hp : p.Prime
  · have := hp.pos
    by_cases hy : 0 ≤ y
    · rw [Nat.le_floor_iff hy]; tauto
    · rw [Nat.floor_of_nonpos (by linarith)]
      have : ¬ (p:ℝ) ≤ y := by linarith [Nat.cast_pos (α := ℝ) |>.mpr hp.pos]
      simp [this, hp.ne_zero]
  · tauto

/-- A dyadic block of primes. -/
def block (R : ℝ) := pr R (2*R)

/-- Avoidance of all primes strictly below z. -/
def clean (a : ℤ) (z n : ℕ) : Prop :=
  ∀ p ∈ Nat.primesBelow z, ¬ (p:ℤ) ∣ (n:ℤ) - a

instance (a : ℤ) (z n : ℕ) : Decidable (clean a z n) := by unfold clean; infer_instance

/-- Sift in the residue class a modulo d. -/
def col (x : ℝ) (a : ℤ) (d z : ℕ) : ℝ :=
  (((seg x).filter fun n : ℕ ↦ (d:ℤ) ∣ (n:ℤ) - a ∧ clean a z n).card : ℝ)

/-- Quotient rounded up, and residue in (-d,0]. -/
def shift (a : ℤ) (d : ℕ) : ℤ := -((-a) / (d:ℤ))
def rem (a : ℤ) (d : ℕ) : ℤ := a - d * shift a d

/-- Prime number theorem for logarithmic moduli, stated with a power-log error. -/
def SW : Prop := ∀ A B : ℕ, ∀ᶠ x : ℝ in atTop, ∀ q a : ℕ,
    0 < q → (q:ℝ) ≤ (log x)^B → q.Coprime a →
    |(∑ p ∈ (pr 0 x).filter (fun p ↦ p ≡ a [MOD q]), log p) - x/q.totient| ≤ x/(log x)^A

/-- The power-log bound for the Liouville summatory function. -/
def Lio : Prop := ∀ A : ℕ, ∀ᶠ x : ℝ in atTop,
    |∑ n ∈ seg x, (ArithmeticFunction.liouville n : ℝ)| ≤ x/(log x)^A

/-- An upper bound on the ordinary (unconditioned) sifted set. -/
def SelBound : Prop := ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ a : ℤ, ∀ z : ℕ,
    Real.sqrt x ≤ z → col x a 1 z ≤ 2*x/log x + C*x/(log x)^2

/-- The improvement required on average over three primes. -/
def LocalGain : Prop := ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → ∀ᶠ B : ℝ in atTop,
    ∀ᶠ x : ℝ in atTop, ∀ R S P : ℝ, 1 < S → 2*S < R → 1 < P → 2*P < S →
    log x / 10 ≤ log S →
    B*log (log x) ≤ log (x/(R*S)) → log (x/(R*S)) ≤ C*B*log (log x) →
    0.46 * log (x/(R*S)) ≤ log P → log P ≤ 0.48 * log (x/(R*S)) →
    ∀ a : ℤ,
    ((block R).card:ℝ) * (block S).card * (block P).card / 100 ≤
      ∑ r ∈ block R, ∑ s ∈ block S, ∑ p ∈ block P,
        let y := x / ((r*s*p:ℕ) : ℝ)
        if col x a (r*s*p) p ≤ y/(log y / 2 + A*log (log x)) then (1:ℝ) else 0

end E970
