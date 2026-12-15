import Submission.Common

/-!
# Notation for the correlation argument

We use (0,X] as the summation interval. The cutoff for smoothness will be
allowed to vary with X. Stability at primes only, up to a given bound, will
suffice in the Fourier estimates.
-/

noncomputable section
namespace ET
open Finset Real

def avg (X : ℕ) (f : ℕ → ℝ) : ℝ := (∑ n ∈ Ioc 0 X, f n) / X

def corr (X : ℕ) (f g : ℕ → ℝ) (h : ℕ) : ℝ := avg X fun n ↦ f n * g (n+h)

def smooth (y n : ℕ) : ℝ := if n.maxPrimeFac ≤ y then 1 else 0

def centered (X y n : ℕ) : ℝ := smooth y n - avg X (smooth y)

def OneBounded (f : ℕ → ℝ) : Prop := ∀ n, |f n| ≤ 1

def Stable (x : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℝ) ≤ x → ∀ n : ℕ, f (p*n) = f n

def divSum (s : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ s, w d * ((if d ∣ n then 1 else 0) - 1 / (d:ℝ))

/-- Tests against approximate eigenfunctions of the shift. -/
def NoToneOn (s : Finset ℕ) (N ε τ : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) →
    (∀ n, ‖g (n+1) - z * g n‖ ≤ τ) →
    ‖∑ n ∈ s, (f n : ℂ) * g n‖ ≤ ε * N

def twist (f : ℕ → ℝ) (z : ℂ) (n : ℕ) : ℂ := (f n : ℂ) * z^n

/-- A normalized Dirichlet polynomial. -/
def scaled (M : ℝ) (s : Finset ℕ) (g : ℕ → ℂ) (t : ℤ) : ℂ := dp s g t / (M : ℂ)

namespace MR

/-- A small bin of primes from the band `(exp L, exp (L²)]`. -/
structure Bin (L : ℝ) where
  P : ℝ
  S : Finset ℕ
  lower : exp L ≤ P
  upper : P ≤ exp (L^2)
  prime : ∀ p ∈ S, Nat.Prime p
  narrow : ∀ p ∈ S, P ≤ (p:ℝ) ∧ (p:ℝ) ≤ P * exp (1 / L^16)

def Bin.poly {L : ℝ} (b : Bin L) := scaled b.P b.S fun _ ↦ 1

def Bin.term {L : ℝ} (b : Bin L) (N : ℝ) (g : ℕ → ℂ) (t : ℤ) : ℂ :=
  b.poly t * scaled (N/b.P) (dyad (N/b.P)) g t

theorem Bin.pos {L : ℝ} (b : Bin L) : 0 < b.P := (exp_pos _).trans_le b.lower

end MR
end ET
