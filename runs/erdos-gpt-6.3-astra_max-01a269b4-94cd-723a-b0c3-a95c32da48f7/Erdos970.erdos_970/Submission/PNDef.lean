import Submission.Base

/-! The quantitative prime number theorem: analytic interfaces. -/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open Real Filter Finset

/-- Ramp sum in the first order smoothed Perron formula. -/
def ramp (x : ℝ) (a : ℕ → ℂ) := ∑ n ∈ seg x, a n * (1 - (n:ℂ)/x)

def Small (a : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → ‖a n‖ ≤ 1 + log n

def Line (c t : ℝ) : ℂ := c + (t:ℂ) * Complex.I

def integrand (F : ℂ → ℂ) (x : ℝ) (s : ℂ) := (x:ℂ)^s * F s / (s * (s+1))

def band (T : ℝ) (k : ℕ) : Set ℂ :=
  {s | |s.re-1| ≤ 1/T^100 ∧ |s.im| ≤ T^k}

/-- Holomorphic extension with a polynomial bound, in the region of interest. -/
def Nice (a : ℕ → ℂ) (T : ℝ) (k : ℕ) : Prop :=
  ∃ F : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → F s = LSeries a s) ∧
    ∀ s ∈ band T k, DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ T^200

def MellinFormula : Prop := ∀ (x c : ℝ), 0 < x → 1 < c → ∀ a : ℕ → ℂ, Small a →
  ramp x a = (1 / (2 * Real.pi : ℂ)) *
    ∫ t : ℝ, integrand (LSeries a) x (Line c t)

def AbsBound : Prop := ∀ᶠ u : ℝ in atTop, ∀ a : ℕ → ℂ, Small a →
    (∀ t : ℝ, ‖LSeries a (Line (1+1/u) t)‖ ≤ u^4) ∧
    Continuous (fun t : ℝ ↦ LSeries a (Line (1+1/u) t))

def RampBound : Prop := ∀ A : ℕ, ∃ k : ℕ, ∀ᶠ T : ℝ in atTop,
  ∀ x : ℝ, 0 < x → T^200 ≤ log x → log x ≤ 2*T^200 →
    ∀ a : ℕ → ℂ, Small a → Nice a T k → ‖ramp x a‖ ≤ x/T^A

variable {q : ℕ} [NeZero q]

/-- `L` with the possible pole at 1 removed. -/
def pole (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ = 1 then ((q.totient:ℂ) / q) else 0

/-- Small values and derivatives for the regular parts. -/
def RegBound : Prop := ∀ k : ℕ, ∀ᶠ T : ℝ in atTop,
  ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ T^k → ∀ χ : DirichletCharacter ℂ q,
    ∃ F : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re → s ≠ 1 → χ.LFunction s = F s + pole χ / (s-1)) ∧
      (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ F s) ∧
      ∀ s : ℂ, |s.re-1| ≤ 1/T → |s.im| ≤ T^k → ‖F s‖ ≤ T^4 ∧ ‖deriv F s‖ ≤ T^4

/-- Sufficient zero-free region and estimates. -/
def ZeroBound : Prop := ∀ k : ℕ, ∀ᶠ T : ℝ in atTop,
  ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ T^k → ∀ χ : DirichletCharacter ℂ q,
    ∃ H : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → H s = if χ = 1 then (s-1) * χ.LFunction s else χ.LFunction s) ∧
      (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ H s) ∧
      ∀ s ∈ band T k, 1/T^100 ≤ ‖H s‖ ∧ ‖deriv H s / H s‖ ≤ T^150

end E970.PN
