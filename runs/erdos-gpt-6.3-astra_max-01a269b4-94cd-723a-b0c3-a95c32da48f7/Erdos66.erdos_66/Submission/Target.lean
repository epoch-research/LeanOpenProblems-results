import Submission.CurveBase
import Submission.Height

/-! Specifications of the stages in the finite design construction. -/

namespace Erdos66
open Filter Finset NumberField
open scoped NumberField

noncomputable section

/-- A low-complexity coloring separating opposite points at almost all offsets. -/
def LineSupply : Prop := ∀ (K : Type) [Field K] [NumberField K] (h : ℕ), 0 < h →
  ∀ R : Finset (𝓞 K), ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* ZMod p),
    ∃ c : ZMod p → ℕ, Real.log #(univ.image c) ≤ 5 / (h : ℝ)^2 * Real.log p ∧
      ∀ (a d : ZMod p), d ≠ 0 →
        #(R.filter fun r ↦ φ r ≠ 0 ∧ c (a + φ r * d) = c (a - φ r * d)) ≤ 4*h

/-- Color control on the two roots in each pair of indexed parabolas. -/
def RootSupply : Prop := ∀ (k t h : ℕ), 0 < t → 0 < h → ∀ σ : Fin k → ℤ,
  (∀ i, σ i = 1 ∨ σ i = -1) →
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p % 4 = 3 →
    (∀ i, legendreSym p (shift t i) = σ i) →
    ∃ c : ZMod p → ℕ, Real.log #(univ.image c) ≤ 5 / (h : ℝ)^2 * Real.log p ∧
      RootBound k t c (8*h)

/-- A uniform family of designs before buffering the carries. -/
def CoreSupply : Prop := ∀ (ε ρ δ : ℝ), 0 < ε → 0 < ρ → 0 < δ → ∀ s : ℕ, 2 ≤ s →
  ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ X : ℝ in atTop,
    ∃ (p e b : ℕ) (S : Finset (ZMod k × ZMod p × ZMod p))
      (c : ZMod k × ZMod p × ZMod p → ℕ),
      p.Prime ∧ X ≤ Real.log p ∧ Real.log p ≤ 1000 * X ∧ k.Coprime (p * s * p) ∧
      S.card = k*p ∧ Regular S c k e b ∧ (e : ℝ) ≤ ε*k ∧ (b : ℝ) ≤ ρ*k ∧
      k * Real.log #(S.image c) ≤ δ * Real.log p

/-- Quantitative data from the finite design. -/
structure Design (D : ℕ) where
  S : Finset (ZMod D)
  c : ZMod D → ℕ

variable {D : ℕ}

def Design.g (A : Design D) : ℝ := (A.S.card : ℝ)^2 / D

def Design.labels (A : Design D) : Finset ℕ := A.S.image A.c

structure Design.Good (A : Design D) (ε ρ : ℝ) : Prop where
  one : 1 ≤ A.g
  lo : ∀ t, (1-ε)*A.g ≤ (#(reps A.S t) : ℝ)
  hi : ∀ t, (#(reps A.S t) : ℝ) ≤ (1+ε)*A.g
  exc : ∀ t, (#(bad A.S A.c t) : ℝ) ≤ ρ*A.g
  mult : ∀ t i j, #(fiber A.S A.c t i j) ≤ 2

def Supply : Prop := ∀ (ε ρ δ : ℝ), 0 < ε → 0 < ρ → 0 < δ → ∀ E : ℕ,
  ∃ G : ℕ, 1 ≤ G ∧ ∀ᶠ X : ℝ in atTop, ∀ excl : Finset ℕ, excl.card ≤ E →
    ∃ (D : ℕ) (A : Design D), D.Prime ∧ D ∉ excl ∧ X ≤ Real.log D ∧
      Real.log D ≤ 10000 * X ∧ A.Good ε ρ ∧ A.g ≤ G ∧
      G * Real.log A.labels.card ≤ δ * Real.log D
end
end Erdos66
