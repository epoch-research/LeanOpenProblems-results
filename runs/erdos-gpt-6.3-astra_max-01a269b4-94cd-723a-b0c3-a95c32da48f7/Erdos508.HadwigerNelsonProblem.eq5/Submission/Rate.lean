import Submission.Prediction

/-!
# Finite observations with a code length

A book is a finite measurable observation with a real nonnegative length
for each possible tag, satisfying Kraft's inequality (in natural units).
`Cheap μ E f` asks that the initial segments of the trajectory of `f` can
be recovered up to any fixed accuracy on `E` with arbitrarily small
asymptotic cost per step, integrated over `E`.
-/

open MeasureTheory Filter Set
noncomputable section
namespace HN.Harm

structure Book (Ω : Type) [MeasurableSpace Ω] where
  Tag : Type
  [finite : Fintype Tag]
  tag : Ω → Tag
  meas : ∀ t, MeasurableSet {x | tag x = t}
  cost : Tag → ℝ
  nonneg : ∀ t, 0 ≤ cost t
  kraft : ∑ t, Real.exp (-cost t) ≤ 1

attribute [instance] Book.finite

variable {Ω : Type} [MeasurableSpace Ω]

def Book.price (B : Book Ω) (x : Ω) : ℝ := B.cost (B.tag x)

def Book.Shadows (B : Book Ω) (E : Set Ω) (f : Ω → X) (N : ℕ) (δ : ℝ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, B.tag x = B.tag y →
    ∀ j : ℕ, j < N → dist (ev (rho^j) (f x)) (ev (rho^j) (f y)) ≤ δ

def Cheap (μ : Measure Ω) (E : Set Ω) (f : Ω → X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ a : ℝ, 0 < a → ∀ᶠ N : ℕ in atTop, ∃ B : Book Ω,
    B.Shadows E f N δ ∧ (∫ x in E, B.price x ∂μ) ≤ a * N

end HN.Harm
