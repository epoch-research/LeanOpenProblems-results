import Submission.BankDef

/-! # Transporting an averaged saving along a common subtree -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

/-- Assemble dyadic estimates inside a fixed proportion of the logarithmic axis. -/
def Bands : Prop := ∀ a b c : ℝ, 0 < a → a < b → b < c →
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in atTop,
    ∀ (f : ℕ → ℝ) (H : ℝ), (∀ p, 0 ≤ f p) → 0 ≤ H →
      (∀ P : ℝ, 0 < P → a*t ≤ log P → log P ≤ b*t →
        H * (block P).card / P ≤ ∑ p ∈ block P, f p) →
      δ * H ≤ ∑ p ∈ pr (exp (a*t)) (exp (c*t)), f p

/-- Superharmonicity restricted to a common family of descendants. -/
structure Carry (Y : ℝ) (Z : ℕ) (F : Fund) (L : ℝ) : Prop where
  nonneg : ∀ b d z, 0 ≤ F b d z
  step : ∀ b d z, Node Y b d z → z ≤ Z → L ≤ log (Y/d) →
    ∑ p ∈ kids b (log (Y/d)) z, F (!b) (d*p) p ≤ F b d z

/-- A gain valid within a specified sector of the tree. -/
def AtBand (Y : ℝ) (Z : ℕ) (F : Fund) (b : Bool) (m L T H : ℝ) : Prop :=
  ∀ d z, Node Y b d z → z ≤ Z → L ≤ log (Y/d) → log (Y/d) ≤ T →
    log (Y/d) ≤ m * log z → H * (Y/d) / (log (Y/d))^2 ≤ F b d z

/-- One step of propagation, extending the sector by 1/2. -/
def Lift : Prop := ∀ m : ℝ, 2.04 ≤ m → ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
  ∀ (Y : ℝ) (Z : ℕ) (F : Fund) (b : Bool) (T H : ℝ),
    0 < Y → Carry Y Z F L → 0 ≤ H → AtBand Y Z F b m L T H →
      AtBand Y Z F (!b) (m+0.5) (2*L) T (c*H)

/-- Iterated propagation to the terminal conditions for the guide potential. -/
def Reach : Prop := ∀ C : ℝ, 10 ≤ C → ∃ D c : ℝ, 2 ≤ D ∧ 0 < c ∧
  ∀ᶠ L : ℝ in atTop, ∀ (Y : ℝ) (Z : ℕ) (F : Fund) (H : ℝ),
    0 < Y → Carry Y Z F L → 0 ≤ H → AtBand Y Z F true 2.04 L (D*L) H →
      ∀ b, AtBand Y Z F b C (D*L/2) (D*L) (c*H)

/-- A gain transferred from scale `[L,D*L]` to the starting vertex. -/
def Route : Prop := ∃ D E c : ℝ, 2 ≤ D ∧ D ≤ E ∧ 0 < c ∧
  ∀ᶠ L : ℝ in atTop, ∀ (Y : ℝ) (Z : ℕ) (F : Fund) (H : ℝ),
    0 < Y → Live true (log Y) Z → log Y/10 ≤ log Z → E*L ≤ log Y →
    Carry Y Z F L → 0 ≤ H → AtBand Y Z F true 2.04 L (D*L) H →
      c * H * Y / (log Y)^2 ≤ F true 1 Z

end E970.Tree
