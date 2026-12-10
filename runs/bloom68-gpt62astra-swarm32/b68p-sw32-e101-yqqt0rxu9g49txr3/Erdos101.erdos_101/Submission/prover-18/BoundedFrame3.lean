import Submission.OrdinaryRosterAPI29

/-! # Lightweight interface for the bounded intrinsic flex frame on a physical layout

All slope and incidence conditions concern genuine names only. A stochastic construction of
this interface appears in `FlexOrdinary3`. The reader applies even to assignment arrays
from a second extension, and ignores dummy-name values when the target is a scalar flex. -/

noncomputable section
namespace BoundedFrame3
open Erdos101.Ordinary29 MeasureTheory Filter Set
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

/-- Boundedness and interpolation are required on the live geometry only. -/
def Admissible (D : Layout Ω) (x : Ω) (w : ℕ → ℝ) (B : ℝ) : Prop :=
  (∀ i ∈ D.line x, |w i| ≤ B) ∧ ∀ e ∈ D.event x, ∃ a b : ℝ,
    ∀ j, w (D.edge x e j) = a + b * D.m x (D.edge x e j)

def FitsAt (D : Layout Ω) (x : Ω) (g : ℕ → Fin k → ℝ) (w : ℕ → ℝ) (c : Fin k → ℝ) : Prop :=
  ∀ i ∈ D.line x, w i = ∑ j, g i j * c j

/-- Interface for an individual well-conditioned bounded-flex basis and its readout. -/
structure Good (D : Layout Ω) (x : Ω) (g : ℕ → Fin k → ℝ) (r : (ℕ → ℝ) → Fin k → ℝ) : Prop where
  columns : ∀ j, Admissible D x (fun i => g i j) 1
  solve : ∀ (w : ℕ → ℝ) (B : ℝ), 0 ≤ B → Admissible D x w B →
    FitsAt D x g w (r w) ∧ ∀ j, |r w j| ≤ 2*B
  unique : ∀ (w : ℕ → ℝ) {c d : Fin k → ℝ}, FitsAt D x g w c → FitsAt D x g w d → c = d

/-- `rows x i` is the intrinsic vector mark. Covariance with a specific acting group is
supplied separately to keep this common interface independent of group and action choices. -/
structure Frame (D : Layout Ω) (μ : Measure Ω) (k : ℕ) where
  rows : Ω → ℕ → Fin k → ℝ
  read : Ω × (ℕ → ℝ) → Fin k → ℝ
  rows_meas : Measurable rows
  read_meas : Measurable read
  good : ∀ᵐ x ∂μ, Good D x (rows x) (fun w => read (x,w))

end BoundedFrame3
