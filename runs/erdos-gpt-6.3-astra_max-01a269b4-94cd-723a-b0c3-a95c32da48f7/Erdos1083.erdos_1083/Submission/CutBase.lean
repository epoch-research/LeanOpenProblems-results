import Submission.Zone
/-! # Hyperplane cuttings: notation -/

namespace Erdos1083.Cut
open Finset Module

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Strict signs on a list of forms. -/
def HasSign {I : Type} (f : I → Dual ℝ E) (p : I → Bool) (x : E) : Prop :=
  ∀ i, if p i then 0 < f i x else f i x < 0

noncomputable def signs {I : Type} [Fintype I] (f : I → Dual ℝ E) (X : Set E) : Finset (I → Bool) := by
  classical exact univ.filter (fun p => ∃ x ∈ X, HasSign f p x)

/-- Relative interior in the simplicial case. -/
def Pos {J : Type} [Fintype J] (v : J → E) (x : E) : Prop :=
  ∃ c : J → ℝ, (∀ j, 0 < c j) ∧ ∑ j, c j • v j = x

def Cross {J : Type} (v : J → E) (y : Dual ℝ E) : Prop :=
  (∃ j, 0 < y (v j)) ∧ ∃ j, y (v j) < 0

/-- A list of hyperplanes in general position. -/
def GP {I : Type} (f : I → Dual ℝ E) : Prop :=
  ∀ S : Finset I, S.card ≤ finrank ℝ E → LinearIndependent ℝ (fun i : S => f i)

end Erdos1083.Cut
