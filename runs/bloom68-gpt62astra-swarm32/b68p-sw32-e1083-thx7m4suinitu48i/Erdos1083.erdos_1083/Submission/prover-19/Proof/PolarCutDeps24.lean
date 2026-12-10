import Submission.Proof.Work.HamSandwich
import Submission.Proof.Work3.WallCodes
import Submission.Proof.Work.SignCross

/-!
# Inputs for polar polynomial cuts

Importing this module makes the concrete `HamCut.sandwichOracle` available. The two
trace lemmas below specialize the transferred theorems to the locally proved ambient
component bound. Neither chooses a partition nor constructs a graph pass.
-/

namespace Polar24.CutDeps

open Erdos1083 MvPolynomial
open scoped Classical

theorem ambientBound (j : ℕ) : Trace.AmbientBound j :=
  Partition.card_nonzeroComponent_representatives (d := j)

/-- The f114 component-image estimate, with its ambient input discharged. -/
theorem wall_component_image (m k D : ℕ) :
    ∃ C : ℕ, ∀ (E : Finset (Fin m → ℝ)) (g : MvPolynomial (Fin m) ℝ),
      Trace.WallDep E k D → (∀ x ∈ E, eval x g ≠ 0) →
      (E.image (connectedComponentIn {x | eval x g ≠ 0})).card ≤ C * (g.totalDegree + 1)^k :=
  Trace.wall_component_image m k D (fun j _ => ambientBound j)

/-- `TraceCells.code` and `Work.SignCross`'s `strictSignPattern` agree definitionally. -/
theorem wall_codes (m k D : ℕ) :
    ∃ C : ℕ, ∀ (t : ℕ) (F : Fin t → MvPolynomial (Fin m) ℝ) (E : Finset (Fin m → ℝ)),
      Trace.WallDep E k D → (∀ x ∈ E, eval x (∏ i, F i) ≠ 0) →
      (E.image (Partition.strictSignPattern F)).card ≤ C * ((∏ i, F i).totalDegree + 1)^k :=
  TraceCells.wall_codes m k D (fun j _ => ambientBound j)

end Polar24.CutDeps
