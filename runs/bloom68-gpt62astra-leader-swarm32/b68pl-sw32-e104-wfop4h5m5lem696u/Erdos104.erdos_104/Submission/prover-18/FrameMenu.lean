import Submission.PinnedPocket
import Submission.ScalarTemplate

/-! Uniform ordinary frame coverage with a finite fixed menu. -/
noncomputable section
namespace Erdos104.FrontDesign
open StablePocket ScalarTemplate MvPolynomial ComplexConjugate

/-- This site array is the one consumed by the ordinary masked two-layer seed scheduler. -/
def affineRow {I : Type*} (x : I→ℂ) : I×Bool → ℂ := fun j => if j.2 then conj (x j.1) else x j.1

/-- Only a literal finite register file and scalar polynomials. This contains no function
field, rank, oversampling on a quotient, or choice of good initial directions. -/
def Frames {V : Type*} (N D : Bool→MvPolynomial V ℂ) : Prop :=
  ∀ J : ℕ, ∀ ε > (0:ℝ), ∃ N₀:ℕ, ∀ {n m} {A:Collapse.Pattern n m} {hp:Collapse.Populated A}
    (P : Ready A hp J 40 N₀) (t:ℕ) (p u:ℂ), ‖u‖=1 →
    ∃ S:Finset P.run.sel.U, (S.card:ℝ)≤ ε*Real.sqrt P.run.sel.U.card ∧
      Covered N D S (affineRow (PinnedPocket.site P.run t p u))

end Erdos104.FrontDesign
