import Submission.FunctionHeight
import Submission.JetDefs

/-! # Field-side inputs to the finite global contact theorem -/

open Finset Polynomial TauCeti Erdos104.FunctionHeight
open scoped Polynomial.Bivariate WithZero
namespace Erdos104.JetInterpolation.TC
noncomputable section
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Output of the differential/ramification estimate needed by the jet theorem.
No algebraic closures, residue models or analytic representatives occur here. -/
structure JetField (hF : IsFunctionField k F) (tests : Finset (Place k F)) (X H : ℕ) where
  D : Derivation k F F
  ram : Place k F →₀ ℕ
  total_ram : mass (Place k F) ram ≤ X*H
  genus_le : genus k F ≤ X*H
  height_D : ∀ f, height hF f ≤ H → height hF (D f) ≤ (X*H:ℕ)
  regular : ∀ v ∈ tests, ∀ f:F, 0 ≤ v.ord f → -(ram v:ℤ) ≤ v.ord (D f)
  positive : ∀ v ∈ tests, ∀ f:F, 0 < v.ord f → D f ≠ 0 ∧ v.ord (D f)=v.ord f-((ram v:ℤ)+1)

/-- The only remaining local analytic test in the raw scalar-contact argument.
Unlike the global interpolation inputs, this is a single DVR, a finite set of
functions (rather than diagram-specific labels) and one mixed irreducible
implicit equation. Different sites may have different orders of contact. -/
def PacketTest (k F : Type*) [Field k] [Field F] [Algebra k F] (b S₀ : ℕ) : Prop :=
  ∀ (v : Place k F) (π : F) (D : Derivation k F F), v.ord π=1 → D π≠0 →
  ∀ (a h : ℕ) (Q : F[X][Y]) (Z : Finset F), 0<h → Irreducible Q → 0 < (Bivariate.swap Q).natDegree →
  (Bivariate.swap Q).natDegree ≤ a → 0 < Q.natDegree → Q.natDegree ≤ b →
  (∀ s ∈ Z, ∀ t ∈ Z, s≠t → v.ord (s-t) < h) →
  (∀ s ∈ Z, 0 ≤ v.ord s ∧ Simple Q s (D s) ∧ dxEval Q s (D s) ≠ 0 ∧
    ∃ t : F, t ≠ s ∧ 0 ≤ v.ord t ∧ (2*(h:ℤ) ≤ v.ord (t-s)) ∧
      v.valuation (slope Q (π/D π) s (D s)-(π/D π)*(D (t-s)/(t-s))) < 1) →
    Z.card ≤ S₀*(a+b+1)^2

end
end Erdos104.JetInterpolation.TC
