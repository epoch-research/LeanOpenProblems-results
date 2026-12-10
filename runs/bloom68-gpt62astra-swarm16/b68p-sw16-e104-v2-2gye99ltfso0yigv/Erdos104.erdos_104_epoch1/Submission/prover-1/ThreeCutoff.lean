import Mathlib
namespace Erdos104.ThreePort
open Finset MvPolynomial
attribute [local instance low] Classical.propDecidable
def Cutoff (D B h : ℕ) : Prop :=
  ∀ (Q : Finset ℂ) (p : Q → Fin 3 → ℂ) (F : Fin 3 → MvPolynomial (Fin 2) ℝ) (n j : ℕ),
    (∀ i, (univ.image fun e => p e i).card ≤ n) →
    (∀ e, Function.Injective (p e)) → (∀ e i, ‖p e i - e.val‖ = 1) →
    (∀ i, F i ≠ 0 ∧ (F i).totalDegree ≤ D) →
    (∀ e i, eval ![(p e i).re,(p e i).im] (F i) = 0) →
    n^2 ≤ j*Q.card → n ≤ B*(j+1)^h
end Erdos104.ThreePort
