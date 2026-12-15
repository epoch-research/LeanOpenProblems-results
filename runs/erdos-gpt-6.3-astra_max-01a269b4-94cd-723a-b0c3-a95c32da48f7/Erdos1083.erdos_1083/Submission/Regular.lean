import Submission.Generic
/-! # Certificates holding on a set of edges -/
noncomputable section
namespace Erdos1083
open Filter MvPolynomial

variable {E A T : Type}

open scoped Classical in
/-- No polynomial of bounded degree captures a positive fraction of the edges in this band. -/
def Avoid (U : Ultrafilter ℕ) (s : ℕ → Finset E) (S : Set (ℕ × E)) (x : ℕ × E → T → ℝ) :=
  ∀ D : ℕ, ∀ c : ℝ, 0 < c → ∀ᶠ n in (U : Filter ℕ),
    ∀ P : MvPolynomial T ℝ, P ≠ 0 → P.totalDegree ≤ D →
      ((((s n).filter fun e => (n,e) ∈ S ∧ eval (x (n,e)) P = 0).card) : ℝ) < c * (s n).card

/-- The coordinates of x, at a fixed endpoint, lie on algebraic sheets of dimension i. -/
def Sheet (a : E → A) (S : Set (ℕ × E)) (x : ℕ × E → T → ℝ) (i : ℕ) :=
  ∃ (D : ℕ) (t : ℕ × E → Fin i → ℝ) (P : ℕ → A → T → MvPolynomial (Option (Fin i)) ℝ),
    (∀ n v k, (P n v k).totalDegree ≤ D) ∧ ∀ j ∈ S, ∀ k,
      let u := P j.1 (a j.2) k
      let z := fun o => Option.elim o (x j k) (t j)
      eval z u = 0 ∧ eval z (pderiv none u) ≠ 0

end Erdos1083
