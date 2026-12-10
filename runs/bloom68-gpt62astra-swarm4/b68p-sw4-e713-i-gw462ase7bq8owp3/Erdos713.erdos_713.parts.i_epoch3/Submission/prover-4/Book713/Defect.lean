import Submission.Book713.Counts

set_option autoImplicit true
set_option relaxedAutoImplicit true
/-! Common finite tolerances for book coverage and stability. -/
namespace Book713
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def defect (J : ℕ) (d : ℝ) : ℝ :=
  ((covered G).card:ℝ) - (2*d*(dartCount G:ℝ) - d^2*(Fintype.card V:ℝ))/5
    + (40*((J:ℝ)+1)+10)*(dartCount G:ℝ) + 2*d*(dartCount G:ℝ)/(J:ℝ)

def FiniteControl (J : ℕ) (d : ℝ) : Prop :=
  0 ≤ defect G J d ∧
  (∑ y, ((G.degree y : ℝ) - d)^2) ≤ 1000000*defect G J d ∧
  ((disagree G J).card:ℝ) ≤ 1000000*defect G J d
end Book713
