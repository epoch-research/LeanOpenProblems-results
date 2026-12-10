import Submission.EGCost
import Submission.EGOracles
import Submission.EGPeaks

/-! # Round sequences at integer scales, and the one-stage cost bound -/
namespace Erdos184.EG
open scoped Classical
variable {V : Type*}

/-- Density scale (`m ≤ n * param^10000`) of the `i`th weak remainder. -/
def param (t i : ℕ) := 2 ^ (down^[i] t)

/-- Finite prefix of consecutive extractions. Entries past the end are unused. -/
structure Run (E : Edges V) (S : Finset V) (t R : ℕ) where
  residual : ℕ → Edges V
  banks : ℕ → List (Bank V)
  initial : residual 0 = E
  nextRound : ∀ i < R, ∃ q : Round (residual i) S (param t i),
    q.banks = banks i ∧ q.weak = residual (i+1)

/-- Alternatives at the end of a stage: a terminal packing, or a cheaper problem with a
  strictly smaller exponent. Error times `2^p` is controlled, for the next exponent `p`. -/
def StageBound (V : Type*) (A : ℕ) : Prop :=
  ∀ (t : ℕ) (S : Finset V) (E : Edges V), Loopless E → Supported E S →
    E.card ≤ S.card * (2^t)^10000 →
    cost E ≤ A*S.card ∨
      ∃ (p : ℕ) (S' : Finset V) (F : Edges V) (z : ℕ),
        p < t ∧ Loopless F ∧ Supported F S' ∧ S'.card ≤ S.card ∧
        F.card ≤ S'.card * (2^p)^10000 ∧ z * 2^p ≤ A*S.card ∧
        cost E ≤ cost F + A*(S.card - S'.card) + z

end Erdos184.EG
