import Submission.Hierarchy
import Submission.Lift

/-! Interfaces for the two nested pieces in the dense reduction. -/
namespace EG
noncomputable section
open Finset Hierarchy
variable {V : Type*} [DecidableEq V]

/-- A large enough collection of private vertex buckets with universally liftable cycles. -/
structure Compressed {E : Edges V} {S : Finset V} {L : ℝ} (w : Cluster E S L)
    (pool : Edges V) where
  buckets : Finset (Finset V)
  cost : ℕ
  cheap : cost ≤ w.C.card
  sub : ∀ Q ∈ buckets, Q ⊆ w.C
  reduction : Lift.Reduction E S w.C w.Y buckets pool cost
  saving : ((S.image (Lift.collapse buckets)).card : ℝ) ≤ S.card - eta * w.C.card / 2

/-- A dense reduction pays only for the decrease in graph order. -/
def DenseSplit (E : Edges V) (S : Finset V) (K : ℝ) : Prop :=
  ∃ (E' : Edges V) (S' : Finset V), On E' S' ∧ S'.card < S.card ∧
    ∀ k : ℝ, Parts E' k → Parts E (k + K * ((S.card : ℝ) - S'.card))

end
end EG
