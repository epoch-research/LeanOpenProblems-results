import Submission.Core
/-! Connectivity for constructing labeled patterns. -/
namespace TurEx

def Pat.Linked (P : Pat) : Prop := ∀ u v : P.V,
  Relation.EqvGen (fun x y ↦ ∃ e, x = P.left e ∧ y = P.right e) u v

def Seed.Nice (T : Seed) : Prop := T.toPat.Linked ∧ Nonempty T.R ∧
  ∀ b : Bool, ∃ u : T.U, T.side u = b
end TurEx
