import Submission.LowerRooted

/-! The induction invariant for the anchored-subdivision construction. -/
open SimpleGraph Filter Asymptotics
namespace Erdos571.CK

open scoped Classical in
/-- `Exact a b` means some properly colored finite connected template has `a` interior vertices,
`b` edges, independent roots, and the upper estimate on every positive power. -/
def Exact (a b : ℕ) : Prop :=
  ∃ (R I : Type) (_ : Fintype R) (_ : Fintype I) (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool),
    Nonempty R ∧ T.Connected ∧ (∀ ⦃x y⦄, T.Adj x y → c x ≠ c y) ∧
    (∀ r r', ¬ T.Adj (.inl r) (.inl r')) ∧ Fintype.card I = a ∧ Fintype.card T.edgeSet = b ∧
    ∀ t : ℕ, 0 < t → (fun n : ℕ => (extremalNumber n (Rooted.power T (Fin t)) : ℝ))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b))

end Erdos571.CK
