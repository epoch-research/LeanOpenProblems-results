import Submission.RunRows

/-! The disjoint union of all original submasks in all rows. Every edge stays
in its row even when different rows have unrelated label types. -/
noncomputable section
open scoped Classical
namespace Erdos104.RunSidon
open Finset RunExits
variable {T : Type*} {E A B C : T → Type*} (R : ∀ t, Row (E t) (A t) (B t) (C t))
abbrev Node := (t : T) × {M : Finset (E t) // M ⊆ (R t).root}
inductive Child : Node R → Node R → Prop where
  | mk {t : T} {M U : {M : Finset (E t) // M ⊆ (R t).root}} (h : (R t).cut M U) :
      Child ⟨t,M⟩ ⟨t,U⟩

def diagram (hs : ∀ t, (R t).Strict) : Diagram (Node R) where
  p x := (R x.1).prof x.2
  child := Child R
  inside := by intro x y e; cases e with | @mk t M U h => exact actual_inside (hs t M.2 h).le _ _ _
  strict := by intro x y e; cases e with | @mk t M U h => exact card_lt_card (hs t M.2 h)

end Erdos104.RunSidon
