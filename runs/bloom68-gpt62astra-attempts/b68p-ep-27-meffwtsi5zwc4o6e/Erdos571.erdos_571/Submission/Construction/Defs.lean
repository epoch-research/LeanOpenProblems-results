import Submission.Upper.Goals
import Submission.Lower.Base
/-! # Rooted templates for iterating the exponent transfer -/
namespace TuranLift
open SimpleGraph Fintype Function
abbrev Template (R A E : Type) := Pattern (R ⊕ A) E

def onPetal {R A : Type} {L : ℕ} (j : Fin L) : R ⊕ A → R ⊕ (Fin L × A) :=
  Sum.elim Sum.inl (fun a => Sum.inr (j,a))
def forget {R A : Type} {L : ℕ} : R ⊕ (Fin L × A) → R ⊕ A :=
  Sum.elim Sum.inl (fun p => Sum.inr p.2)

def flower {R A E : Type} (T : Template R A E) (L : ℕ) : Pattern (R ⊕ (Fin L × A)) (Fin L × E) where
  lo je := onPetal je.1 (T.lo je.2)
  hi je := onPetal je.1 (T.hi je.2)
  side w := T.side (forget w)

structure Fit {R A E : Type} [Fintype A] [Fintype E] (T : Template R A E) : Prop where
  root : Nonempty R
  free : Nonempty A
  edge : Nonempty E
  counts : Fintype.card A ≤ Fintype.card E
  simple : T.Simple
  proper : T.Proper
  live : ∀ e, (∃ a, T.lo e = .inr a) ∨ (∃ a,T.hi e = .inr a)
  colors : Surjective (fun a => T.side (.inr a))
  conn : ∀ c : R ⊕ A → Bool, (∀ e, c (T.lo e) = c (T.hi e)) → ∀ v w, c v = c w

def StepTemplate : Prop := ∀ {R A E : Type} [Fintype R] [Fintype A] [Fintype E] (T : Template R A E),
  Fit T → ∀ h : ℕ, ∃ (R' A' E' : Type) (_ : Fintype R') (_ : Fintype A') (_ : Fintype E') (T' : Template R' A' E'),
    Fit T' ∧ Fintype.card A' = Fintype.card A + h*Fintype.card E ∧
      Fintype.card E' = Fintype.card A + (h+1)*Fintype.card E ∧
      ∀ L : ℕ, (flower T' L).graph ⊑ (flower T L).expanded h

def Realises (β : ℚ) := ∃ (R A E : Type) (_ : Fintype R) (_ : Fintype A) (_ : Fintype E) (T : Template R A E),
  Fit T ∧ β = 1 - (Fintype.card A : ℚ) / (Fintype.card E : ℚ) ∧
    ∀ L : ℕ, 0 < L → Upper (flower T L).graph (β:ℝ)

end TuranLift
