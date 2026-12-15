import Submission.PlaneDef
import Submission.WingDef

namespace EP713
noncomputable section
variable {V X : Type} {G : SimpleGraph V} {k : ℕ}

abbrev Key (k : ℕ) := Letter × Fin k
abbrev Deal (k : ℕ) (V : Type) := Five (Codes k V)

def keyVal (s : Deal k V) (d : Key k) : V := fiveGet s d.1.1 d.1.2 d.2

/-- A choice of centers in general position for the chart p. -/
structure Safe (p : Chart G X) (s : Deal k V) : Prop where
  inj : Function.Injective (keyVal s)
  car : ∀ d, keyVal s d ≠ p.L ∧ keyVal s d ≠ p.M
  lf : ∀ d x, keyVal s d ≠ p.f x
  rg : ∀ d x, keyVal s d ≠ p.g x
  lt : ∀ d e, d ≠ e → ∀ x, keyVal s d ≠ p.t (keyVal s e) x

variable [NeZero k]

def showAt (p : Chart G X) (s : Deal k V) (x : X) (z : Pos (6*k)) : X :=
  visit (run p.F) s z x

def Allowed (p : Chart G X) (s : Deal k V) (x : X) : Prop :=
  ∀ d z, p.ok (keyVal s d) (showAt p s x z)

/-- A generic sample, unless the two entire wings agree at the endpoint. -/
structure Sound (p : Chart G X) (s : Deal k V) (x : X) : Prop where
  safe : Safe p s
  ok : Allowed p s x
  apart : ∀ z w : Pos (6*k), z ≠ w → ¬ (Terminal z ∧ Terminal w) →
    showAt p s x z ≠ showAt p s x w

end
end EP713
