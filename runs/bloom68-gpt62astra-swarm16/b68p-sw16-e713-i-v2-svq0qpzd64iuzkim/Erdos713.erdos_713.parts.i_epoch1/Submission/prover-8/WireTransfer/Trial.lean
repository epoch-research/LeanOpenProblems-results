import Submission.WireTransfer.Projection

/-! Labelled samples for the six secants and the terminal projected line. -/
namespace Erdos713.WT

variable {P : Type*} [Fintype P] {q : ℕ}

namespace Plane

variable (G : Plane P q)

/-- Labels are sampled in the order `(frame,r,U,V)`. -/
abbrev Trial := Frame G.I × P × P × P

abbrev Trial.F (a : G.Trial) := a.1
abbrev Trial.r (a : G.Trial) := a.2.1
abbrev Trial.U (a : G.Trial) := a.2.2.1
abbrev Trial.V (a : G.Trial) := a.2.2.2
abbrev Trial.X (a : G.Trial) := a.1.pt 4
abbrev Trial.Y (a : G.Trial) := a.1.pt 5
abbrev Trial.Z (a : G.Trial) := a.1.pt 6
abbrev Trial.g (a : G.Trial) := a.1.ln 6
noncomputable def Trial.h (a : G.Trial) := G.projJoin a.2.2.1 (a.1.pt 6)
noncomputable def Trial.tip (a : G.Trial) := G.projMeet (a.1.ln 6) (Trial.h G a)

/-- For this count it is enough that the two joins constituting the key are
*actual* incidences; `U ∉ g` and `U ≠ Z` are used for reading the terminal input. -/
def UZDefined (a : G.Trial) : Prop :=
  G.I (Trial.U G a) (Trial.h G a) ∧ G.I (Trial.Z G a) (Trial.h G a)

def TipDefined (a : G.Trial) : Prop :=
  G.I (Trial.tip G a) (Trial.g G a) ∧ G.I (Trial.tip G a) (Trial.h G a)

/-- Key used for the terminal second moment, omitting the `Z` label. In particular
`g=XY` is recoverable. Once `U` is off `g` and `tip` is defined, `h=U tip`. -/
abbrev TKey (P : Type*) := P × P × P × P × P × P
noncomputable def trialKey (a : G.Trial) : TKey P :=
  (Trial.X G a, Trial.Y G a, Trial.h G a, Trial.r G a, Trial.U G a, Trial.V G a)

/-- Counts all ordered missing joins (including a diagonal with no incident
object). `WireNearTrim` provides bounds for precisely this version. -/
noncomputable abbrev missingPairs (R : P → P → Prop) := Nat.card {ab : P × P // ¬∃ l, R ab.1 l ∧ R ab.2 l}

end Plane
end Erdos713.WT
