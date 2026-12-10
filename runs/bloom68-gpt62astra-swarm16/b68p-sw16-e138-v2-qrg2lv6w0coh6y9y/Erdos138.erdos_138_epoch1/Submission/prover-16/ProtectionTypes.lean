import Mathlib

/-! # Finite layouts for the per-label tables -/
namespace Erdos138.Protection

/-- `A` indexes progressions, `Z` labels digit hashes, and the tagged pair of keys indexes the two sparse tables. -/
structure Layout (A Z : Type) (k : ℕ) where
  HKey : Z → Type
  JKey : Z → Type
  lab : A → Fin k → Z
  hk : (a : A) → (t : Fin k) → HKey (lab a t)
  jk : (a : A) → (t : Fin k) → JKey (lab a t)

namespace Layout
variable {A Z : Type} {k : ℕ} (X : Layout A Z k)
abbrev HT (L : ℕ) (z : Z) := X.HKey z → Fin L
abbrev JT (L : ℕ) (z : Z) := X.JKey z → Fin L
abbrev Row (L M : ℕ) (z : Z) := X.HT L z × X.JT M z

def htag (a : A) (t : Fin k) : Σ z, X.HKey z := ⟨X.lab a t, X.hk a t⟩
def jtag (a : A) (t : Fin k) : Σ z, X.JKey z := ⟨X.lab a t, X.jk a t⟩
def visited [DecidableEq Z] (a : A) : Finset Z := Finset.univ.image (X.lab a)

def bit {L : ℕ} (u : Fin L) : Bool := decide (u.val = 0)

def stage {L : ℕ} (base : Z → Bool) (h : ∀ z, X.HT L z) (a : A) (t : Fin k) : Bool :=
  xor (base (X.lab a t)) (bit (h (X.lab a t) (X.hk a t)))

def col {L M : ℕ} (base : Z → Bool) (w : ∀ z, X.Row L M z) (a : A) (t : Fin k) : Bool :=
  xor (X.stage base (fun z => (w z).1) a t) (bit ((w (X.lab a t)).2 (X.jk a t)))
end Layout

/-- No single table entry is used more than twice by witnesses. -/
def SmallFibers {ι β : Type} (s : Finset ι) (key : ι → β) : Prop :=
  ∀ v, ∀ (p : DecidablePred fun i => key i = v), (@Finset.filter _ _ p s).card ≤ 2

variable {A Z : Type} {k L M : ℕ}
/-- Deterministic sufficient alternatives on one progression. -/
inductive Protected (X : Layout A Z k) [DecidableEq Z] (base : Z → Bool)
    (GoodH : (z : Z) → X.HT L z → Prop) (GoodJ : (z : Z) → X.Row L M z → Prop) (a : A) : Prop
| longRow (long : ∀ w : ∀ z, X.Row L M z,
    (∀ z ∈ X.visited a, GoodH z (w z).1 ∧ GoodJ z (w z)) → ∀ b : Bool,
    ¬∀ t, X.col base w a t = b) : Protected X base GoodH GoodJ a
| baseline (sites : ∀ b : Bool, ∃ S : Finset (Fin k),
    (k : ℝ)/40 ≤ S.card ∧ (∀ t ∈ S, base (X.lab a t) ≠ b) ∧
    SmallFibers S (X.htag a) ∧ SmallFibers S (X.jtag a)) : Protected X base GoodH GoodJ a
| afterH (sites : ∀ h : ∀ z, X.HT L z, (∀ z ∈ X.visited a, GoodH z (h z)) → ∀ b : Bool,
    ∃ S : Finset (Fin k), (k : ℝ)/(20*(L:ℝ)) ≤ S.card ∧
    (∀ t ∈ S, X.stage base h a t ≠ b) ∧ SmallFibers S (X.jtag a)) : Protected X base GoodH GoodJ a

end Erdos138.Protection
