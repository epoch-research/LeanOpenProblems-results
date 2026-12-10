import FormalConjecturesUtil

/-! # Canonical global mixed-radix candidate set and selector keys -/

namespace Erdos66.Stream

open Finset

/-- Raw positions of blocks, deterministic masks on the active band, and local
colors for the subsequent Bernoulli selector. -/
structure Configuration where
  B : ℕ → ℕ
  S : ℕ → Finset ℕ
  color : ℕ → ℕ → ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ

/-- The place value of physical digit `j`. -/
def place (B : ℕ → ℕ) (j : ℕ) : ℕ := ∏ i ∈ range j, B i

def atDigit (B : ℕ → ℕ) (x j : ℕ) : ℕ := (x / place B j) % B j

/-- A key includes the stage, both raw parts, and the colors of the active digits. -/
@[ext] structure Key where
  stage : ℕ
  low : ℕ
  high : ℕ
  hues : List ℕ
  deriving DecidableEq

def Configuration.cell (C : Configuration) (i : ℕ) : Finset ℕ := Ico (place C.B i) (place C.B (i+1))

def Configuration.accept (C : Configuration) (i x : ℕ) : Prop :=
  x ∈ C.cell i ∧ ∀ j ∈ Ico (C.lo i) (C.hi i), atDigit C.B x j ∈ C.S j

def Configuration.key (C : Configuration) (i x : ℕ) : Key where
  stage := i
  low := x % place C.B (C.lo i)
  high := x / place C.B (C.hi i)
  hues := (List.range (C.hi i - C.lo i)).map fun a =>
    C.color (C.lo i+a) (atDigit C.B x (C.lo i+a))

/-- Ordered representations (first summand in stage `i`, second in stage `j`). -/
noncomputable def Configuration.rawPairs (C : Configuration) (i j n : ℕ) : Finset (ℕ × ℕ) := by
  classical exact (antidiagonal n).filter fun z => C.accept i z.1 ∧ C.accept j z.2

theorem Configuration.mem_rawPairs {C : Configuration} {i j n : ℕ} {z : ℕ × ℕ} :
    z ∈ C.rawPairs i j n ↔ z.1+z.2=n ∧ C.accept i z.1 ∧ C.accept j z.2 := by
  classical simp [Configuration.rawPairs]

def Configuration.pairKey (C : Configuration) (i j : ℕ) (z : ℕ × ℕ) : Key × Key :=
  (C.key i z.1, C.key j z.2)

/-- Distinct ordered pairs of keys, ignoring multiplicities. -/
noncomputable def Configuration.edges (C : Configuration) (i j n : ℕ) : Finset (Key × Key) :=
  (C.rawPairs i j n).image (C.pairKey i j)

/-- Probability model's set for a collection `W` of selected keys. -/
def Configuration.toSet (C : Configuration) (W : Finset Key) : Set ℕ :=
  {x | ∃ i, C.accept i x ∧ C.key i x ∈ W}

end Erdos66.Stream
