import Submission.E1Defs

/-! # The signed row indexed by binary blocks -/
namespace SumDistinctCycle
open Finset

/-- Position of a bit, given by its block and its index in that block. -/
abbrev Pos := Sigma fun _ : ℕ => ℕ

def positions {M : ℕ} (p : Params M) : Finset Pos :=
  (range (p.m+1)).sigma (fun j => range (p.L j))

@[simp] theorem mem_positions {M : ℕ} (p : Params M) (j i : ℕ) :
    (⟨j,i⟩ : Pos) ∈ positions p ↔ j ≤ p.m ∧ i < p.L j := by
  simp [positions, Nat.lt_succ_iff]

@[simp] theorem card_positions {M : ℕ} (p : Params M) :
    (positions p).card = ∑ j ∈ range (p.m+1), p.L j := by
  simp [positions, card_sigma]

def weight {M : ℕ} (p : Params M) (u : Pos) : ℤ :=
  if u.1 < p.m then (scale p.R u.1 : ℤ)*2^u.2 - (scale p.R (u.1+1) : ℤ)*digit M u.2
  else (scale p.R u.1 : ℤ)*2^u.2 + ((M:ℤ)-1)*digit M u.2

end SumDistinctCycle
