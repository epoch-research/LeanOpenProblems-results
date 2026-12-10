import Submission.Trace

/-! Rank-independent definitions for charging gaps to adjacent link widths. -/
namespace Erdos1020.Blocks
open Finset Shift

/-- Strict lexicographic order on different sets of the same size (smallest difference first).
The explicit size test ensures `Earlier` need not be used across levels. -/
def Earlier {m : ℕ} (a b : Finset (Fin m)) : Prop :=
  a.card = b.card ∧ ∃ x ∈ a, x ∉ b ∧ ∀ y ∈ b, y ∉ a → x < y

/-- Two shifted adjacent layers arising by splitting off a last point. -/
structure Layers {m : ℕ} (r s : ℕ) (L C : Family m) : Prop where
  linkSize : Uniform L (r-1)
  coreSize : Uniform C r
  shiftL : IsShifted L
  shiftC : IsShifted C
  extend : ∀ a ∈ L, ∀ e : Finset (Fin m), a ⊆ e → e.card = r → e ∈ C
  block : ∀ a ∈ L, ∀ M : Family m, M ⊆ C → M.card = s →
    (M : Set (Finset (Fin m))).PairwiseDisjoint id → (∀ b ∈ M, Disjoint a b) → False

/-- The lex-first missing link `W`, with its complement partitioned into `s` core edges. -/
structure Packets {m : ℕ} (r s : ℕ) (L C B : Family m) (W : Finset (Fin m)) : Prop where
  defectSize : W.card = r-1
  missing : W ∉ L
  early : ∀ a, Earlier a W → a ∈ L
  old : B ⊆ C
  size : B.card = s
  apart : (B : Set (Finset (Fin m))).PairwiseDisjoint id
  avoid : ∀ b ∈ B, Disjoint W b
  cover : W ∪ B.biUnion id = univ

/-- Number of ordinary blocks met (ignoring `W`). -/
def width {m : ℕ} (B : Family m) (e : Finset (Fin m)) :=
  (B.filter fun b => ¬Disjoint b e).card

/-- Count of sets of width `j`. -/
def count {m : ℕ} (F B : Family m) (j : ℕ) := (F.filter fun e => width B e = j).card

/-- Missing core edges. -/
def gaps {m : ℕ} (r : ℕ) (C : Family m) := Trace.layer m r \ C

/-- An adjacent-width comparison on a single `j`-block state of rank `r`.
`a,b,d` are nonnegative integer coefficients to avoid any division. -/
def Row (r j a b d : ℕ) : Prop :=
  let m := r*j + (r-1)
  ∀ (L C B : Family m) (W : Finset (Fin m)), Layers r j L C → Packets r j L C B W →
    a*count L B j + b*count L B (j-1) ≤ d*count (gaps r C) B j

end Erdos1020.Blocks
