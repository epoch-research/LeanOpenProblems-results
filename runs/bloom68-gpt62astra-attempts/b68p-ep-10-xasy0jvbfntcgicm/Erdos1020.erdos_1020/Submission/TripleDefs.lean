import Submission.Trace

/-! Auxiliary definitions for a local width count on triple systems. -/
namespace Erdos1020.Triples
open Finset Erdos1020.Shift

/-- Lexicographic precedence on unordered pairs, via their increasing listings. -/
def Earlier {m : ℕ} (a b : Finset (Fin m)) : Prop :=
  ∃ i j u v : Fin m, i < j ∧ u < v ∧ a = {i,j} ∧ b = {u,v} ∧ (i < u ∨ i = u ∧ j < v)

/-- A pair layer and a triple layer. A pair cannot be completed by `s` disjoint
triples; each separate extension of that pair is, however, in the triple layer. -/
structure Layers {m : ℕ} (L C : Family m) (s : ℕ) : Prop where
  pairs : Uniform L 2
  triples : Uniform C 3
  shiftL : IsShifted L
  shiftC : IsShifted C
  extend : ∀ a ∈ L, ∀ e : Finset (Fin m), a ⊆ e → e.card = 3 → e ∈ C
  block : ∀ a ∈ L, ∀ M : Family m, M ⊆ C → M.card = s →
    (M : Set (Finset (Fin m))).PairwiseDisjoint id → (∀ b ∈ M, Disjoint a b) → False

/-- The first unavailable pair and a partition of its complement into good triples. -/
structure Packets {m : ℕ} (L C B : Family m) (W : Finset (Fin m)) (s : ℕ) : Prop where
  pair : W.card = 2
  missing : W ∉ L
  early : ∀ a, Earlier a W → a ∈ L
  old : B ⊆ C
  size : B.card = s
  apart : (B : Set (Finset (Fin m))).PairwiseDisjoint id
  avoid : ∀ b ∈ B, Disjoint W b
  cover : W ∪ B.biUnion id = univ

/-- Number of distinguished blocks met by `e`. -/
def width {m : ℕ} (B : Family m) (e : Finset (Fin m)) :=
  (B.filter fun b => ¬ Disjoint b e).card

/-- Subfamily of width `i` in `F`. -/
def atWidth {m : ℕ} (F B : Family m) (i : ℕ) := F.filter fun e => width B e = i

/-- Missing triples, on the same ground set. -/
def gaps {m : ℕ} (C : Family m) : Family m := Trace.layer m 3 \ C

/-- Four comparisons for a packet restriction to three blocks. -/
def LocalOK {m : ℕ} (L C B : Family m) : Prop :=
  let p := (atWidth L B 1).card
  let h := (atWidth L B 2).card
  let a := (atWidth (gaps C) B 1).card
  let b := (atWidth (gaps C) B 2).card
  let c := (atWidth (gaps C) B 3).card
  224*(p+h) ≤ 108*(a+b+c) ∧ 120*p+232*h ≤ 30*a+84*b+192*c ∧
    16*p+76*h ≤ 15*b+99*c ∧ 8*h ≤ 15*c

end Erdos1020.Triples
