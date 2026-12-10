import Submission.R970.GraphSlope15

/-! # Raw site-cylinder observables on rational prime graphs
A coefficient can demand several sites on the same prime, so this family is
closed under products without pretending that distinct sites are independent. -/
noncomputable section
namespace Erdos970.GraphPoly
open Finset Erdos970.GraphSlope
open scoped Erdos970.GraphSlope

abbrev Sites := Nat.Primes → Finset ℤ

/-- Every request is for the local bin supplied by the word. -/
def requests (S : Finset Nat.Primes) (J : Sites) (w : Word S) : Prop :=
  ∀ p : S, ∀ j ∈ J p.val, (j : ZMod (p:ℕ)) = w p

open scoped Classical in
def atom (S : Finset Nat.Primes) (J : Sites) (w : Word S) : ℝ :=
  if requests S J w then 1 else 0

structure Raw (S : Finset Nat.Primes) where
  idx : Type
  [finiteIdx : Fintype idx]
  coeff : idx → ℝ
  loc : idx → Sites

attribute [instance] Raw.finiteIdx

def Raw.eval {S : Finset Nat.Primes} (F : Raw S) (w : Word S) : ℝ :=
  ∑ i : F.idx, F.coeff i * atom S (F.loc i) w

def Raw.cost {S : Finset Nat.Primes} (F : Raw S) : ℝ := ∑ i : F.idx, |F.coeff i|

theorem Raw.cost_nonneg {S : Finset Nat.Primes} (F : Raw S) : 0 ≤ F.cost := by
  unfold Raw.cost; positivity

/-- Expectation over one complete CRT word period. -/
def mean (S : Finset Nat.Primes) (f : Word S → ℝ) : ℝ := (∑ z : Word S, f z) / (period S : ℝ)

theorem card_word (S : Finset Nat.Primes) : Fintype.card (Word S) = period S := by
  rw [← Fintype.card_congr (crt S).toEquiv]; exact ZMod.card _

def synWord (S : Finset Nat.Primes) (a b k h : ℤ) (c : Labels) : Word S :=
  fun p => siteBin (p:ℕ) b (rhs (p:ℕ) a b k (c p.val) h) k

def modelWord (S : Finset Nat.Primes) (a b k : ℤ) (c : Labels) (z : Word S) : Word S :=
  fun p => siteBin (p:ℕ) b (common (p:ℕ) a b (c p.val) (z p)) k

def conditionalMean {S : Finset Nat.Primes} (F : Raw S) (a b k : ℤ) (c : Labels) : ℝ :=
  mean S (fun z => F.eval (modelWord S a b k c z))

/-- Real bin on a true prime slope `P` of the rational graph `a/b`. Kept
separate from `synWord`, which also assigns values on singular composite slopes. -/
def primeWord (S : Finset Nat.Primes) (a b : ℤ) (P : ℕ) (c : Labels) : Word S :=
  fun p => (c p.val - (graphX a b P : ZMod (p:ℕ))) / (P : ZMod (p:ℕ))

end Erdos970.GraphPoly
