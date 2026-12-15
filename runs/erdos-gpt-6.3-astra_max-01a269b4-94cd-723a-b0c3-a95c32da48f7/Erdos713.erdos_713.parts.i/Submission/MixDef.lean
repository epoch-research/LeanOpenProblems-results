import Submission.Round
import Submission.Pattern

/-!
# Permutation language for a near plane

Both carriers use an index set X. The projections are tagged by their
centers, and extended to permutations on indices. Mixing means a bound on
the joint law of the random input point and the random output point. All
permutation products in Lean act from the left.
-/

namespace EP713
open Finset
open scoped Classical BigOperators
noncomputable section

variable {X I C : Type}

/-- One-point mixing. -/
def Mix [Fintype X] [Fintype I] (H : I → Equiv.Perm X) (δ : ℝ) : Prop :=
  ∀ f : X → X → ℝ, (∀ x y, 0 ≤ f x y) → (∀ x y, f x y ≤ 1) →
    (𝔼 i, 𝔼 x, f x (H i x)) ≤ (𝔼 x, 𝔼 y, f x y) + δ

/-- Two-point mixing. -/
def Mix2 [Fintype X] [Fintype I] (H : I → Equiv.Perm X) (δ : ℝ) : Prop :=
  ∀ f : X → X → X → X → ℝ, (∀ x y a b, 0 ≤ f x y a b) → (∀ x y a b, f x y a b ≤ 1) →
    (𝔼 i, 𝔼 x, 𝔼 y, f x y (H i x) (H i y)) ≤ (𝔼 x, 𝔼 y, 𝔼 a, 𝔼 b, f x y a b) + δ

/-- Three middle blocks, shared between the two wings. -/
abbrev Three (I : Type) := I × I × I
abbrev Five (I : Type) := I × Three I × I

def midPerm (H : I → Equiv.Perm X) (t : Three I) := H t.2.2 * H t.2.1 * H t.1

def outside (w : Bool) (s : Five I) : I := if w then s.2.2 else s.1

def wingPerm (H : I → Equiv.Perm X) (w : Bool) (s : Five I) :=
  H (outside w s) * midPerm H s.2.1 * H (outside w s)

/-- Mean disagreement between the two outputs. -/
def diff [Fintype X] [Fintype I] (H : I → Equiv.Perm X) : ℝ :=
  𝔼 s : Five I, hd (wingPerm H false s) (wingPerm H true s)

/-- The positive positions of each wing, and their common start. -/
abbrev Pos (n : ℕ) := Option (Bool × Fin 5 × Fin n)

def fiveGet (s : Five I) (i : Fin 5) : I :=
  match i.val with
  | 0 => s.1
  | 1 => s.2.1.1
  | 2 => s.2.1.2.1
  | 3 => s.2.1.2.2
  | _ => s.2.2

def slot (w : Bool) (i : Fin 5) : Fin 5 :=
  if i = 0 ∨ i = 4 then (if w then 4 else 0) else i

/-- The product of all blocks strictly before position i of wing w. -/
def before (H : I → Equiv.Perm X) (s : Five I) (w : Bool) (i : Fin 5) : Equiv.Perm X :=
  match i.val with
  | 0 => 1
  | 1 => H (outside w s)
  | 2 => H s.2.1.1 * H (outside w s)
  | 3 => H s.2.1.2.1 * H s.2.1.1 * H (outside w s)
  | _ => midPerm H s.2.1 * H (outside w s)

/-- Read up to and including the step indexed by z, where P j is the prefix
of length j of a smaller block, and n is its full length. -/
def visit {n : ℕ} (P : ℕ → I → Equiv.Perm X) (s : Five I) (z : Pos n) : Equiv.Perm X :=
  match z with
  | none => 1
  | some (w,i,j) => P (j.val+1) (fiveGet s (slot w i)) * before (P n) s w i

def Terminal {n : ℕ} (z : Pos n) : Prop :=
  ∃ (w : Bool) (i : Fin n), i.val + 1 = n ∧ z = some (w, 4, i)

/-- Indexing the centers of P,Q,R in one block. -/
abbrev Codes (k : ℕ) (C : Type) := Fin 3 → Fin k → C

/-- Read a center in the six-letter block. Inverse letters are read backwards. -/
def readCenter {k : ℕ} [NeZero k] (a : Codes k C) (p : ℕ) : C :=
  a ⟨p / k % 3, Nat.mod_lt _ (by decide)⟩
    (if p / k % 2 = 0 then ⟨p % k, Nat.mod_lt _ (NeZero.pos k)⟩ else
       ⟨k-1-p%k, by have := NeZero.pos k; omega⟩)

def project (F : C → Equiv.Perm X) (p : ℕ) (c : C) : Equiv.Perm X :=
  if p % 2 = 0 then F c else (F c)⁻¹

/-- Alternating product of the projections for one block, up to length n. -/
def run {k : ℕ} [NeZero k] (F : C → Equiv.Perm X) : ℕ → Codes k C → Equiv.Perm X
  | 0, _ => 1
  | n+1, a => project F n (readCenter a n) * run F n a

end
end EP713
