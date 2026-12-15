import Mathlib

/-!
A two-choice directed graph, opened at its distinguished vertex. The two
terminal heads become, respectively, a return to the root and an escape.
-/

namespace ErdosRotor

inductive Head (k : ℕ)
  | inner : Fin k → Head k
  | win : Head k
  | lose : Head k
  deriving DecidableEq

structure Graph (k : ℕ) where
  root : Fin k
  root_zero : root.val = 0
  edge : Fin k → Bool → Head k
  forward : ∀ i b j, edge i b = .inner j → i.val < j.val
  next : ∀ i j : Fin k, j.val = i.val + 1 →
    ∃ b : Bool, edge i b = .inner j ∧ edge i (!b) ≠ .inner j
  last : ∀ i : Fin k, i.val + 1 = k → edge i true = .win ∧ edge i false = .lose

abbrev Config (k : ℕ) := Fin k → Bool

def bits {k : ℕ} {R : Type*} [AddCommMonoid R] (a : Fin k → R) (x : Config k) : R :=
  ∑ i, if x i then a i else 0

def charge {k : ℕ} (x : Config k) : ℤ := bits (fun _ => 1) x

def sign (b : Bool) : ℤ := if b then 1 else -1

def headValue {k : ℕ} {R : Type*} [Zero R] (w : R) (D : Fin k → R) : Head k → R
  | .inner j => D j
  | .win => w
  | .lose => 0

namespace Graph

variable {k : ℕ}

def closed (G : Graph k) : Head k → Option (Fin k)
  | .inner j => some j
  | .win => some G.root
  | .lose => none

def follows (G : Graph k) (x : Config k) (i j : Fin k) : Prop :=
  G.closed (G.edge i (x i)) = some j

/-- There is no nonempty set closed under the selected successors. -/
def acyclic (G : Graph k) (x : Config k) : Prop :=
  ∀ U : Finset (Fin k), U.Nonempty →
    (∀ i ∈ U, ∃ j ∈ U, G.follows x i j) → False

def modulus (G : Graph k) (D : Fin k → ℤ) : ℤ := (2 : ℤ)^k - D G.root

def coefficient (G : Graph k) (D : Fin k → ℤ) (i : Fin k) : ℤ :=
  headValue ((2 : ℤ)^k) D (G.edge i true) - D i

def harmonic (G : Graph k) (D : Fin k → ℤ) : Prop :=
  ∀ i, 2 * D i = headValue ((2 : ℤ)^k) D (G.edge i true) +
    headValue ((2 : ℤ)^k) D (G.edge i false)

def graded (G : Graph k) (g : ℕ) (h : Fin k → ℤ) : Prop :=
  h G.root = 0 ∧ ∀ i b, match G.edge i b with
    | .inner j => h j = h i + sign b
    | .win => (g : ℤ) = h i + sign b
    | .lose => True

end Graph

/-- The collision certificate needed to combine blocks. -/
structure Block (g : ℕ) where
  k : ℕ
  q : ℕ
  a : Fin k → ℤ
  positive : 0 < q
  odd : Odd q
  coefficient_bound : ∀ i, |a i| < (q : ℤ)
  compression : 4 * q ≤ 3 * 2^k
  fiber : ∀ x y : Config k, (q : ℤ) ∣ bits a x - bits a y →
    ∃ t : ℤ, bits a x - bits a y = t * q ∧ charge x - charge y = t * g ∧
      (t = 0 → x = y)

end ErdosRotor
