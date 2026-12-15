import Mathlib

/-!
# The projection pattern

There are two carriers L,M. A letter is a sequence of k projections, determined
by k centers. Each letter is applied four times, in either direction.

Read products from left to right. The smaller word is U = P Q⁻¹ R P⁻¹ Q R⁻¹.
The two wings, starting at the same point, are A B C D A and E B C D E
where A,...,E are separate instances of U. `Joint` indexes the start and the
positions just after whole letters, not positions inside a letter.
-/

namespace EP713

abbrev Letter := Fin 5 × Fin 3
abbrev Occ := Bool × Bool
abbrev Joint := Option (Bool × Fin 5 × Fin 6)

-- The two locations of a given smaller word in the two wings.
def location (a : Fin 5) (i : Bool) : Bool × Fin 5 :=
  if a = 0 then (false, if i then 4 else 0) else
  if a = 4 then (true, if i then 4 else 0) else (i, a)

-- The two locations of a letter in the smaller word.
def offset (b : Fin 3) (i : Bool) : Fin 6 :=
  if i then ⟨b.val + 3, by omega⟩ else ⟨b.val, by omega⟩

def prior (w : Bool) (i : Fin 5) (j : Fin 6) : Joint :=
  if j ≠ 0 then some (w, i, j - 1) else
  if i ≠ 0 then some (w, i - 1, 5) else none

/-- `port s false o` is the source joint for occurrence o of s, in the
forward sense of s even when that occurrence is traversed backwards. -/
def port (s : Letter) (b : Bool) (o : Occ) : Joint :=
  let z := location s.1 o.1
  let j := offset s.2 o.2
  if b = decide (j.val % 2 = 1) then prior z.1 z.2 j else some (z.1, z.2, j)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem port_injective (s : Letter) : Function.Injective (fun z : Bool × Occ => port s z.1 z.2) := by
  have h : ∀ s : Letter, ∀ i j : Bool × Occ, port s i.1 i.2 = port s j.1 j.2 → i = j :=
    by decide +kernel
  exact fun _ _ => h s _ _

variable {V : Type}

def carrier (L M : V) (i : ℕ) := if i % 2 = 0 then L else M

/-- Data of four simultaneous paths. Only the prescribed finite initial
segments of these functions are used. -/
structure Tile (V : Type) where
  p : ℕ → Occ → V
  t : ℕ → Occ → V
  c : ℕ → V

namespace Tile

def Inner (a : Tile V) (k : ℕ) (x : V) : Prop :=
  (∃ i, i < k ∧ a.c i = x) ∨
  (∃ i o, i < k ∧ a.t i o = x) ∨
  (∃ i o, 0 < i ∧ i < k ∧ a.p i o = x)

/-- The four paths are mutually disjoint, except for their shared list
of centers. They also avoid the two carrier vertices. -/
structure Valid (a : Tile V) (G : SimpleGraph V) (L M : V) (k : ℕ) : Prop where
  on_car : ∀ i, i ≤ k → ∀ o, G.Adj (carrier L M i) (a.p i o)
  left : ∀ i, i < k → ∀ o, G.Adj (a.t i o) (a.p i o)
  right : ∀ i, i < k → ∀ o, G.Adj (a.t i o) (a.p (i+1) o)
  center : ∀ i, i < k → ∀ o, G.Adj (a.t i o) (a.c i)
  pp : ∀ i j, i ≤ k → j ≤ k → ∀ o r, a.p i o = a.p j r → i = j ∧ o = r
  tt : ∀ i j, i < k → j < k → ∀ o r, a.t i o = a.t j r → i = j ∧ o = r
  cc : ∀ i j, i < k → j < k → a.c i = a.c j → i = j
  pt : ∀ i j, i ≤ k → j < k → ∀ o r, a.p i o ≠ a.t j r
  pc : ∀ i j, i ≤ k → j < k → ∀ o, a.p i o ≠ a.c j
  tc : ∀ i j, i < k → j < k → ∀ o, a.t i o ≠ a.c j
  p_car : ∀ i, i ≤ k → ∀ o, a.p i o ≠ L ∧ a.p i o ≠ M
  t_car : ∀ i, i < k → ∀ o, a.t i o ≠ L ∧ a.t i o ≠ M
  c_car : ∀ i, i < k → a.c i ≠ L ∧ a.c i ≠ M

end Tile

/-- Witness that the graph contains the projection pattern. -/
structure Realizes (G : SimpleGraph V) (k : ℕ) (L M : V) (x : Joint → V)
    (a : Letter → Tile V) : Prop where
  lm : L ≠ M
  distinct : Function.Injective x
  car : ∀ v, x v ≠ L ∧ x v ≠ M
  on_l : ∀ v, G.Adj L (x v)
  valid : ∀ s, (a s).Valid G L M k
  start : ∀ s o, (a s).p 0 o = x (port s false o)
  finish : ∀ s o, (a s).p k o = x (port s true o)
  separate : ∀ s z, (a s).Inner k z → ∀ v, z ≠ x v
  apart : ∀ s t, s ≠ t → ∀ z, (a s).Inner k z → ¬ (a t).Inner k z

def Contains (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ L M x a, Realizes G k L M x a

end EP713
