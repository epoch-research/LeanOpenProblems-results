import Submission.CopyRoom

/-!
# Single paths of projections

`Route` denotes a single row of a tile. The segment of length k uses
positions 0 through k, with step indices strictly less than k.
-/
namespace EP713
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ}

/-- Individually independent coordinates over C, of positive rank. -/
def Loose (d : Finset V → ℝ) (C S : Finset V) : Prop :=
  ∀ x ∈ S, 0 < d {x} ∧ d (C ∪ S) = d (C ∪ (S.erase x)) + d {x}

structure Route (V : Type) where
  p : ℕ → V
  t : ℕ → V
  c : ℕ → V

namespace Route
variable (r : Route V)

noncomputable def colors (k : ℕ) := (range k).image r.c
noncomputable def boxes (k : ℕ) := (range k).image r.t
noncomputable def positions (k : ℕ) := (range (k+1)).image r.p
noncomputable def body (k : ℕ) := r.positions k ∪ r.boxes k
noncomputable def support (k : ℕ) := r.body k ∪ r.colors k
noncomputable def boundary (k : ℕ) := insert (r.p 0) (insert (r.p k) (r.colors k))

def shift (l : ℕ) : Route V where
  p i := r.p (l+i)
  c i := r.c (l+i)
  t i := r.t (l+i)

def map (f : V → V) : Route V where
  p := f ∘ r.p
  t := f ∘ r.t
  c := f ∘ r.c

/-- No unintended coincidences, with correct incidences to the carriers. -/
structure Neat (G : SimpleGraph V) (L M : V) (k : ℕ) : Prop where
  on_car : ∀ i, i ≤ k → G.Adj (carrier L M i) (r.p i)
  left : ∀ i, i < k → G.Adj (r.t i) (r.p i)
  right : ∀ i, i < k → G.Adj (r.t i) (r.p (i+1))
  center : ∀ i, i < k → G.Adj (r.t i) (r.c i)
  pp : ∀ i j, i ≤ k → j ≤ k → r.p i = r.p j → i = j
  tt : ∀ i j, i < k → j < k → r.t i = r.t j → i = j
  cc : ∀ i j, i < k → j < k → r.c i = r.c j → i = j
  pt : ∀ i j, i ≤ k → j < k → r.p i ≠ r.t j
  pc : ∀ i j, i ≤ k → j < k → r.p i ≠ r.c j
  tc : ∀ i j, i < k → j < k → r.t i ≠ r.c j
  avoid : ∀ v ∈ r.support k, v ≠ L ∧ v ≠ M

/-- A path that remains flexible on conditioning separately on the colors,
on the initial position, or on the terminal position. -/
structure Live (d : Finset V → ℝ) (k : ℕ) : Prop where
  colors : ∀ w ∈ r.colors k, 0 < d {w}
  body : ∀ w ∈ r.body k, d (r.colors k) < d (insert w (r.colors k))
  start : ∀ w ∈ r.body k, w ≠ r.p 0 → d {r.p 0} < d {w,r.p 0}
  finish : ∀ w ∈ r.body k, w ≠ r.p k → d {r.p k} < d {w,r.p k}

end Route

/-- There is a flexible route between the indicated points for the same
list of centers. Values of the list after k are ignored. -/
def Link (G : SimpleGraph V) (d : Finset V → ℝ) (L M : V) (k : ℕ) (c : ℕ → V)
    (x y : V) : Prop :=
  ∃ r : Route V, r.Neat G L M k ∧ r.Live d k ∧ r.p 0 = x ∧ r.p k = y ∧
      ∀ i, i < k → r.c i = c i

/-- The first forbidden configuration in the dimension model. -/
def NoGrid (G : SimpleGraph V) (d : Finset V → ℝ) : Prop :=
  ∀ L M : V, L ≠ M → d {L,M} = 0 → ∀ k : ℕ, 0 < k → ∀ r : Route V,
    r.Neat G L M k → r.Live d k →
    d (r.boundary k) ≠ d {r.p 0} + d {r.p k} + d (r.colors k)

end EP713
