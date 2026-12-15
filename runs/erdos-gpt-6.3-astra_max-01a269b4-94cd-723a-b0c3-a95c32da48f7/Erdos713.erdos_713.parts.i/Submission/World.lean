import Submission.PadDef
import Submission.Host

/-!
# The dimension model

In the limit, points are given ranks with respect to the size parameter q,
with q² vertices and degrees at most q to leading order in the exponent.
`CopyOver` expresses the possibility of sampling a fresh instance of any
configuration, conditioned on any designated part of it. All old incidences
and all ranks are preserved; the fresh instance is independent of a prescribed
finite set over that designated part.
-/

namespace EP713
open Finset
open scoped Classical

variable {V : Type}

/-- A real-valued polymatroid, on finite sets of points. -/
structure IsDim (d : Finset V → ℝ) : Prop where
  empty : d ∅ = 0
  mono : ∀ {A B : Finset V}, A ⊆ B → d A ≤ d B
  submod : ∀ A B : Finset V, d (A ∪ B) + d (A ∩ B) ≤ d A + d B

/-- A rank-preserving self-embedding. -/
structure Replica (G : SimpleGraph V) (d : Finset V → ℝ) (f : V → V) : Prop where
  inj : Function.Injective f
  adj : ∀ {x y}, G.Adj x y → G.Adj (f x) (f y)
  dim : ∀ A : Finset V, d (A.image f) = d A

/-- An independent copy fixing A, fresh relative to B. -/
structure CopyOver (G : SimpleGraph V) (d : Finset V → ℝ) (A B : Finset V)
    (f : V → V) : Prop extends Replica G d f where
  fix : ∀ x ∈ A, f x = x
  fresh : ∀ T : Finset V, d ((T.image f) ∪ (A ∪ B)) - d (A ∪ B) = d (T ∪ A) - d A

/-- Each vertex of the tile outside a bank is nonalgebraic over that bank
and the carriers. The property permits lengthening by rainbow detours. -/
def FreeTile (G : SimpleGraph V) (d : Finset V → ℝ) (L M : V) (k : ℕ)
    (u v : Occ → V) : Prop :=
  ∃ a : Tile V, a.Valid G L M k ∧ a.p 0 = u ∧ a.p k = v ∧
    ∀ b w, w ∈ a.tags k (!b) →
      let A := insert L (insert M (bank (a.side k b)))
      d A < d (insert w A)

/-- A short arrangement with each block given by two such tiles, the second
read backwards. No disjointness of interiors between different tiles needed. -/
def Locked (G : SimpleGraph V) (d : Finset V → ℝ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (L M : V), L ≠ M → ∀ (x : Joint → V) (y : Letter → Occ → V),
    Function.Injective x → Function.Injective (fun z : Letter × Occ => y z.1 z.2) →
    (∀ j s o, x j ≠ y s o) → (∀ j, x j ≠ L ∧ x j ≠ M) → (∀ j, G.Adj L (x j)) →
    (∀ s b, FreeTile G d L M k (fun o => x (port s b o)) (y s)) → False

/-- The consequences of hypothesized extremal asymptotics. -/
structure World (V : Type) where
  G : SimpleGraph V
  d : Finset V → ℝ
  poly : IsDim d
  vertex : ∀ v, d {v} ≤ 2
  neighbor : ∀ {v w}, G.Adj v w → d {v,w} ≤ d {v} + 1
  replicate : ∀ A B, ∃ f, CopyOver G d A B f
  locked : Locked G d
  repeated : ∃ a b x, Repeated G a b x ∧ d {a,b,x} = 4

end EP713
