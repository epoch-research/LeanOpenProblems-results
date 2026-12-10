import Submission.EG.RouteDefs

/-! # Interfaces for orientation and cut routing -/
namespace EG184
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

noncomputable def group (G : SimpleGraph V) (x : V → ℕ) (l : ℕ) (u : V) : Finset V :=
  (G.neighborFinset u).filter (Across x l u)

noncomputable def oddGroup (G : SimpleGraph V) (x : V → ℕ) (l : ℕ) (u : V) : Prop :=
  Odd (group G x l u).card

def GoodLoose (G : SimpleGraph V) (x : V → ℕ) (l : ℕ) (skip : V → Option V) : Prop :=
  (∀ u v, skip u = some v → v ∈ group G x l u) ∧
  (∀ u, (skip u).isSome = decide (oddGroup G x l u))

noncomputable def receive (skip : V → Option V) (v : V) : ℕ :=
  (Finset.univ.filter (fun u => skip u = some v)).card

/-- `d u v` means the edge points from u to v. -/
def LocalPairs (G : SimpleGraph V) (x : V → ℕ) (l : ℕ) (skip : V → Option V) (d : V → V → Bool) : Prop :=
  ∀ u, ∃ P : List (V × V),
    let L := P.flatMap (fun p => [p.1,p.2])
    L.Pairwise (fun a b => x a < x b) ∧
    (∀ w, w ∈ L ↔ w ∈ group G x l u ∧ skip u ≠ some w) ∧
    ∀ p ∈ P, d u p.1 ≠ d u p.2

noncomputable def divAt (G : SimpleGraph V) (x : V → ℕ) (d : V → V → Bool) (l : ℕ) (v : V) : ℤ :=
  ∑ w ∈ group G x l v, if d v w then 1 else -1

noncomputable def cutArcs (G : SimpleGraph V) (x : V → ℕ) (d : V → V → Bool) (l a : ℕ) : Finset (V×V) :=
  Finset.univ.filter fun e => G.Adj e.1 e.2 ∧ d e.1 e.2 = true ∧ Across x l e.1 e.2 ∧ cell x (l+1) e.1 = a

end EG184
