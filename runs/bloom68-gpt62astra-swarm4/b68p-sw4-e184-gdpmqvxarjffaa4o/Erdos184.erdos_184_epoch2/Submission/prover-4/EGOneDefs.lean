import Submission.EGBase
/-! # Data for packing spoke-closed guest paths -/
namespace EG.One
variable {V : Type*} [DecidableEq V]
/-- The edges of a path with the two indicated root spokes. -/
def extEdges (l r : List V → V) (p : List V) := pathEdges (l p :: (p ++ [r p]))
/-- Properties of a chopped family of paths in the residual graph `F`. -/
structure Guests (F : Finset (Sym2 V)) (S : Finset V) (P : Finset (List V)) (D L : ℕ) : Prop where
  proper : ∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length
  len : ∀ p ∈ P, p.length ≤ L
  inside : P.biUnion pathEdges ⊆ F
  disj : (P : Set (List V)).PairwiseDisjoint pathEdges
  ends : ∀ p ∈ P, ∀ x, p.head? = some x ∨ p.getLast? = some x → x ∈ S
  occ : ∀ x : V, (P.filter (fun p ↦ x ∈ p)).card ≤ D
/-- Root spokes for a family: the extended groups partition their union, lie in the original
edge set, and add only edges incident to the root bank. -/
structure Routed (P : Finset (List V)) (E : Finset (Sym2 V)) (R : Finset V)
    (l r : List V → V) : Prop where
  roots : ∀ p ∈ P, l p ∈ R ∧ r p ∈ R
  avoid : ∀ p ∈ P, ∀ x ∈ p, x ∉ R
  disj : (P : Set (List V)).PairwiseDisjoint (extEdges l r)
  subset : ∀ p ∈ P, extEdges l r p ⊆ E
  sub : ∀ p ∈ P, pathEdges p ⊆ extEdges l r p
  extra : ∀ p ∈ P, cover (extEdges l r p \ pathEdges p) R
end EG.One
