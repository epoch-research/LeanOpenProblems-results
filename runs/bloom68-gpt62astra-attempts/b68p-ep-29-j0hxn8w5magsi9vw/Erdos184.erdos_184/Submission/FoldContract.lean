import Submission.PackBasic
import Submission.Routing

/-! # Interface for a graph folded on a set of router vertices -/
namespace EG184
open Finset SimpleGraph
universe u w

/-- `J` is the ordinary payload, including genuine edges with no port. Outside `D`,
vertex fibers are singletons. Edge fibers of the quotient are singletons on this payload. -/
structure FoldModel {V : Type u} {W : Type w} [Fintype V] (J : SimpleGraph V)
    (D : Finset V) (f : V → W) (m : ℕ) : Prop where
  fiber : ∀ {x y}, f x = f y → x ≠ y → x ∈ D ∧ y ∈ D
  slots : ∀ [DecidableEq W], (D.image f).card ≤ m
  degree : ∀ x ∈ D, ∀ [Fintype (J.neighborSet x)], J.degree x ≤ m
  independent : ∀ {x y}, J.Adj x y → x ∈ D → y ∉ D
  loopless : ∀ {x y}, J.Adj x y → f x ≠ f y
  edge_inj : Set.InjOn (Sym2.map f) J.edgeSet

end EG184
