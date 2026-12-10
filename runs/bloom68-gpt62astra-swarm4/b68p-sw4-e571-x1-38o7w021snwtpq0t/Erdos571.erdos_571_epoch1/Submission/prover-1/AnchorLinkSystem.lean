import Submission.AnchorLinks
import Submission.LinkSystem

/-!
# Link systems give anchored power copies

The raw path-to-copy bridge lives in `AnchorLinks`. This adapter reads the canonical
`SP.LinkSystem` returned by `AssembleLinks`; it needs none of its assembly hypotheses.
-/

namespace Erdos571.Pattern

open SimpleGraph

variable {R U E V : Type*} {G : SimpleGraph V} {m t : ℕ}
variable (J : Pattern R U E) (g : LinkVertex R U t ↪ V)
variable (anchor : ∀ (l : Fin t) (u : U), G.Adj (g (.inl (.inr u))) (g (.inr (l, u))))

include anchor in
/-- Convert a link system directly; orientation may vary even between layers of the same edge. -/
theorem anchoredPower_of_orientedLinkSystem (o : Fin t × E → Bool)
    (L : SP.LinkSystem G g (fun a => J.linkEnd a (o a)) (fun a => J.linkEnd a (!(o a))) (m+1)) :
    (J.anchored m).power t ⊑ G :=
  J.anchoredPower_of_orientedPaths g anchor L.path o L.start L.finish
    (fun a i hi hi' w eq => L.fresh a w ((SP.Path.mem_inside _ _).2 ⟨i, hi, hi', eq⟩))
    (fun {_a _b} hab i j hi hi' hj hj' eq => Finset.disjoint_left.mp (L.sep hab)
      ((SP.Path.mem_inside _ _).2 ⟨i, hi, hi', eq⟩) ((SP.Path.mem_inside _ _).2 ⟨j, hj, hj', rfl⟩))

include anchor in
/-- Ordered-endpoint specialization, with exactly the endpoint functions `linkSrc`, `linkDst`. -/
theorem anchoredPower_of_linkSystem (L : SP.LinkSystem G g J.linkSrc J.linkDst (m+1)) :
    (J.anchored m).power t ⊑ G :=
  J.anchoredPower_of_orientedLinkSystem g anchor (fun _ => false) L

end Erdos571.Pattern
