import Submission.SceneChart4
import Submission.SceneElekes23
import Submission.NoDiff5
import Submission.ScenePlane19

/-! # A bipartite direction graph bound in projective three-space

Two sets of ≤n affine points, each with at most four points on every line, and ≤n directions
in a projective planar cap yield o(n²) bipartite pairs with tagged direction. This is a spatial
subcase and is not asserted for arbitrary planar four-rich lines.
-/
open Finset
open scoped Classical
noncomputable section
namespace Scene4

theorem spatial (K : ℕ) (hK : 0<K) :
    ∃ N, ∀ n ≥ N, ∀ X Y D : Finset V, X.card ≤ n → Y.card ≤ n → D.card ≤ n →
      Cap X → Cap Y → DirCap D → K*((X×ˢY).filter fun xy ↦ DirAdj D xy.1 xy.2).card<n^2 :=
  spatial_of (Scene23.richHom P) (noDiff V) (plane_sparse (Scene23.richHom V) (noDiff V)) K hK

end Scene4
#print axioms Scene4.spatial
