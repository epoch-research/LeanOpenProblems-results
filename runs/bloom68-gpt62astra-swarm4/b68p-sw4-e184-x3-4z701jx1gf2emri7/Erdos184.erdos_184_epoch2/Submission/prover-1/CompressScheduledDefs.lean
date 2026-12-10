import Submission.CompressPull
import Submission.CompressRoute
import Submission.CompressSplit

/-! Output interface for all-bank route scheduling. -/

namespace Erdos184.Local
open Finset

/-- Routing only adds real edges chosen independently from the disjoint banks. -/
structure RoutedBatch {V I : Type*} [Fintype I] (b : I → Bank V)
    (real : List (Arc V I)) (nc m L ℓ D : ℕ) where
  J : I → Edges V
  sub : ∀ i, J i ⊆ (b i).edges
  degree : ∀ i, ∀ v ∈ (b i).verts, (neighbors (J i) (b i).verts v).card ≤ L + 2 + D
  used : List (Arc V I)
  used_real : ∀ a ∈ used, a.mark = none
  exact_used : (used.map Arc.edge : Multiset (Sym2 V)) = ∑ i, (J i).val
  out : List (List (Arc V I))
  circuits : ∀ c ∈ out, Circuit c
  perm : out.flatten.Perm (used ++ real)
  count : out.length ≤ nc + ℓ*(1+ℓ)*m/L

end Erdos184.Local
