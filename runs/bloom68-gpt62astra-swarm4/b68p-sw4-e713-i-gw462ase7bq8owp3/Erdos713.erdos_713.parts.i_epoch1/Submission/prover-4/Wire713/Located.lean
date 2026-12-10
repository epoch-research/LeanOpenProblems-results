import Submission.Wire713.Diagram
import Submission.Wire713.WireCell

/-! A skeleton placement leaving a fresh, private bag for each book root. -/

namespace Wire713
open SimpleGraph
open scoped Classical

structure Located {I V : Type*} [Fintype I] [Fintype V] (J : SimpleGraph I) (G : SimpleGraph V)
    (C : I → Finset V) (r : ℕ) where
  f : (Sk r).Copy G
  bag : SkVert r → I
  good_at : ∀ u, f u ∈ WireCell.good J G C (bag u)
  active : ∀ u, 0 < J.degree (bag u)
  privateMid : ∀ (m : Mid r) (u : SkVert r), bag u = bag (.mid m) → u = .mid m

end Wire713
