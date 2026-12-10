import Submission.HostSeq
import Submission.PortTopo

/-! # Counting scales in a host sequence -/
namespace Erdos571.Port
open SimpleGraph Finset Filter
variable {X : Type*}

/-- At the edge density in question the number of placements dominates root choices. -/
def RootGrowth (S : HostSeq) (B : Part X) : Prop := open Classical in ∀ C : ℕ, ∀ᶠ i in atTop,
  C * (S.n i) ^ (B.verts ∩ B.roots).card < S.n i * (S.D i)^(B.verts.card-1)

/-- Ordered injective paths with rich endpoints are eventually below any fixed density. -/
def PathSmall (S : HostSeq) (k : ℕ) : Prop := ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ Q : ℕ, ∃ A : ℕ,
  ∀ᶠ i in atTop, Q * Nat.card {p : SP.Path (S.G i) j // SP.Rich (S.G i) j A p.start p.finish} < S.n i * S.D i^j

/-- Uniform forcing in every positive-density edge restriction, with the prescribed orientation. -/
def Forces (S : HostSeq) (T : SimpleGraph X) (s : X → Bool) (B : Part X) : Prop := open Classical in
  ∀ (t Q : ℕ), 0 < Q → ∀ᶠ i in atTop, ∀ H : SimpleGraph (Fin (S.n i)), H ≤ S.G i →
    S.n i * S.D i ≤ Q * #H.edgeFinset → Nonempty (Bundle T B H s (S.color i) t)

end Erdos571.Port
