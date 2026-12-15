import Submission.CounterexampleWork

/-!
# Equicentres of finite sets

The uniqueness lemma is the part of the circle-core development needed by
`Submission.EightPoints`: two distinct circles meet in at most two points.
-/

open EuclideanGeometry
open Erdos97.CounterexampleWork

namespace Erdos97.Portable.Equicentres

/-- A point is an equicentre of a finite set when it has a common distance
from all its members; the distance need not be positive here. -/
def EquicenterOn (p : ℝ²) (T : Finset ℝ²) : Prop :=
  ∃ r : ℝ, ∀ x ∈ T, dist p x = r

/-- Three distinct targets have at most one equicentre in the Euclidean
plane. Otherwise they would lie on two distinct-centred circles. -/
theorem equicenter_unique {T : Finset ℝ²} (hT : 3 ≤ T.card)
    {p q : ℝ²} (hp : EquicenterOn p T) (hq : EquicenterOn q T) : p = q := by
  classical
  rcases hp with ⟨rp, hp⟩
  rcases hq with ⟨rq, hq⟩
  by_contra hpq
  have htwo := circle_filter_card_le_two T p q rp rq (fun h ↦ hpq h.symm) (by
    intro x hx
    simpa only [dist_comm] using hp x hx)
  have heq : T.filter (fun x ↦ dist q x = rq) = T := by
    apply Finset.filter_eq_self.mpr
    exact hq
  rw [heq] at htwo
  omega

end Erdos97.Portable.Equicentres
