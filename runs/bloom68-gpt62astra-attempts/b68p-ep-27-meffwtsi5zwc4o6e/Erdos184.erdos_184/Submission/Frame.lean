import Submission.Band
import Submission.Score
import Submission.Lift
import Submission.Thinning
import Submission.Reserve

/-! Interfaces for a degree window and the family of compatible terminal groups. -/
namespace EG

/-- `q^1000` is the degree scale. `upper` is set aside as a child, `lower` has no endpoint
in the footprint. `cross` and `work` are the other two edge accounts. -/
structure Window (S : VS) (E : ES) (q : ℝ) where
  T : VS
  B : VS
  H : VS
  upper : ES
  lower : ES
  cross : ES
  work : ES
  u : ℕ
  bags : List Bag
  valid : Valid S E
  t_sub : T ⊆ S
  b_sub : B ⊆ T
  b_pos : 0 < B.card
  tail : (T.card : ℝ) ≤ bandC * B.card
  high_small : (H.card : ℝ) ≤ B.card / (63:ℝ)
  high_valid : Valid H upper
  lower_clear : Disjoint (verts lower) T
  cover : upper ∪ lower ∪ cross ∪ work = E
  dis1 : Disjoint upper lower
  dis2 : Disjoint (upper ∪ lower) cross
  dis3 : Disjoint (upper ∪ lower ∪ cross) work
  high_deg : ∀ x ∈ B, q^1000 ≤ (deg E x : ℝ)
  band_deg : ∀ x ∈ B, deg E x ≤ deg work x + deg cross x
  cross_small : (cross.card : ℝ) ≤ T.card * q^2
  log_small : 1 + Real.log S.card ≤ q
  div : BagDivision T work u bags
  sum_small : bagOrder bags ≤ 2*T.card
  overlap_small : ((overlapVerts bags).card : ℝ)*q ≤ T.card
  order_small : (u : ℝ) ≤ 2*q^1020

/-- Data handed to the folding step. The cost comparison is valid for EVERY subset
of the reserve used, so the lifting can be chosen before all unused edges are billed. -/
structure Grouped {S : VS} {E : ES} {q : ℝ} (W : Window S E q) (A : ℝ) where
  body : ES
  reserve : ES
  Z : VS
  groups : Finset VS
  D : ℕ
  body_sub : body ⊆ E
  separated : Disjoint body reserve
  cleared : Disjoint (verts body) Z
  disjoint_groups : (groups : Set VS).PairwiseDisjoint id
  locations : groups.biUnion id ⊆ W.B \ Z
  many : W.B.card ≤ 2*(groups.biUnion id).card
  big : ∀ g ∈ groups, 100*(D+1)^2 ≤ g.card
  bounded : ∀ x ∈ groups.biUnion id, deg body x ≤ D
  compatible : ∀ g ∈ groups, ∀ x ∈ g, ∀ y ∈ g, x ≠ y →
    10*(D+1) ≤ (Lift.common reserve Z x y).card
  pay : ∀ U ⊆ reserve, (cost E : ℝ) ≤ cost (body ∪ U) + (cost W.upper : ℝ) + A*W.T.card

end EG
