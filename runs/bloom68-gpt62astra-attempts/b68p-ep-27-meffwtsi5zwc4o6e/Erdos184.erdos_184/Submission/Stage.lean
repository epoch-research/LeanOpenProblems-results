import Submission.Frame

/-! The two intermediate edge and vertex accounts used to prepare the groups. -/
namespace EG

structure Stage {S : VS} {E : ES} {q : ℝ} (W : Window S E q) (A : ℝ) where
  R : ES
  J : ES
  subR : R ⊆ W.work
  subJ : J ⊆ W.work \ R
  sizeJ : (J.card : ℝ) ≤ W.T.card * q^3
  paid : (cost (W.work \ (R ∪ J)) : ℝ) ≤ A * W.T.card
  repair : ∀ U ⊆ R, (cost U : ℝ) ≤ A * W.T.card
  degree : ∀ x ∈ W.T \ overlapVerts W.bags,
    q^1000/2 ≤ (deg W.work x : ℝ) → q^990/10 ≤ (deg R x : ℝ)

structure Targets {S : VS} {E : ES} {q : ℝ} (W : Window S E q) (A : ℝ) where
  body : ES
  reserve : ES
  Z : VS
  X : VS
  sub : body ⊆ E
  dis : Disjoint body reserve
  clear : Disjoint (verts body) Z
  eligible : X ⊆ W.B \ (Z ∪ overlapVerts W.bags)
  missed : 4*(W.B \ X).card ≤ W.B.card
  bounded : ∀ x ∈ X, deg body x ≤ ⌈q^260⌉₊
  neighbors : ∀ g ∈ W.bags, ∀ x ∈ X ∩ g.1,
    q^980 ≤ ((Thin.nb reserve x (Z ∩ g.1)).card : ℝ)
  pay : ∀ U ⊆ reserve, (cost E : ℝ) ≤ cost (body ∪ U) + (cost W.upper : ℝ) + A*W.T.card

end EG
