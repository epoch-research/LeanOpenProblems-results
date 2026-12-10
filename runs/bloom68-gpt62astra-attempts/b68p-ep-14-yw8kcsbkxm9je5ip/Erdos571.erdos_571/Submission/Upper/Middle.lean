import Submission.Upper.MiddleFrame

/-! # The movable-middle local estimate

Support length and lifting length are independent. Three edges are needed
on the support side to move to a fresh center. The richness cutoff only
pays for lifting the final frame; it does not depend on the tolerance. -/

namespace Erdos571.Local
open SimpleGraph Batch Hub

/-- Quantitative finite version before using forbiddenness: too many
supported paths force a frame for the *given* rich relation. -/
theorem Middle.frame_of_many {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {hback k t b A Q D : ℕ} (a : Hubs hback → ℕ) (ht : 0 < t) (hA : 0 < A)
    (deg : ∀ v, G.degree v ≤ D)
    (large : denominator A t * (hitBudget (Fintype.card (Root a)) b t + 1) ≤ D)
    (mass : Fintype.card V * D^(b+3) < A * (supportPaths G (b+3) k Q).card) :
    Nonempty (Frame a k t G Q) := by
  obtain ⟨C⟩ := core_of_support ht deg mass
  let L := hitBudget (Fintype.card (Root a)) b t
  have pos : 0 < denominator A t := by unfold denominator; positivity
  have hD : 0 < D := lt_of_lt_of_le (Nat.mul_pos pos (Nat.succ_pos _)) large
  have cost : L+1 ≤ D / denominator A t := (Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_comm ..).le.trans large)
  exact C.frame ht deg (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_succ_le cost) (pow_pos hD _))

/-- Movable middle for the path of hubs, for **every** support length `j ≥ 3`.
The `k`-links use rich-end witnesses of length `k`, not paths of length `j`. -/
theorem movable_middle {hback : ℕ} (a : Hubs hback → ℕ) {k t j : ℕ}
    (hk : 2 ≤ k) (ht : 0 < t) (hj : 3 ≤ j) :
    FewSupport (Alg.cleanPower (template a k) t) j k := by
  obtain ⟨b,rfl⟩ : ∃ b, j = b+3 := ⟨j-3,by omega⟩
  intro A
  let Q := liftSize a k t + 1
  refine ⟨Q,Middle.denominator (A+1) t * (Middle.hitBudget (Fintype.card (Root a)) b t + 1),?_⟩
  intro n D G _ hD deg free
  by_contra! mass
  obtain ⟨F⟩ := Middle.frame_of_many a ht (Nat.succ_pos A) deg hD (by
    simpa only [Fintype.card_fin] using mass.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ A)))
  exact free (F.realize (by omega) (Nat.lt_succ_self _))

end Erdos571.Local
