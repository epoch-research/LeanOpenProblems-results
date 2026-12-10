import Submission.EuclideanThreeRows
import Submission.EuclideanThreeScopeSignature

/-! # Dense Euclidean rows from the native three-dimensional radial theorem

`Scope η` is exactly the conclusion of `Radial3Space.euclidean h₂ hη 2 16 (by decide)`.
The finite conversion uses `Typical.patch_bound` on the distinct affine direction sites of
the actual retained set. No count of independent labels is inferred from a count of directions.
-/

noncomputable section
namespace Erdos1083.EuclideanThreeRows
open Filter Finset

/-- P5's native finite pin certificate, restricted only in its pivot and curve estimates.
The pins themselves and the retained cloud are unchanged. -/
theorem goodPins_of_typical {Q G : Finset Point} {B : ℕ}
    (h : RadialScope.Typical Q (fun p ↦ p.ofLp) G B) : GoodPins Q G B := by
  apply GoodPins.of_counting h.subset h.dense
  · exact h.pivot
  · intro p hp f hf
    exact h.patch_bound hp (Subset.rfl : Q ⊆ Q) f hf

/-- The native scope really is sufficient for good pins in the floor-degree physical builder. -/
theorem GoodPinSupply.of_scope {η : ℝ} (h : Scope η) : GoodPinSupply η := by
  filter_upwards [h] with n hn Q hq hN hs
  obtain ⟨⟨G,hG⟩,hD⟩ := hn Q hq hN hs
  exact ⟨G,RadialScope.budget η n,goodPins_of_typical hG,by unfold degreeLimit; omega⟩

/-- Call with the native scope on arbitrary retained clouds and the plane-to-physical
selector theorem. This chooses one clipped `Q`, never prunes it a second time, and does not
assume any angular rank or motion statement. -/
theorem eventually_rows_of_scope {δ η : ℝ} (hδ : 0 < δ) (h : Scope η) (ci : PatchSelectors) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset Point, P.card = n →
      (distinctDistances P : ℝ) < (n:ℝ)^((2:ℝ)/3-δ) →
      ∃ (Q G : Finset Point) (S : Finset (Point × Point)), Prepared n δ P Q ∧
        G ⊆ Q ∧ S = segments Q G ∧ Rows Q S (degreeLimit n η) ∧ n^2 ≤ 16*S.card :=
  eventually_rows hδ (.of_scope h) ci

end Erdos1083.EuclideanThreeRows
