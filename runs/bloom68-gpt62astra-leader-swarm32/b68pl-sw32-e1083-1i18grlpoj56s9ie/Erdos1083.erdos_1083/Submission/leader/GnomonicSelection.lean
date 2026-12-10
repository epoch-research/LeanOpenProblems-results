import Submission.GnomonicInputs

/-! # A uniformly large positive affine-chart subcloud of a finite spherical cloud -/

namespace Erdos1083.GnomonicSelection

open SphericalCoordinates

/-- One can retain half the original points in the positive hemisphere of a single frame.
In particular the resulting chart is injective on any cloud of unit vectors thus retained. -/
theorem exists_positive_half {d : ℕ} (P : Finset (E (d+1))) (hP : ∀ p ∈ P, p ≠ 0) :
    ∃ Q ⊆ P, ∃ R : E (d+1) ≃ₗᵢ[ℝ] E (d+1),
      P.card ≤ 2*Q.card ∧ ∀ p ∈ Q, 0 < (R p) 0 := by
  classical
  obtain ⟨R,hR⟩ := exists_frame_avoiding P hP
  let pos (x : E (d+1)) := 0 < (R x) 0
  have hc := Finset.card_filter_add_card_filter_not (s:=P) pos
  by_cases hm : P.card ≤ 2 * (P.filter pos).card
  · exact ⟨P.filter pos, Finset.filter_subset ..,R, hm, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
  refine ⟨_,Finset.filter_subset (fun x ↦ ¬pos x) P, R.trans (LinearIsometryEquiv.neg ℝ), by omega, ?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
  change 0 < -((R x) 0)
  exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h₂) (hR x h₁))

end Erdos1083.GnomonicSelection
