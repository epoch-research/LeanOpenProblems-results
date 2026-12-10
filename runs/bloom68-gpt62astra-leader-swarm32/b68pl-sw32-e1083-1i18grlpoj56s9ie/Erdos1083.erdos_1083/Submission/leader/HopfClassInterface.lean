import Submission.EllipseGrid
import Submission.HopfFiberPrune

/-! # The two-circle palette bound supplies the rich-frame hypothesis of Hopf pruning. -/
namespace Erdos1083.HopfFiberMass

open Matrix Hopf4

/-- Above the palette threshold, the cross Gram matrix of any two rich frames
is a similarity or is singular. The frames need not be canonical plane frames. -/
theorem rich_frame_class (P : Finset (V 4)) (hP : ∀ x ∈ P, x ⬝ᵥ x = 1)
    (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    {m : ℕ} (hgap : 1048576000 * (S.card + 1)^3 < m^4) :
    ∀ F G : Frame, m ≤ (bag P F).card → m ≤ (bag P G).card →
      Similar (proj F G) ∨ (proj F G).det = 0 := by
  intro F G hF hG
  by_cases hs : Similar (proj F G)
  · exact Or.inl hs
  right
  by_contra hd
  have unit (H : Frame) (a : V 2) (ha : a ∈ params P H) : Ellipse.n2 a = 1 := by
    simpa only [Ellipse.n2, point_dot_point_self] using hP _ ((mem_params_iff P H a).mp ha)
  apply hgap.not_ge
  refine Ellipse.two_circle_palette (params P F) (params P G) m
    (by rwa [card_params]) (by rwa [card_params]) (unit F) (unit G) (proj F G) hd hs S ?_
  intro a ha b hb
  rw [Ellipse.kernel, ← point_dot_point]
  exact hS _ ((mem_params_iff P F a).mp ha) _ ((mem_params_iff P G b).mp hb)

/-- The numerical palette threshold discharges both the classification and
minimum-richness hypotheses of `prune`. -/
theorem prune_of_palette (hPP : PartitionBound) (hPin : PinnedSphereBound)
    (P : Finset (V 4)) (hP : ∀ x ∈ P, x ⬝ᵥ x = 1)
    (S : Finset ℝ) (hS : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ y ∈ S)
    {m : ℕ} (hgap : 1048576000 * (S.card + 1)^3 < m^4) :
    ∃ T ⊆ P, m^2 * (P.card - T.card) ≤ 48 * (massConstant * S.card^3) ∧
      ∀ F : Frame, (bag T F).card < m := by
  have hm : 128 ≤ m := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h.le 4
    have hpos : 0 < (S.card + 1)^3 := by positivity
    omega
  exact prune hPP hPin P hP S hS hm (rich_frame_class P hP S hS hgap)

end Erdos1083.HopfFiberMass
