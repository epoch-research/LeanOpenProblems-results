import Submission.Sphere3PreparedRows
import Submission.SphericalThreeMeasurements

/-! # Three-sphere rank profile from the three model-wise suppliers -/

namespace Erdos1083.Sphere3RowProfile
open Filter SphericalCoordinates Sphere3RowSupply HouseholderScale HouseholderRows

variable {K : Type} [Field K] {fee : ℕ}

/-- Use the motion moment, pin marginals, graph density and finite control law on the
same retained vertices, at the same degree and original-`n` cutoff. -/
theorem profile (pins : GoodPinSupply) (law : SphericalThreeMeasurements.ControlLaw K fee)
    (motion : ∀ ξ : ℝ, 0 < ξ → HighMotionSupply.spherical ξ) :
    RankProfile (Frame 3) K 2 (fun P : Finset (E 4) => UnitCloud P) := by
  intro δ hδ ξ hξ
  refine ⟨_, allowance_nonneg 4 fee 100000000, ?_⟩
  filter_upwards [prepared_tested_of_good pins hδ hξ, motion ξ hξ, eventually_ge_atTop 1]
    with n rows hm hn P hc hu hgap
  rw [show alpha 2 = (2/3 : ℝ) by norm_num [alpha]] at hgap
  obtain ⟨Q,R,S,hQ,_,hcube,_,hp,hT,_⟩ := rows P hc hu hgap
  have hi : Q.card ≤ n := hc ▸ Finset.card_le_card hQ.subset
  have lo : n ≤ 4 * Q.card := hc ▸ hQ.size
  have mt := hm R Q hQ.unit hQ.noAntipodes hQ.good.site hi lo
    ((Nat.pow_le_pow_left (Nat.le_succ _) 3).trans hcube) (hc ▸ hQ.line_cap)
  exact ⟨Q,hQ.subset,law hQ.unit hQ.noAntipodes hQ.good hT.subset hT.dense hT.tests hT.fibers
    hn hξ.le hi lo hp le_rfl mt⟩

/-- The dimension-induction endpoint for the unit three-sphere. -/
theorem cap [Infinite K] (pins : GoodPinSupply) (law : SphericalThreeMeasurements.ControlLaw K fee)
    (motion : ∀ ξ : ℝ, 0 < ξ → HighMotionSupply.spherical ξ) : DimensionCap.Spherical 3 :=
  spherical_of_profile (profile pins law motion)

end Erdos1083.Sphere3RowProfile
