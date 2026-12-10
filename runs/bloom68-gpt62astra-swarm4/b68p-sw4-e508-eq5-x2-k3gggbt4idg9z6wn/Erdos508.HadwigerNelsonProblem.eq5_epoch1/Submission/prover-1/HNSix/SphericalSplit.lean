import Submission.HNSix.SphericalCoefficient
import Submission.HNSix.SphericalProjection
import Submission.HNSix.SmoothingPolynomial

/-! Splitting the local coefficient. The singular remainder, tested in the
squared-radius variable, admits polynomial smoothing with every compact weight. -/
noncomputable section
namespace HNSix.Spherical
open Set Polynomial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x "," y "⟫" => inner ℝ x y

/-- The continuous coefficient and the singular-input coefficient are globally
bounded on the auxiliary real line; their sum represents `q` only locally. -/
theorem split_local_coefficient (Λ : LocalVolume) (π : TrRep ℂ E) (S : E)
    (hg : Radial (coeff π S)) {a b : ℝ} (ha : 0 < a) :
    ∃ B e : LocalHilbert Λ E, ∃ c : ℝ → ℝ, Continuous c ∧ (∃ M, ∀ s, |c s| ≤ M) ∧
      (LocalHilbert.rep Λ E).Sing e ∧ ∀ s ∈ Icc a b,
      profile (coeff π S) s = c s + ⟪B,(LocalHilbert.rep Λ E).U s e⟫ := by
  let V := LocalHilbert.rep Λ E
  obtain ⟨B,A,h⟩ := local_coefficient Λ π S hg (b := b) ha
  obtain ⟨u,e,hA,hu,he⟩ := V.exists_continuous_add_sing A
  refine ⟨B,e,fun s => ⟪B,V.U s u⟫,continuous_const.inner hu,⟨‖B‖*‖u‖,fun s => ?_⟩,he,?_⟩
  · simpa only [LinearIsometryEquiv.norm_map] using abs_real_inner_le_norm B (V.U s u)
  · intro s hs; rw [h s hs,hA,map_add,inner_add_right]

end HNSix.Spherical
