import Submission.HNSix.SphericalRectangle

/-! Local squared-radius singular coefficients and their polynomial tests. -/
noncomputable section
namespace HNSix.Spherical
open Set Polynomial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "⟪" x "," y "⟫" => inner ℝ x y

/-- The squared-radius profile on the entire open chart is one single line
coefficient with translation-singular input. -/
theorem local_singular_coefficient (Λ : LocalVolume) (π : TrRep ℂ E) {S : E}
    (hS : π.Sing S) (hg : Radial (coeff π S)) {a b : ℝ} (ha : 0 < a) :
    ∃ B e : LocalHilbert Λ E, (LocalHilbert.rep Λ E).Sing e ∧ ∀ s ∈ Ioo a b,
      profile (coeff π S) s = ⟪B,(LocalHilbert.rep Λ E).U s e⟫ := by
  obtain ⟨B,e,c,hc,bc,he,hloc⟩ := split_local_coefficient Λ π S hg (b := b) ha
  have rect := rectangle_test Λ π hS hg (LocalHilbert.rep Λ E) B e he bc hloc
  have hz := continuous_zero_of_rectangles Λ hc bc ha.le rect
  exact ⟨B,e,he,fun s hs => by simpa only [hz s hs,zero_add] using hloc s (Ioo_subset_Icc_self hs)⟩

/-- Local polynomial smoothing for the original profile. The chart restriction
is imposed *only on the support of the weight*, not on all real parameters. -/
theorem profile_smooth_poly (Λ : LocalVolume) (π : TrRep ℂ E) {S : E}
    (hS : π.Sing S) (hg : Radial (coeff π S)) {a b : ℝ} (ha : 0 < a)
    (P : ℝ[X]) (hd : 0 < P.natDegree) (w : ℝ → ℝ) (hw : Continuous w) (hK : HasCompactSupport w)
    (hP : ∀ t ∈ tsupport w, P.eval t ∈ Ioo a b) :
    Λ.L (fun t => w t * profile (coeff π S) (P.eval t)) = 0 := by
  obtain ⟨B,e,he,hloc⟩ := local_singular_coefficient Λ π hS hg (b := b) ha
  rw [← Λ.smooth_poly (LocalHilbert.rep Λ E) he B P hd w hw hK]
  congr 1; funext t
  by_cases h : w t = 0
  · simp [h]
  · rw [hloc _ (hP t (subset_tsupport w h))]

end HNSix.Spherical
