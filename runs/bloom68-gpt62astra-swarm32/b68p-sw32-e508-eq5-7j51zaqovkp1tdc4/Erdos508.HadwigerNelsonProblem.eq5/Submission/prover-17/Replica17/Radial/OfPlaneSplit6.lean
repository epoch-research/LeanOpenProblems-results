import Submission.Replica17.Radial.Projection8

/-! # A continuous radial coefficient off the origin from the plane split -/

namespace Radial6

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Kill the singular coefficient on the positive real ray. The continuous
part supplies the value of the extension at zero, not necessarily the full coefficient. -/
theorem ofPlaneSplit [CompleteSpace H] (π : Radial1.Rep ℂ H) (R : Circle → H ≃ₗᵢ[ℝ] H)
    (hRT : ∀ a z w, R a (π.op z w) = π.op ((a : ℂ) * z) (R a w))
    (hn : ∀ s : H, (∀ a, R a s = s) →
      (∀ w : H, Continuous (fun t : ℝ => π.op (t : ℂ) w) → inner ℝ s w = 0) →
      ∀ r : ℝ, 0 < r → inner ℝ (π.op (r : ℂ) s) s = 0)
    (v : H) (hvR : ∀ a, R a v = v) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ z : ℂ, z ≠ 0 → inner ℝ (π.op z v) v = F ‖z‖ := by
  obtain ⟨c, s, _, hc, hsR, hsing, hsplit⟩ := Motion8.plane_split π R hRT v hvR
  refine ⟨fun r : ℝ => inner ℝ (π.op (r : ℂ) c) c,
    (hc.comp Complex.continuous_ofReal).inner continuous_const, ?_⟩
  intro z hz
  rw [Motion8.radial_coeff π R hRT v hvR z, hsplit,
    hn s hsR hsing _ (norm_pos_iff.mpr hz), add_zero]

/-- Turn a nugget lemma phrased for a radial Gram family and a real-line
representation into the `hn` argument of `ofPlaneSplit`. -/
theorem hnOfRadialNugget (π : Radial1.Rep ℂ H) (R : Circle → H ≃ₗᵢ[ℝ] H)
    (hRT : ∀ a z w, R a (π.op z w) = π.op ((a : ℂ) * z) (R a w))
    (radial_nugget : ∀ (V : ℂ → H) (F : ℝ → ℝ),
      (∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x - y‖) →
      ∀ (ρ : Radial1.Rep ℝ H) (s : H),
        (∀ t : ℝ, F |t| = inner ℝ (ρ.op t s) s) →
        (∀ w : H, Continuous (fun t : ℝ => ρ.op t w) → inner ℝ s w = 0) →
        ∀ r : ℝ, 0 < r → F r = 0)
    (s : H) (hsR : ∀ a, R a s = s)
    (hsing : ∀ w : H, Continuous (fun t : ℝ => π.op (t : ℂ) w) → inner ℝ s w = 0) :
    ∀ r : ℝ, 0 < r → inner ℝ (π.op (r : ℂ) s) s = 0 := by
  refine radial_nugget (fun z => π.op z s) (fun r => inner ℝ (π.op (r : ℂ) s) s)
    (Motion8.radial_gram π R hRT s hsR) (Motion8.realRep π) s ?_ hsing
  intro t
  simpa only [Motion8.realRep, Complex.norm_real, Real.norm_eq_abs] using
    (Motion8.radial_coeff π R hRT s hsR (t : ℂ)).symm

end Radial6
