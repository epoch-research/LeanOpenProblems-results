import Submission.HN.MomentUnits
import Submission.HN.PolyCancel

/-! Rotation of a random additive character means equality of joint evaluation laws.
The common unit factor in a balanced pair entry can only be dropped *under the integral*. -/
namespace HNFormal
open HNAudit Filter Finset MeasureTheory Polynomial ComplexConjugate
open scoped BigOperators Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint pointwise-coordinate law invariant under every algebraic unit. -/
def MomentRotationInvariant (μ : Measure Ω) (χ : Ω → A →+ UnitAddCircle) : Prop :=
  ∀ (u : A), ‖(u:ℂ)‖=1 →
    Measure.map (fun w (a : A) => χ w (a*u)) μ = Measure.map (fun w (a : A) => χ w a) μ

/-- Fourier coefficient, with the positive character convention. -/
def momentCoeff (μ : Measure Ω) (χ : Ω → A →+ UnitAddCircle) (x : A) : ℂ :=
  ∫ w, dyadicPhase (χ w) x ∂μ

theorem measurable_moment_phase (χ : Ω → A →+ UnitAddCircle)
    (hm : ∀ x, Measurable (fun w => χ w x)) (x : A) : Measurable (fun w => dyadicPhase (χ w) x) :=
  (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable.comp (hm x)

/-- Fixed-unit rotation *inside the integral*, by equality of the pushforward laws.
No invariance of a single individual character is asserted. -/
theorem momentCoeff_mul_unit (μ : Measure Ω) (χ : Ω → A →+ UnitAddCircle)
    (hm : ∀ x, Measurable (fun w => χ w x)) (hr : MomentRotationInvariant μ χ)
    (a u : A) (hu : ‖(u:ℂ)‖=1) : momentCoeff μ χ (a*u) = momentCoeff μ χ a := by
  let E (b : A → UnitAddCircle) : ℂ := AddCircle.toCircle (b a)
  have hE : Measurable E := (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable.comp (measurable_pi_apply a)
  calc momentCoeff μ χ (a*u) = ∫ b, E b ∂(Measure.map (fun w (x : A) => χ w (x*u)) μ) :=
         (integral_map (measurable_pi_lambda _ (fun x => hm (x*u))).aemeasurable hE.aestronglyMeasurable).symm
       _ = ∫ b, E b ∂(Measure.map (fun w (x : A) => χ w x) μ) := by rw [hr u hu]
       _ = momentCoeff μ χ a := integral_map (measurable_pi_lambda _ hm).aemeasurable hE.aestronglyMeasurable

lemma momentCoeff_zero (μ : Measure Ω) [IsProbabilityMeasure μ] (χ : Ω → A →+ UnitAddCircle) :
    momentCoeff μ χ 0 = 1 := by simp [momentCoeff, dyadicPhase]

lemma norm_moment_unit_zpow {u : A} (hu : ‖(u:ℂ)‖=1) (j : ℤ) : ‖((u^j : A):ℂ)‖=1 := by
  change ‖(u:ℂ)^j‖=1
  rw [norm_zpow,hu,one_zpow]

lemma momentCoeff_site (μ : Measure Ω) (χ : Ω → A →+ UnitAddCircle)
    (hm : ∀ x, Measurable (fun w => χ w x)) (hr : MomentRotationInvariant μ χ)
    (x z : A) (hu : ‖(z:ℂ)‖=1) (j : ℕ) : momentCoeff μ χ (momentSite x z j) = momentCoeff μ χ x :=
  momentCoeff_mul_unit μ χ hm hr x _ (norm_moment_unit_zpow hu _)

/-- For each fixed grid point and balanced pair entry, the coefficient equals the one at
an honest polynomial evaluation. The pointwise assertion about characters would be false. -/
theorem momentCoeff_arg_at_grid (μ : Measure Ω) (χ : Ω → A →+ UnitAddCircle)
    (hm : ∀ x, Measurable (fun w => χ w x)) (hi : MomentRotationInvariant μ χ) (x : A)
    {p q : ℕ × ℕ} (he : p.1+p.2=q.1+q.2) {m r : ℕ} (hr : r < 2^m) :
    momentCoeff μ χ (momentArg x (momentUnit m r) p q) =
    momentCoeff μ χ ((momentPoly x p q).eval (momentGrid m r)) := by
  obtain ⟨h1,ht⟩ := momentUnit_spec hr
  have hn : momentUnit m r ≠ 0 := by intro h; simp [h] at h1
  rw [momentArg_chebyshev x _ hn _ _ he, ht]
  exact momentCoeff_mul_unit μ χ hm hi _ _ (norm_moment_unit_zpow h1 _)

/-- The positive right-endpoint grid average of a balanced entry converges to its
unordered-diagonal indicator. Uses O2.2 only on the polynomial *after* removing the rotation. -/
theorem moment_entry_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    (χ : Ω → A →+ UnitAddCircle) (hm : ∀ x, Measurable (fun w => χ w x))
    (hi : MomentRotationInvariant μ χ) (hz : ∀ᵐ w ∂μ, dyadicLiftSubgroup (χ w) = ⊥)
    {x : A} (hx : x ≠ 0) {p q : ℕ × ℕ} (he : p.1+p.2=q.1+q.2) :
    Tendsto (fun m : ℕ => 𝔼 r ∈ range (2^m), momentCoeff μ χ (momentArg x (momentUnit m r) p q))
      atTop (𝓝 (if q=p ∨ q=p.swap then 1 else 0)) := by
  split_ifs with h
  · have h0 (z : A) : momentArg x z p q = 0 := by
      rcases h with rfl|rfl <;> simp [momentArg,add_comm]
    have ne (m : ℕ) : (range (2^m)).Nonempty := nonempty_range_iff.mpr (by positivity)
    simpa only [h0, momentCoeff_zero, expect_const (ne _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 1))
  · have lim := dyadic_poly_cancel_integral μ χ hm hz (momentPoly x p q) (momentPoly_pos hx he h)
    exact lim.congr fun m => by
      rw [expect_eq_sum_div_card, card_range, Nat.cast_pow, Nat.cast_ofNat]
      exact congrArg (fun z : ℂ => z / 2^m) (sum_congr rfl fun r hr =>
        (momentCoeff_arg_at_grid μ χ hm hi x he (mem_range.mp hr)).symm)

end
end HNFormal
