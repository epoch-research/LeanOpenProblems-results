import Submission.HN.ArchLift
import Submission.HN.ArchForm
import Submission.HN.Moment

/-! # O1/O2 on the concrete moment dual

For a finite law on the dual invariant under rotations of the algebraic plane,
the part outside `momentZeroBranch` consists almost surely of restrictions of
usual real-linear plane characters. The frequencies and their extensions to
all complex sites have measurable evaluations. The residual part is exactly
the event used by `MomentDual.residual_fourier_eq_zero` in O3.
-/
namespace HNFormal.MomentDual
open HNAudit MeasureTheory Set
noncomputable section

/-- The candidate archimedean character, defined on the whole complex plane,
with frequencies recovered measurably from the sample. -/
def archExtension (f : MomentDual) (z : ℂ) : UnitAddCircle :=
  ↑(z.re * f.liftForm 1 + z.im * f.liftForm planeI)

theorem continuous_archExtension (f : MomentDual) : Continuous f.archExtension :=
  (AddCircle.continuous_mk' (1:ℝ)).comp
    ((Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const))

theorem measurable_archExtension : Measurable fun p : MomentDual × ℂ => p.1.archExtension p.2 :=
  (AddCircle.continuous_mk' (1:ℝ)).measurable.comp
    (((Complex.continuous_re.measurable.comp measurable_snd).mul ((measurable_liftValue 1).comp measurable_fst)).add
     ((Complex.continuous_im.measurable.comp measurable_snd).mul ((measurable_liftValue planeI).comp measurable_fst)))

/-- The ordinary plane character locus, as a predicate on the actual compact dual. -/
def IsRealLinear (f : MomentDual) : Prop :=
  ∃ a b : ℝ, ∀ z : A, f.val z = (↑(a*(z:ℂ).re + b*(z:ℂ).im) : UnitAddCircle)

private def coordinateForm (a b : ℝ) : A →+ ℝ where
  toFun z := a*(z:ℂ).re + b*(z:ℂ).im
  map_zero' := by simp
  map_add' x y := by
    change a*((x:ℂ)+(y:ℂ)).re + b*((x:ℂ)+(y:ℂ)).im = _
    rw [Complex.add_re, Complex.add_im]; ring

/-- A deterministic Borel test for the ordinary character locus using the
canonical lift, without projecting an arbitrary Borel subset of a product. -/
theorem isRealLinear_iff (f : MomentDual) : f.IsRealLinear ↔ ∀ z : A, f.val z = f.archExtension z := by
  constructor
  · rintro ⟨a,b,h⟩
    let L := coordinateForm a b
    have hL (z : A) : ((L z : ℝ) : UnitAddCircle) = f.val z := (h z).symm
    have ht := liftGroup_top_of_real_lift f L hL
    have he := ((liftGroup_top_iff_existsUnique_real_lift f).mp ht).unique (coe_liftForm_of_top f ht) hL
    intro z
    simpa only [archExtension, he, L, coordinateForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      IntermediateField.coe_one, Complex.one_re, Complex.one_im, planeI, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, zero_add, add_zero, mul_comm] using h z
  · intro h
    exact ⟨f.liftForm 1,f.liftForm planeI, fun z => by simpa only [archExtension,mul_comm] using h z⟩

theorem measurableSet_isRealLinear : MeasurableSet {f : MomentDual | f.IsRealLinear} := by
  simp_rw [isRealLinear_iff, ofPred_forall]
  apply MeasurableSet.iInter; intro z
  exact measurableSet_eq_fun (measurable_eval _) (measurable_archExtension.comp (measurable_id.prodMk measurable_const))

variable (μ : Measure MomentDual) [IsFiniteMeasure μ]
    (hi : ∀ u : A, ‖(u:ℂ)‖ = 1 → μ.map (rotate u) = μ)
include hi

theorem ae_liftForm_realLinear : ∀ᵐ f ∂μ, ∀ z : A,
    f.liftForm z = (z:ℂ).re * f.liftForm 1 + (z:ℂ).im * f.liftForm planeI :=
  archForm_rigidity μ liftForm measurable_liftValue (liftForm_stationary hi)

/-- The explicit classification with a canonical measurable pair of frequencies. -/
theorem ae_liftGroup_bot_or_archExtension : ∀ᵐ f ∂μ, f.liftGroup = ⊥ ∨
    (f.liftGroup = ⊤ ∧ ∀ z : A, f.val z = f.archExtension z) := by
  filter_upwards [ae_liftGroup_bot_or_top μ hi, ae_liftForm_realLinear μ hi] with f hd hf
  rcases hd with hb | ht
  · exact Or.inl hb
  · refine Or.inr ⟨ht, fun z => ?_⟩
    rw [← coe_liftForm_of_top f ht z, hf z]; rfl

/-- **O1/O2 for the actual finite spectral law on `MomentDual`.**
No assumption of a real lift, continuity, or positive branch mass. The circle
is written in turns, so the right-hand side is the usual exponential character. -/
theorem ae_zero_or_realLinear : ∀ᵐ f ∂μ, dyadicLiftSubgroup f.toCharacter = ⊥ ∨
    ∃ a b : ℝ, ∀ z : A, f.val z = (↑(a*(z:ℂ).re + b*(z:ℂ).im) : UnitAddCircle) := by
  filter_upwards [ae_liftGroup_bot_or_archExtension μ hi] with f h
  rcases h with h|⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨f.liftForm 1,f.liftForm planeI,fun z => by simpa only [archExtension,mul_comm] using h z⟩

/-- **O4 branch interface.** On the unnormalized restriction to the complement
of precisely O3's Borel zero event, the jointly measurable extension agrees at
*every algebraic site simultaneously*. This also covers a branch of zero mass. -/
theorem ae_eq_archExtension_restrict_nonzeroBranch :
    ∀ᵐ f ∂μ.restrict (momentZeroBranch toCharacter)ᶜ, ∀ z : A, f.val z = f.archExtension z := by
  apply (ae_restrict_iff' (measurableSet_momentZeroBranch toCharacter measurable_eval).compl).mpr
  filter_upwards [ae_liftGroup_bot_or_archExtension μ hi] with f h
  exact fun hn => (h.resolve_left hn).2

/-- **O4 continuity API.** This is the subtype topology inherited from `ℂ`,
not a discrete topology on the character's domain. -/
theorem ae_continuous_restrict_nonzeroBranch :
    ∀ᵐ f ∂μ.restrict (momentZeroBranch toCharacter)ᶜ, Continuous f.val := by
  filter_upwards [ae_eq_archExtension_restrict_nonzeroBranch μ hi] with f hf
  exact (continuous_congr hf).mpr (f.continuous_archExtension.comp continuous_subtype_val)

theorem ae_continuous_of_liftGroup_ne_bot : ∀ᵐ f ∂μ, f.liftGroup ≠ ⊥ → Continuous f.val :=
  (ae_restrict_iff' (measurableSet_momentZeroBranch toCharacter measurable_eval).compl).mp
    (ae_continuous_restrict_nonzeroBranch μ hi)

/-- The complex-valued multiplier used by the spectral model is continuous too. -/
theorem ae_continuous_phase_restrict_nonzeroBranch :
    ∀ᵐ f ∂μ.restrict (momentZeroBranch toCharacter)ᶜ, Continuous fun z : A => (AddCircle.toCircle (f.val z) : ℂ) := by
  filter_upwards [ae_continuous_restrict_nonzeroBranch μ hi] with f hf
  exact (AddCircle.continuous_toCircle.comp hf).subtype_val

/-- The two spectral inputs to O4 together, on complementary restrictions of
the *same finite law*, with no normalization or additional branch hypotheses. -/
theorem arch_residual_split :
    (∀ᵐ f ∂μ.restrict (momentZeroBranch toCharacter)ᶜ, Continuous f.val) ∧
    (∀ x : A, x ≠ 0 → (∫ f in momentZeroBranch toCharacter,
      (AddCircle.toCircle (f.val x) : ℂ) ∂μ) = 0) :=
  ⟨ae_continuous_restrict_nonzeroBranch μ hi, fun _ hx => residual_fourier_eq_zero μ hi hx⟩

end
end HNFormal.MomentDual
