import Submission.HN.MomentLaw

/-! The zero branch is an invariant measurable event in the *joint coordinate law*.
This lets one apply O3 to an unnormalized restriction of the original finite spectral law. -/
namespace HNFormal
open HNAudit MeasureTheory Set
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual zero-branch event on the sample space. -/
def momentZeroBranch (χ : Ω → A →+ UnitAddCircle) : Set Ω := {w | dyadicLiftSubgroup (χ w) = ⊥}

/-- O2.1's boundedness test extends to the entire coordinate space. -/
private def liftTest (f : A → UnitAddCircle) (a : A) : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, (2:ℝ)^m * ‖f (a/2^m)‖ ≤ C

private def zeroTest (f : A → UnitAddCircle) : Prop := ∀ a, liftTest f a → a = 0

private lemma measurable_zeroTest : Measurable zeroTest := by
  have hcount : (A : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.mp
  let : Countable A := hcount.to_subtype
  apply Measurable.forall
  intro a
  apply Measurable.imp _ measurable_const
  exact Measurable.exists fun C : ℕ => Measurable.forall fun m : ℕ => measurableSet_setOfPred.mp
    (measurableSet_le (measurable_const.mul (measurable_pi_apply (a/2^m)).norm) measurable_const)

private lemma zeroTest_character (χ : A →+ UnitAddCircle) :
    zeroTest (fun a => χ a) ↔ dyadicLiftSubgroup χ = ⊥ := by
  simp only [zeroTest, liftTest, ← mem_dyadicLiftSubgroup_iff, AddSubgroup.eq_bot_iff_forall]

private lemma zeroTest_rotate (f : A → UnitAddCircle) {u : A} (hu : u ≠ 0) :
    zeroTest (fun a => f (a*u)) ↔ zeroTest f := by
  have pull (a : A) : liftTest (fun y => f (y*u)) a ↔ liftTest f (a*u) := by
    simp only [liftTest, div_mul_eq_mul_div]
  constructor
  · intro h a ha
    have : a/u=0 := h _ ((pull _).mpr (by rwa [div_mul_cancel₀ _ hu]))
    rw [← div_mul_cancel₀ a hu, this,zero_mul]
  · intro h a ha
    exact (mul_eq_zero.mp (h _ ((pull _).mp ha))).resolve_right hu

/-- Measurability on the sample space requires only coordinate measurability. -/
theorem measurableSet_momentZeroBranch (χ : Ω → A →+ UnitAddCircle)
    (hm : ∀ a, Measurable (fun w => χ w a)) : MeasurableSet (momentZeroBranch χ) := by
  have e : momentZeroBranch χ = (fun w (a:A) => χ w a) ⁻¹' {f | zeroTest f} :=
    Set.ext fun w => (zeroTest_character (χ w)).symm
  rw [e]; exact measurable_zeroTest.setOf.preimage (measurable_pi_lambda _ hm)

/-- Restricting to the zero branch preserves joint rotation invariance, including when
the branch has zero mass. No action on the sample space is required. -/
theorem MomentRotationInvariant.restrict_zeroBranch {μ : Measure Ω} {χ : Ω → A →+ UnitAddCircle}
    (hi : MomentRotationInvariant μ χ) (hm : ∀ a, Measurable (fun w => χ w a)) :
    MomentRotationInvariant (μ.restrict (momentZeroBranch χ)) χ := by
  intro u hu
  have hn : u ≠ 0 := by rintro rfl; simp at hu
  let f (w : Ω) (a : A) := χ w a
  let g (w : Ω) (a : A) := χ w (a*u)
  let E := {b | zeroTest b}
  have hf : Measurable f := measurable_pi_lambda _ hm
  have hg : Measurable g := measurable_pi_lambda _ (fun a => hm (a*u))
  have ef : f ⁻¹' E = momentZeroBranch χ := Set.ext fun w => zeroTest_character (χ w)
  have eg : g ⁻¹' E = momentZeroBranch χ := Set.ext fun w =>
    (zeroTest_rotate (f w) hn).trans (zeroTest_character (χ w))
  change Measure.map g _ = Measure.map f _
  rw [← eg, ← Measure.restrict_map hg measurable_zeroTest.setOf,
    show Measure.map g μ = Measure.map f μ from hi u hu, Measure.restrict_map hf measurable_zeroTest.setOf, ef,eg]

end
end HNFormal
