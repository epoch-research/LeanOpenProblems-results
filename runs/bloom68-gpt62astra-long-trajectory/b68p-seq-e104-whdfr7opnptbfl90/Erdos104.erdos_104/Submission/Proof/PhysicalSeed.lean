import Submission.Proof.PhysicalSeedClient
import Submission.Proof.PhysicalSeedRationalRows

/-! # Physical seed front end for the collapsing-template obstruction

`Audit104.PhysicalSeed.physical_front_end` starts with
`Patterns.DenseCollapsingTemplates`. The parent and admissible cut, surviving
bar gauge, and physical derivation work for all seed exponents. `Result`
retains both the field-free input and one calibrated MatchedSlice model.

`Programs.rows_from_Q` exhibits the rational rows behind the Gaussian display;
`Programs.seed_eq` is an upstairs seed identity; `Programs.first_jet_wall`
works for every function-field wall on this same model. -/
namespace Audit104.PhysicalSeed.Result
noncomputable section
open HeightCalibrate Physical Reading MatchedSlice Nonstationary MvPolynomial
open scoped Classical ComplexConjugate Audit104.MatchedSlice Audit104.JetDeform Audit104.SliceLine
variable {scale : ℝ} {W : Located scale} {B r : ℕ} {P : Parent W.slots B} {o : W.table.sites}
variable {δ : Derivation ℚ ℂ ℂ} (Z : Result W P o r δ)

private theorem bought_in_pool : Z.seeds ⊆ W.table.pins := by
  apply Z.coords.survive.trans
  rw [← restrict_pins W.slots]; apply W.table.used_subset
  intro z h; obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h; exact e.property

private theorem old_column (p : Z.seeds) : ∃ i : Fin W.q, W.jet.cpin i = p := by
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (W.pins (Z.bought_in_pool p.property)); exact ⟨i,hi⟩

/-- The variable list injects into the original labelled RealJet table. Two
axes of one purchased pin are distinct entries, not distinct physical pins. -/
def seedIndex : Fin (arity Z.seeds) ↪ (Fin W.q × Bool) where
  toFun j := ((Z.old_column (labels Z.seeds j).1).choose,(labels Z.seeds j).2)
  inj' := by
    intro i j eq; apply (labels Z.seeds).injective; apply Prod.ext
    · apply Subtype.ext
      exact (Z.old_column _).choose_spec.symm.trans ((congrArg W.jet.cpin (congrArg Prod.fst eq)).trans (Z.old_column _).choose_spec)
    · exact congrArg (@Prod.snd (Fin W.q) Bool) eq

theorem seed_column (j : Fin (arity Z.seeds)) : W.jet.cpin (Z.seedIndex j).1 = (labels Z.seeds j).1 :=
  (Z.old_column _).choose_spec

theorem seed_input (j : Fin (arity Z.seeds)) : Programs.tuple (S := Z.seeds) (A := W.slots) (o := o) j =
    (SeedAmplify.xy (pose W.slots o (W.jet.cpin (Z.seedIndex j).1)) (Z.seedIndex j).2 : ℂ) := by
  rw [Z.seed_column]; rfl

/-- Both split velocities, in the subring of the matched ordinary reading.
The minus velocity is justified by extension of the one real derivation. -/
theorem split_first_jet (extD : ∀ z, δ z = complexVelocity W.jet.D z) :
    let clock := Z.model.dt; let vel := complexVelocity W.jet.D
    (∀ p ∈ used W.slots.slots (remaining P), let a := pose W.slots o p
      ∃ v : Pt Z.G.reg, (v.x : Z.model.field) = clock (Z.G.pin p).x ∧ (v.y : Z.model.field) = clock (Z.G.pin p).y ∧
        Z.G.atMark v.x = vel a ∧ Z.G.atMark v.y = conj (vel a)) ∧
    ∀ e ∈ remaining P, let a := pose W.slots o e
      ∃ v : Pt Z.G.reg, (v.x : Z.model.field) = clock (Z.G.site e).x ∧ (v.y : Z.model.field) = clock (Z.G.site e).y ∧
        Z.G.atMark v.x = vel a ∧ Z.G.atMark v.y = conj (vel a) := by
  constructor
  · intro p hp; simpa only [placedPin,if_pos hp,JetDeform.overAlgebraicConstants_apply,extD,complexVelocity_conj] using
      Z.model.pin_velocity Z.coords.chart p
  · intro e he; simpa only [placedSite,if_pos he,JetDeform.overAlgebraicConstants_apply,extD,complexVelocity_conj] using
      Z.model.site_velocity Z.coords.chart e

/-- Calibration of the literal sliced seeds on a common scale, alongside the
expensive site mass. No assumption about seed labels lying on expensive
marks and no change of function field. -/
theorem synchronized : let O := Z.calibration
    0 < O.J ∧ W.table.pins.card^2 ≤ 4*quantDen B*O.keep.card ∧
    (∀ j, (Height.height ℂ (Z.model.seed j) : ℝ) ≤ heightCost B*O.J) ∧
    ((SeedSeparator.seedDiv ℂ Z.model.seed).degree : ℝ) ≤ arity Z.seeds*(heightCost B*O.J) :=
  ⟨Z.calibration.positive,by simpa only [Slotted.ambient] using Z.calibration.mass,
    Z.coords.cheap_seeds Z.model Z.calibration,Z.seed_divisor⟩

end
end Audit104.PhysicalSeed.Result
