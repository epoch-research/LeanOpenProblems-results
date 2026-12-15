import Submission.GMSpatial
import Submission.Resonance
import Submission.PSModel
import Submission.PSLift
import Submission.PSCompare
import Submission.PSFamily
import Submission.PSSmooth
import Submission.PSAgg

/-! # The Gram lower bound for structured functions -/
noncomputable section
namespace E773
open Filter GM

private theorem gram_error {n : ℕ} (hn : 0 < n) (V : Field2) (x y a : ℂ) :
    max (1/3362 * ‖x‖^2 * ‖y‖^2 - a.re) 0 ≤
      ‖x*y - lattice n V‖^2 + ‖a - GM.inn n V V‖ := by
  refine max_le ?_ (by positivity)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (x*y) (lattice n V)) 2
  have hu : ‖x*y‖^2 ≤ 2 * ‖x*y - lattice n V‖^2 + 2 * ‖lattice n V‖^2 := by
    nlinarith only [h,sq_nonneg (‖x*y - lattice n V‖ - ‖lattice n V‖)]
  have hr := Complex.re_le_norm (GM.inn n V V - a)
  rw [Complex.sub_re, norm_sub_rev] at hr
  rw [norm_mul x y, mul_pow] at hu
  linarith only [hu,hr,lattice_cs hn V,sq_nonneg ‖x*y - lattice n V‖]

variable [Scale]

/-- Project each resonant packet pair in the plane to obtain a positive form.
Common radial phases disappear because the rotations preserve the sum of squares. -/
theorem gram_lattice {W : Weights} (hw : BddW W) (hs : ∀ᶠ i in U, SymWeight (W i))
    (ha : Angular W) : Gram W (1/3362) := by
  have hm := modelMean radialLift mean_resonance radial_mean spatialMean
  have hg := modelGram radialLift (resonance hw) radial_resonance (spatialGram hw ha)
  have hap := gramApprox (gramFamily (resonance hw) mean_resonance canModel hm hg)
  intro g f hG hF
  obtain ⟨P,hP,hμ,hb⟩ := smoothExpansion hw hs g f hG hF
  obtain ⟨V,hν,hc⟩ := hap P hP
  have he := hμ.trans hν
  have hd := hb.trans hc
  unfold Close at he hd
  apply ((he.pow (by decide : 0 < 2)).add hd).mono (val_nonneg (fun _ => le_max_right _ _))
  exact vle.mpr (N_pos.mono fun i hi => gram_error hi (V i) _ _ _)

theorem exists_gram : ∃ (W : Weights) (c : ℝ), BddW W ∧ (∀ᶠ i in U, SymWeight (W i)) ∧
    0 < c ∧ Gram W c := by
  obtain ⟨W,hw,hs,ha⟩ := sampling
  exact ⟨W,1/3362,hw,hs,by norm_num,gram_lattice hw hs ha⟩

end E773
