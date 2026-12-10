import Submission.E101.Process.EncodeBasic

/-! # Uniform lattice origins for an actual finite sample

The law is a mixture over **origins**, not a uniform measure on the image
set of codes (which would lose multiplicities). `rootWindow L` is exactly
`[-L-2,L+2]² ∩ ℤ²`. `integral_rootLaw` reduces any real observation to a
normalized finite sum. Every site contributes exactly once at the root.
-/
namespace E101.Process
open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- The exact one-dimensional axis used for both origin coordinates. -/
def rootAxis (L : ℕ) : Finset ℤ := Icc (-(L : ℤ)-2) ((L : ℤ)+2)

def rootWindow (L : ℕ) : Finset Cell := rootAxis L ×ˢ rootAxis L

@[simp] theorem rootAxis_card (L : ℕ) : (rootAxis L).card = 2*L+5 := by
  rw [rootAxis, Int.card_Icc]; omega

@[simp] theorem rootWindow_card (L : ℕ) : (rootWindow L).card = (2*L+5)^2 := by
  rw [rootWindow, card_product, rootAxis_card, sq]

theorem rootWindow_nonempty (L : ℕ) : (rootWindow L).Nonempty := by
  rw [← card_pos, rootWindow_card]; positivity

theorem rootWindow_card_bounds {L : ℕ} (hL : 1 ≤ L) :
    L^2 ≤ (rootWindow L).card ∧ (rootWindow L).card ≤ 49*L^2 := by
  rw [rootWindow_card]
  exact ⟨Nat.pow_le_pow_left (by omega) 2, (Nat.pow_le_pow_left (by omega : 2*L+5 ≤ 7*L) 2).trans_eq (by ring)⟩

/-- Normalized sum, with the equal weight attached to each lattice origin. -/
def rootMean (L : ℕ) (f : Cell → ℝ) : ℝ := (∑ g ∈ rootWindow L, f g) / (rootWindow L).card

variable {gap c B : ℝ} (S : Restart.Sample gap c B)

def sampleMean (F : Code → ℝ) : ℝ := rootMean S.L (fun g => F (rootCode S g))

/-- The finite rooted probability law, including repeated atoms with their
correct multiplicities. -/
def rootLaw : ProbabilityMeasure Code :=
  ⟨((rootWindow S.L).card : ℝ≥0∞)⁻¹ • ∑ g ∈ rootWindow S.L, Measure.dirac (rootCode S g), ⟨by
    simp only [Measure.smul_apply, Measure.finsetSum_apply, measure_univ, sum_const, nsmul_eq_mul,
      mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (rootWindow_nonempty S.L).card_pos.ne') (by finiteness)⟩⟩

private theorem codeSingle : MeasurableSingletonClass Code := by
  let : MeasurableSingletonClass Tile := inferInstance
  let : MeasurableSingletonClass (Cell → Tile) := Pi.instMeasurableSingletonClass (X := fun _ : Cell => Tile)
  exact Prod.instMeasurableSingletonClass

theorem integral_rootLaw (F : Code → ℝ) : ∫ x, F x ∂(rootLaw S : Measure Code) = sampleMean S F := by
  let : MeasurableSingletonClass Code := codeSingle
  rw [rootLaw, ProbabilityMeasure.coe_mk, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, sampleMean,
      rootMean, div_eq_inv_mul]
  · exact fun _ _ => integrable_dirac (by finiteness)

/-- Evaluate an event by counting its origins, not its distinct atoms. -/
theorem rootLaw_apply (A : Set Code) : (rootLaw S : Measure Code) A =
    (((rootWindow S.L).filter (fun g => rootCode S g ∈ A)).card : ℝ≥0∞) / (rootWindow S.L).card := by
  let : MeasurableSingletonClass Code := codeSingle
  simp only [rootLaw, ProbabilityMeasure.coe_mk, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, sum_boole, smul_eq_mul, ENNReal.div_eq_inv_mul]

theorem rootLaw_real_apply (A : Set Code) : (rootLaw S : Measure Code).real A =
    rootMean S.L (fun g => if rootCode S g ∈ A then 1 else 0) := by
  rw [Measure.real_def, rootLaw_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    rootMean, sum_boole]

/-- The full half-open-cell image fits in the sampling window, including
negative sites and sites on the boundary of the closed source box. -/
theorem siteCell_mem_rootWindow (r : S.R) : siteCell S r ∈ rootWindow S.L := by
  have bd : max |(S.D.pos r).1-0| |(S.D.pos r).2-0| ≤ (S.L : ℝ)/2 := S.good.box r
  simp only [sub_zero] at bd
  have axis {z : ℝ} (hz : |z| ≤ (S.L : ℝ)/2) : ⌊z⌋ ∈ rootAxis S.L := by
    obtain ⟨lo,hi⟩ := abs_le.mp hz
    apply mem_Icc.mpr
    constructor
    · apply Int.le_floor.2
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) S.L]
    · have upper : (⌊z⌋ : ℝ) ≤ (S.L : ℝ)+2 := by linarith [Int.floor_le z, Nat.cast_nonneg (α := ℝ) S.L]
      exact_mod_cast upper
  exact mem_product.2 ⟨axis ((le_max_left ..).trans bd), axis ((le_max_right ..).trans bd)⟩

/-- The root is live at precisely the origins in the image of the row set. -/
theorem rootWindow_live_filter :
    (rootWindow S.L).filter (fun g => (rootCode S g).live 0 = true) = univ.image (siteCell S) := by
  ext g
  simp only [mem_filter, root_live_iff, add_zero, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
  rintro ⟨r,rfl⟩; exact siteCell_mem_rootWindow S r

/-- Exactly one rooted occurrence of every true site. -/
theorem rootWindow_live_card : ((rootWindow S.L).filter (fun g => (rootCode S g).live 0 = true)).card =
    Fintype.card S.R := by rw [rootWindow_live_filter, card_image_of_injective _ (siteCell_injective S), card_univ]

def liveAtZero (x : Code) : ℝ := if x.live 0 = true then 1 else 0

theorem continuous_liveAtZero : Continuous liveAtZero := by
  let f (b : Bool) : ℝ := if b = true then 1 else 0
  have h : Continuous (fun x : Code => x.live 0) := by unfold Code.live; fun_prop
  exact (continuous_of_discreteTopology : Continuous f).comp h

theorem sampleMean_live_exact : sampleMean S liveAtZero = (Fintype.card S.R : ℝ) / (rootWindow S.L).card := by
  simp only [sampleMean, rootMean, liveAtZero, sum_boole, rootWindow_live_card]

/-- Explicit absolute constant independent of side length. -/
theorem sampleMean_live_lower : c / 49 ≤ sampleMean S liveAtZero := by
  rw [sampleMean_live_exact]
  have hN : 0 < ((rootWindow S.L).card : ℝ) := by exact_mod_cast (rootWindow_nonempty S.L).card_pos
  by_cases hc : 0 ≤ c
  · rw [div_le_div_iff₀ (by norm_num) hN]
    have hcN : ((rootWindow S.L).card : ℝ) ≤ 49*(S.L : ℝ)^2 := by
      exact_mod_cast (rootWindow_card_bounds S.good.one_le).2
    calc
      _ ≤ c * (49*(S.L : ℝ)^2) := mul_le_mul_of_nonneg_left hcN hc
      _ = (c*(S.L : ℝ)^2)*49 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right S.good.rows (by norm_num)
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (by norm_num)).trans (by positivity)

theorem integral_rootLaw_live_lower : c / 49 ≤ ∫ x, liveAtZero x ∂(rootLaw S : Measure Code) := by
  rw [integral_rootLaw]; exact sampleMean_live_lower S

theorem rootLaw_live_lower : c / 49 ≤ (rootLaw S : Measure Code).real {x | x.live 0 = true} := by
  rw [rootLaw_real_apply]
  apply (sampleMean_live_lower S).trans_eq
  unfold sampleMean; congr 1; funext g
  by_cases h : (rootCode S g).live 0 = true <;> simp [liveAtZero, h]

end
end E101.Process
