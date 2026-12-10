import Submission.E101.Process.Marked

/-! # The competitors for carrier minimization

A competitor is an actual positive whole-row mask of the given drawing on the
*same* base law. A further test at one role gives another such competitor,
not a conditional probability measure or a new ergodic component.
-/
namespace E101.Model
open Process Stationary MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω]
  {μ : Measure Ω} {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

structure RowMask (D : IsDrawing μ gap X) where
  bits : Ω → Keep.Bits
  meas : Measurable bits
  equivariant : ∀ g : Cell, ∀ᵐ z ∂μ, bits (g +ᵥ z) = Keep.shift g (bits z)
  live : ∀ᵐ z ∂μ, ∀ p, bits z p = true → (X z).live p = true
  active : 0 < ∫ z, Keep.score (bits z) ∂μ

namespace RowMask
variable {D : IsDrawing μ gap X} (H : RowMask D)

abbrev Y (z : Ω) := (X z).mask (H.bits z)

theorem drawing : IsDrawing μ gap H.Y := D.mask H.meas H.equivariant H.live H.active

abbrev marks (M : StaticMarks μ X A) := M.mask H.bits

def full (D : IsDrawing μ gap X) : RowMask D where
  bits z := (X z).live
  meas := measurable_pi_lambda _ fun p => (Code.continuous_live p).measurable.comp D.measurable
  equivariant g := (D.equivariant g).mono fun z h => by rw [h]; rfl
  live := .of_forall fun _ _ h => h
  active := D.active

theorem affine (M : StaticMarks μ X A) {b : ℕ} {φ : ∀ i, A i → FitLaw.Coeff b}
    (h : M.AffineOnRows φ) : (H.marks M).AffineOnRows φ :=
  h.mono fun _ hz hl => hz (Code.mask_live_iff.mp hl).2

variable [MeasurableConstVAdd Cell Ω] (M : StaticMarks μ X A)

/-- A submask cannot create mass on an old null mark set. Compare the two
root restrictions, not the two choices of first representative of a wire. -/
theorem rho_ac_of_sub (K : RowMask D) (sub : liveEvent K.Y 0 ⊆ liveEvent H.Y 0) (i : Role) :
    (K.marks M).rho K.drawing i ≪ (H.marks M).rho H.drawing i :=
  ((K.marks M).single_ac K.drawing i).trans <|
    (Measure.map_mono (μ.restrict_mono_set sub) (M.measurable_code i)).absolutelyContinuous.trans
      ((H.marks M).code_ac_rho H.drawing i)

/-- A fixed Borel mark test with nonzero retained strip mass has positive
true-root load. Its bit is tested on live rows only (padding need not shift).
The new bit is already a mask of the original `X`. -/
theorem exists_select (i : Role) {s : Set (A i)} (hs : MeasurableSet s)
    (pos : (H.marks M).rho H.drawing i s ≠ 0) : ∃ K : RowMask D,
    ∀ z p, (K.Y z).live p = true ↔ (H.Y z).live p = true ∧ M.mark z p i ∈ s := by
  let E (p : Cell) := liveEvent H.Y p ∩ (fun z => M.mark z p i) ⁻¹' s
  have mE p : MeasurableSet (E p) := (measurableSet_liveEvent H.drawing.measurable p).inter
    (hs.preimage (M.measurable_mark p i))
  have mass : μ (E 0) ≠ 0 := by
    have h := mt ((H.marks M).single_ac H.drawing i (s := s)) pos
    change (rowMeasure μ H.Y).map (M.code i) s ≠ 0 at h
    rw [Measure.map_apply (M.measurable_code i) hs, rowMeasure,
      Measure.restrict_apply (hs.preimage (M.measurable_code i)), inter_comm] at h
    exact h
  have fin : μ (E 0) < ∞ := by
    have a := H.drawing.active
    rw [integral_liveAtZero_eq H.drawing.measurable,measureReal_def] at a
    exact (measure_mono inter_subset_left).trans_lt (ENNReal.toReal_pos_iff.mp a).2
  let keep (z : Ω) (p : Cell) := decide (z ∈ E p)
  have mk : Measurable keep := measurable_pi_lambda _ fun p =>
    Measurable.ite (mE p) measurable_const measurable_const
  have he (g : Cell) : ∀ᵐ z ∂μ, keep (g +ᵥ z) = Keep.shift g (keep z) := by
    filter_upwards [H.drawing.equivariant g, (H.marks M).covariant g] with z hx hm
    funext p; apply Bool.eq_iff_iff.mpr
    simp only [keep,Keep.shift_apply,decide_eq_true_eq]
    change ((H.Y (g +ᵥ z)).live p = true ∧ _) ↔ ((H.Y z).live (g+p) = true ∧ _)
    rw [hx,Code.shift_live]
    apply and_congr_right; intro hl
    exact Iff.of_eq (congrArg (· ∈ s) (hm p i hl))
  have hl z p (h : keep z p = true) : (X z).live p = true :=
    (Code.mask_live_iff.mp (of_decide_eq_true h : z ∈ E p).1).2
  have score : 0 < ∫ z, Keep.score (keep z) ∂μ := by
    rw [Keep.integral_score_eq_real mk,measureReal_def]
    simpa only [keep,decide_eq_true_eq,ofPred_mem_eq] using ENNReal.toReal_pos mass fin.ne
  refine ⟨⟨keep,mk,he,.of_forall hl,score⟩,fun z p => ?_⟩
  change (keep z p && (X z).live p) = true ↔ z ∈ E p
  exact ⟨fun h => of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, fun h =>
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true h,hl z p (decide_eq_true h)⟩⟩

end RowMask
end
end E101.Model
