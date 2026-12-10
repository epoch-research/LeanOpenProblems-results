import Submission.E101.Stationary.CrossWeak
import Submission.E101.Stationary.CrossKernel

/-! # Actual mark measures on half-open squares

`IsStripKernel` does not require an s-finite *kernel*. We use the actual
sample product (`CrossKernel` gives its a.e. measurability). Finiteness here
is pathwise only; `CrossMean` will establish finite first moments.
-/

namespace E101.Stationary
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

def crossSquare (r : ℝ) : Set CrossPlane := Ico 0 r ×ˢ Ico 0 r

theorem measurableSet_crossSquare (r : ℝ) : MeasurableSet (crossSquare r) := measurableSet_Ico.prod measurableSet_Ico

theorem crossSquare_bounded (r : ℝ) : ∃ D : ℝ, ∀ q ∈ crossSquare r, |q.1|+|q.2| < D := by
  refine ⟨r+r, ?_⟩; rintro q ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  rw [abs_of_nonneg h₁, abs_of_nonneg h₃]; linarith

theorem crossWindow_unit : CrossWindow (crossSquare 1) := by
  refine ⟨measurableSet_crossSquare _, crossSquare_bounded _, ?_⟩
  rw [crossSquare, frontier_prod_eq, Measure.volume_eq_prod]
  have hh : (volume : Measure ℝ) {0, 1} = 0 := ((Set.finite_singleton 1).insert 0).measure_zero _
  apply measure_union_null <;> simp [hh, frontier_Ico (zero_lt_one : (0:ℝ) < 1)]

@[simp] theorem volume_crossSquare_one : volume (crossSquare 1) = 1 := by
  simp [crossSquare, Measure.volume_eq_prod ℝ ℝ, Real.volume_Ico]

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {v : A → ℝ} {w : B → ℝ}

/-- Project onto the marks only after restricting to the indicated half-open square. -/
def squareMarks (r : ℝ) (c : Measure (MarkedCross A B)) : Measure (A × B) :=
  (c.restrict (Prod.fst ⁻¹' crossSquare r)).map Prod.snd

theorem squareMarks_apply (r : ℝ) (c : Measure (MarkedCross A B)) {T : Set (A × B)} (hT : MeasurableSet T) :
    squareMarks r c T = c (crossSquare r ×ˢ T) := by
  rw [squareMarks, Measure.map_apply measurable_snd hT, Measure.restrict_apply (hT.preimage measurable_snd)]
  congr 1; ext p; exact and_comm

theorem empiricalCross_unit (m : Measure (ℝ × A)) (n : Measure (ℝ × B)) {R : ℝ} (hR : 0 < R)
    {T : Set (A × B)} (hT : MeasurableSet T) :
    (empiricalCross v w m n R).real (crossSquare 1 ×ˢ T) =
    (R*R)⁻¹ * (crossing v w m n).real (crossSquare R ×ˢ T) := by
  have he : crossScale R ⁻¹' (crossSquare 1 ×ˢ T) = crossSquare R ×ˢ T := by
    ext p
    simp only [mem_preimage, crossScale, crossSquare, mem_prod, mem_Ico, le_div_iff₀ hR, div_lt_iff₀ hR, zero_mul, one_mul]
  rw [measureReal_def, empiricalCross, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_crossScale _) ((measurableSet_crossSquare _).prod hT),
    he, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le), measureReal_def, mul_inv_rev, sq]

variable [AddAction (ℤ × ℤ) Ω] {μ : Measure Ω} {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)}
  (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w) (sep : Transverse v w)

include K L

/-- The actual mark-valued square measure is a.e. measurable even though the input kernels
need not be finite kernels or globally s-finite kernels. -/
theorem IsStripKernel.aemeasurable_squareMarks (r : ℝ) :
    AEMeasurable (fun x => squareMarks r (crossing v w (ν x) (κ x))) μ := by
  have hm : Measurable (squareMarks (A := A) (B := B) r) := by
    apply Measure.measurable_of_measurable_coe; intro T hT
    simp only [squareMarks_apply _ _ hT]; exact Measure.measurable_coe ((measurableSet_crossSquare _).prod hT)
  exact hm.comp_aemeasurable (K.aemeasurable_crossing L)

include sep in
theorem IsStripKernel.ae_square_finite : ∀ᵐ x ∂μ, ∀ r : ℝ, ∀ T : Set (A × B),
    crossing v w (ν x) (κ x) (crossSquare r ×ˢ T) < ∞ := by
  filter_upwards [K.ae_locallyFinite,L.ae_locallyFinite] with x hx hy r T
  let _ := sigmaFinite_of_offsetSlab hy
  obtain ⟨D,hD⟩ := crossSquare_bounded r
  refine (measure_mono (prod_mono (Subset.refl (crossSquare r)) (subset_univ T))).trans_lt ?_
  rw [crossing, prod_univ, Measure.map_apply (measurable_crossMap K.measurable_speed L.measurable_speed) ((measurableSet_crossSquare _).preimage measurable_fst)]
  exact (measure_mono (cross_preimage_subset K.speed_bound L.speed_bound sep hD)).trans_lt
    ((Measure.prod_prod _ _).trans_lt (ENNReal.mul_lt_top (hx _ _) (hy _ _)))

end
end E101.Stationary
