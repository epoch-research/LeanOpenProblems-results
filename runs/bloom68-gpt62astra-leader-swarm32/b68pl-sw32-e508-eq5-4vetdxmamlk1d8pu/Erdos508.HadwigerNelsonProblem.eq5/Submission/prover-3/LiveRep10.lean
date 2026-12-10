import Submission.Live24
import Submission.ColorLaw10

/-! # Hilbert representation of the stationary proper-coloring law -/
noncomputable section
open MeasureTheory
namespace HN
variable {A : Type*} [NormedField A] {k : ℕ}

/-- A coloring induces all the measure-preserving data necessary for the Hilbert argument. -/
theorem Live.exists_colorLawData [Countable A] [Nonempty (Live A k)] :
    ∃ μ : ProbabilityMeasure (Live A k), Nonempty (ColorLawData A k (μ : Measure (Live A k))) := by
  obtain ⟨μ, hs, hr⟩ := invariantLaw (A := A) (k := k)
  exact ⟨μ, ⟨{
    color := Subtype.val
    measurable_color := fun a => ((continuous_apply a).comp continuous_val).measurable
    color_injective := Subtype.val_injective
    proper := fun w => w.property
    shift := Live.shift
    shift_preserving := hs
    shift_eval := fun _ _ _ => rfl
    rotate := Live.rotate
    rotate_preserving := hr
    rotate_eval := fun _ _ _ _ => rfl }⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Equal-length rational lines are related by an isometry fixing the root color indicator. -/
theorem ColorLawData.root_intertwine [CharZero A] (D : ColorLawData A k μ) (i : Fin k)
    (z w : A) (he : ‖z‖ = ‖w‖) :
    ∃ r : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ, r (D.coord 0 i) = D.coord 0 i ∧
      ∀ (q : ℚ) x, r (D.T (q • z) x) = D.T (q • w) (r x) := by
  by_cases hz : z = 0
  · have hw : w = 0 := norm_eq_zero.mp (by simpa [hz] using he.symm)
    subst z; subst w
    exact ⟨LinearIsometryEquiv.refl _ _, rfl, fun _ _ => rfl⟩
  have hu : ‖w/z‖ = 1 := by rw [norm_div, ← he, div_self (norm_ne_zero_iff.mpr hz)]
  refine ⟨D.R (w/z) hu, D.R_root _ _ i, fun q x => ?_⟩
  rw [D.R_T]
  congr 2
  rw [mul_smul_comm, div_mul_cancel₀ _ hz]
end HN
#print axioms HN.Live.exists_colorLawData
#print axioms HN.ColorLawData.root_intertwine
