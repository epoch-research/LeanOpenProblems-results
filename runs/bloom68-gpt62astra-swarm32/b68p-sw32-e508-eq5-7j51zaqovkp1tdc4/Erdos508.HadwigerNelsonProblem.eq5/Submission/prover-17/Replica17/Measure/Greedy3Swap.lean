import Submission.Replica17.Measure.Saturation

/-!
# Reversing a.e. unit edges

The displacement is sampled from `Measure24.σ`, but the half-turn is performed
on `UnitAddCircle` with Haar measure, not by a translation on the interval `[0,1)`.
-/

open Set Filter MeasureTheory

namespace Measure24

/-- Almost every directed unit edge avoids going from `A` to `B`. -/
def Rel (A B : Set ℂ) : Prop :=
  ∀ᵐ x : ℂ ∂volume, ∀ᵐ t : ℝ ∂σ, x ∈ A → x + α t ∉ B

/-- The zero test is pointwise in `x` and in fact needs no measurability of `M`. -/
theorem g_zero_iff_ae_notMem (M : Set ℂ) (x : ℂ) :
    g M x = 0 ↔ ∀ᵐ t : ℝ ∂σ, x + α t ∉ M := by
  rw [g, measureReal_eq_zero_iff (measure_ne_top _ _), measure_eq_zero_iff_ae_notMem]
  rfl

/-- Measurable-set interface for the pointwise zero test. -/
theorem g_zero_iff {M : Set ℂ} (_hM : MeasurableSet M) (x : ℂ) :
    g M x = 0 ↔ ∀ᵐ t : ℝ ∂σ, x + α t ∉ M := g_zero_iff_ae_notMem M x

/-- The directed relation is the a.e. zero-mask condition on the first endpoint. -/
theorem rel_iff_g_zero (A B : Set ℂ) :
    Rel A B ↔ ∀ᵐ x : ℂ ∂volume, x ∈ A → g B x = 0 := by
  apply eventually_congr (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ A <;> simp [hx, g_zero_iff_ae_notMem]

/-- Change the angular coordinate to Haar turns and put the direction quantifier first. -/
theorem rel_iff_ae_turn {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Rel A B ↔ ∀ᵐ a : UnitAddCircle ∂volume, ∀ᵐ x : ℂ ∂volume, x ∈ A → x + dir a ∉ B := by
  rw [rel_iff_g_zero]
  refine Iff.trans ?_ (Measure.ae_ae_comm (p := fun (x : ℂ) (a : UnitAddCircle) ↦
    x ∈ A → x + dir a ∉ B) ?_)
  · apply eventually_congr (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A
    · simp only [hx, true_implies, g_eq_turns hB, measureReal_eq_zero_iff (measure_ne_top _ _),
        measure_eq_zero_iff_ae_notMem, Set.mem_ofPred_eq]
    · simp [hx]
  · exact (hA.preimage measurable_fst).imp
      (hB.preimage (measurable_fst.add (continuous_dir.measurable.comp measurable_snd))).compl

private theorem dir_halfTurn : dir ((1 / 2 : ℝ) : UnitAddCircle) = -1 := by
  rw [dir_coe, α, Circle.coe_exp, show 2 * Real.pi * (1 / 2) = Real.pi by ring,
    Complex.exp_pi_mul_I]

/-- Reverse the two endpoints, using Haar half-turn invariance and planar translation. -/
theorem rel_swap {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : Rel A B) : Rel B A := by
  apply (rel_iff_ae_turn hB hA).2
  have hturn := (measurePreserving_add_right (volume : Measure UnitAddCircle)
    ((1 / 2 : ℝ) : UnitAddCircle)).quasiMeasurePreserving.ae ((rel_iff_ae_turn hA hB).1 h)
  filter_upwards [hturn] with a ha
  have hshift := (measurePreserving_add_right (volume : Measure ℂ) (dir a)).quasiMeasurePreserving.ae ha
  filter_upwards [hshift] with x hx hxB hyA
  apply hx hyA
  simpa only [dir_add, dir_halfTurn, mul_neg_one, add_neg_cancel_right] using hxB

end Measure24
