import Submission.Harmonic

/-!
# Random discrete colorings

We work with the compact product space of colorings of the countable field
`A`. We only need invariance at the level of two-point correlations.
-/

open MeasureTheory Set
noncomputable section
namespace HN.Harm

abbrev Config := A → Fin 5

def Proper (c : Config) : Prop := ∀ z w : A, ‖z-w‖ = 1 → c z ≠ c w

/-- Indicator of the event that the points are equally colored. -/
def same (z w : A) (c : Config) : ℝ := if c z = c w then 1 else 0

@[fun_prop] lemma continuous_same (z w : A) : Continuous (same z w) := by
  let h (p : Fin 5 × Fin 5) : ℝ := if p.1 = p.2 then 1 else 0
  have hc : Continuous h := continuous_of_discreteTopology
  exact hc.comp (show Continuous (fun c : Config => (c z, c w)) by fun_prop)

lemma integrable_same (σ : Measure Config) [IsFiniteMeasure σ] (z w : A) :
    Integrable (same z w) σ :=
  .of_bound (continuous_same z w).aestronglyMeasurable 1
    (.of_forall fun c => by unfold same; split <;> simp)

structure Model (σ : Measure Config) (f : A → ℝ) : Prop where
  gram : ∀ z w : A, (∫ c, same z w c ∂σ) = f (z-w)
  radial : ∀ u : A, ‖u‖ = 1 → ∀ z : A, f (u*z) = f z
  unit_zero : f 1 = 0

variable {σ : Measure Config} [IsProbabilityMeasure σ] {f : A → ℝ}

lemma Model.zero (h : Model σ f) : f 0 = 1 := by
  simpa [same] using (h.gram 0 0).symm

lemma Model.bound (h : Model σ f) (z : A) : ‖f z‖ ≤ 1 := by
  rw [← sub_zero z,← h.gram]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using (integral_mono (integrable_same σ z 0).norm (integrable_const (1:ℝ))
    (show ∀ c, ‖same z 0 c‖ ≤ 1 from fun _ => by unfold same; split <;> simp))

/-- Proportion of a finite sample surviving a given translation. -/
def overlap (P : Finset A) (z : A) : ℝ := ((P.filter fun t => t+z ∈ P).card : ℝ) / P.card

lemma overlap_le (P : Finset A) (hP : P.Nonempty) (z : A) : overlap P z ≤ 1 := by
  rw [overlap,div_le_one (Nat.cast_pos.mpr (Finset.card_pos.mpr hP))]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

end HN.Harm
