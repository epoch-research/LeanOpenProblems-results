import Submission.E101.Model.SceneSampleNames

/-! # Fiber-continuous, Borel-in-base tests for both crossing constraints -/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Radial Filter Set
open scoped ENNReal Topology Classical ProbabilityTheory BoundedContinuousFunction
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code}
  {gap : ℝ} {r : ℕ} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

/-- A specified observation with an L¹ envelope, allowed to depend on its index. -/
structure SceneProbe (μ : Measure Ω) (r : ℕ) where
  obs : Ω → Probed r → ℝ
  borel : ∀ a, Measurable (fun z => obs z a)
  cont : ∀ z, Continuous (obs z)
  env : Ω → ℝ
  intEnv : Integrable env μ
  bound : ∀ᵐ z ∂μ, ∀ a, ‖obs z a‖ ≤ env z

omit [AddAction Cell Ω] in
theorem SceneProbe.measurable (P : SceneProbe μ r) : Measurable (Function.uncurry P.obs) :=
  (measurable_uncurry_of_continuous_of_measurable P.cont P.borel).comp measurable_swap

private def residual (L : Coeff r →ₗ[ℝ] ℝ) (a : Fiber (Coeff r)) (y : JetSample.Scalar) :=
  (height a + |L a.val|)*y.val - L a.val

def readPenalty (F : ProfileFrame Ω r) (X : Ω → Code) (i j : Flag) (z : Ω) (a : Probed r) : ℝ :=
  if (X z).vel i = (X z).vel j then 0 else
    let t := (flagPoint (X z) i j).1
    min 1 (|residual (atTimeRead F z i t) a.1 (a.2 (i,j)).1| + |residual (atTimeRead F z j t) a.1 (a.2 (i,j)).2|)

theorem readPenalty_mem (F : ProfileFrame Ω r) (X : Ω → Code) (i j : Flag) (z : Ω) (a : Probed r) :
    readPenalty F X i j z a ∈ Icc 0 1 := by
  unfold readPenalty; split_ifs
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨le_min zero_le_one (add_nonneg (abs_nonneg _) (abs_nonneg _)), min_le_left ..⟩

theorem readPenalty_zero (F : ProfileFrame Ω r) (X : Ω → Code) (i j : Flag) (z : Ω) (a : Probed r) :
    readPenalty F X i j z a = 0 ↔ ((X z).vel i ≠ (X z).vel j → FlagReads F X z a i j) := by
  by_cases he : (X z).vel i = (X z).vel j
  · simp [readPenalty,he]
  · have aux (x y : ℝ) : min 1 (|x|+|y|) = 0 ↔ x = 0 ∧ y = 0 := by
      constructor
      · intro h; have h' : |x|+|y| = 0 := ((min_eq_iff.mp h).resolve_left (fun h => one_ne_zero h.1)).1
        simpa only [abs_eq_zero] using (add_eq_zero_iff_of_nonneg (abs_nonneg x) (abs_nonneg y)).mp h'
      · rintro ⟨rfl,rfl⟩; norm_num
    simp [readPenalty,he,aux,residual,FlagReads,PairReads,Reads,sub_eq_zero]

def penaltyProbe [IsFiniteMeasure μ] (D : IsDrawing μ gap X) (F : ProfileFrame Ω r) (i j : Flag) : SceneProbe μ r where
  obs := readPenalty F X i j
  cont z := by
    unfold readPenalty; split_ifs
    · exact continuous_const
    · dsimp only [residual]; fun_prop (disch := exact LinearMap.continuous_of_finiteDimensional _)
  borel a := by
    apply Measurable.ite (measurableSet_eq_fun ((Code.measurable_vel _).comp D.measurable) ((Code.measurable_vel _).comp D.measurable)) measurable_const
    have t := ((measurable_flagPoint i j).comp D.measurable).fst
    have h (k : Flag) : Measurable fun z => atTimeRead F z k (flagPoint (X z) i j).1 a.1.val :=
      (F.measurable_read _ _).add (t.mul (F.measurable_read _ _))
    exact measurable_const.min (((((measurable_const.add (h i).abs).mul measurable_const).sub (h i)).abs).add
      ((((measurable_const.add (h j).abs).mul measurable_const).sub (h j)).abs))
  env := fun _ => 1
  intEnv := integrable_const _
  bound := ae_of_all _ fun z a => by rw [Real.norm_of_nonneg (readPenalty_mem ..).1]; exact (readPenalty_mem ..).2

variable [∀ i, TopologicalSpace (A i)] [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)]
  [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

/-- Only on the null set of infinite physical counts is the observation
replaced by zero, so it is continuous in the fiber at *every* base. -/
def crossingProbe (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) (ne : i ≠ j)
    (f : PairOutput (A i) (A j) →ᵇ ℝ) : SceneProbe μ r where
  obs z a := if unitCount (X z) i j < ∞ then ∫ y, f y ∂unitCrossKernel D M i j (z,a) else 0
  borel a := Measurable.ite (measurableSet_lt (measurable_unitCount D i j) measurable_const)
    (f.continuous.measurable.stronglyMeasurable.integral_kernel.measurable.comp (measurable_id.prodMk measurable_const)) measurable_const
  cont z := by
    by_cases h : unitCount (X z) i j < ∞
    · have hF : (unitHits (X z) i j).Finite := Measure.count_apply_lt_top.mp h
      let := hF.fintype
      simp only [if_pos h,unitCrossKernel,unitTaggedKernel_apply,Measure.sum_fintype,integral_finsetSum_measure (fun _ _ => f.integrable _),integral_dirac]
      apply continuous_finsetSum; intro p _
      apply f.continuous.comp; unfold pairOutput; fun_prop
    · simp only [if_neg h]; exact continuous_const
  env z := ‖f‖ * (unitCount (X z) i j).toReal
  intEnv := (integrable_toReal_of_lintegral_ne_top (measurable_unitCount D i j).aemeasurable (unitCount_moment D M i j ne).ne).const_mul _
  bound := ae_of_all _ fun z a => by
    split_ifs with h
    · have : IsFiniteMeasure (unitCrossKernel D M i j (z,a)) := ⟨(unitTaggedKernel_mass ..).trans_lt h⟩
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm)).trans_eq (by rw [measureReal_def,unitCrossKernel,unitTaggedKernel_mass])
    · rw [norm_zero]; positivity

end
end E101.Model
