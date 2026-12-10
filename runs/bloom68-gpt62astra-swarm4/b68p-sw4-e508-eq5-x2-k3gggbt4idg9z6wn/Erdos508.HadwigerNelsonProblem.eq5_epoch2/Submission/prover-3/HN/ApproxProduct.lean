import Submission.HN.ApproxLocal

/-! # Weak–strong passage for the circle energy -/
namespace HN.Approx
open MeasureTheory Real Filter Set Smoothing
open scoped ENNReal Topology

private theorem integral_cauchy_schwarz {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    |∫ x, a x * b x ∂μ| ≤ √(∫ x, a x ^ 2 ∂μ) * √(∫ x, b x ^ 2 ∂μ) := by
  have h : (∫ x, ‖a x‖ * ‖b x‖ ∂μ) ≤ _ := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using ha) (by simpa only [ENNReal.ofReal_ofNat] using hb)
  calc
    _ ≤ ∫ x, ‖a x * b x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ _ := by simpa only [norm_mul, Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

/-- Testing an `L²` error tending to zero against varying functions bounded by one. -/
theorem tendsto_integral_mul_error {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a d : ℕ → X → ℝ} (ha : ∀ n, MemLp (a n) 2 μ) (hab : ∀ n x, |a n x| ≤ 1)
    (hd : ∀ n, MemLp (d n) 2 μ) (hl : Tendsto (fun n ↦ ∫ x, d n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, a n x * d n x ∂μ) atTop (𝓝 0) := by
  have hvol n : (∫ x, a n x ^ 2 ∂μ) ≤ μ.real univ := by
    calc
      _ ≤ ∫ _, (1:ℝ) ∂μ := integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
        (.of_forall fun x ↦ (sq_le_one_iff_abs_le_one _).mpr (hab n x))
      _ = _ := by simp
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero (fun n ↦ abs_nonneg _) (fun n ↦ (integral_cauchy_schwarz (ha n) (hd n)).trans
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hvol n)) (sqrt_nonneg _)))
  simpa only [Function.comp_def, sqrt_zero, mul_zero] using
    ((continuous_sqrt.tendsto 0).comp hl).const_mul (√(μ.real univ))

private lemma unit_L2 {v : Plane → ℝ} (hm : Measurable v) (hb : ∀ x, v x ∈ Icc 0 1) (R : ℝ) :
    MemLp v 2 (volume.restrict (disk R)) := disk_L2_of_bound hm (fun x ↦ norm_le_one_of_unit (hb x)) R

/-- Continuity of the nonlinear energy on bounded sequences for local weak `L²` convergence. -/
theorem WeakLocal.tendsto_circ_product {u : ℕ → Plane → ℝ} {v : Plane → ℝ} (hw : WeakLocal u v)
    (hu : ∀ n, Measurable (u n)) (hub : ∀ n x, u n x ∈ Icc 0 1)
    (hv : Measurable v) (hvb : ∀ x, v x ∈ Icc 0 1) (R : ℝ) :
    Tendsto (fun n ↦ ∫ x in disk R, u n x * circ (u n) 1 x) atTop (𝓝 (∫ x in disk R, v x * circ v 1 x)) := by
  let μ := volume.restrict (disk R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let q n := circ (u n) 1
  let z := circ v 1
  let d (n : ℕ) (x : Plane) := q n x - z x
  have hU n : MemLp (u n) 2 μ := unit_L2 (hu n) (hub n) R
  have hq n : MemLp (q n) 2 μ := unit_L2 (measurable_circ (hu n) 1) (circ_unit_interval (hub n) 1) R
  have hz : MemLp z 2 μ := unit_L2 (measurable_circ hv 1) (circ_unit_interval hvb 1) R
  have hd n : MemLp (d n) 2 μ := (hq n).sub hz
  have hl := tendsto_integral_mul_error hU (fun n x ↦ norm_le_one_of_unit (hub n x)) hd
    (hw.strongLocalSq_circ hu hub hv hvb R)
  have he n : (∫ x, u n x * d n x ∂μ) + (∫ x, u n x * z x ∂μ) = ∫ x, u n x * q n x ∂μ := by
    rw [← integral_add (f := fun x ↦ u n x * d n x) (g := fun x ↦ u n x * z x)
      ((hU n).integrable_mul (hd n)) ((hU n).integrable_mul hz)]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [d]; ring)
  have H := hl.add (hw R z hz)
  dsimp only [μ] at H he
  simpa only [he, zero_add] using H

/-- The (nonnegative) pointwise unit-distance defect of the fractional coloring. -/
noncomputable def defect (f : Ink → Plane → ℝ) (x : Plane) : ℝ := ∑ i, f i x * circ (f i) 1 x

lemma defect_nonneg {f : Ink → Plane → ℝ} (hb : ∀ i x, f i x ∈ Icc 0 1) (x : Plane) : 0 ≤ defect f x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i x).1 (circ_unit_interval (hb i) 1 x).1

private lemma productIntegrable {f : Plane → ℝ} (hm : Measurable f) (hb : ∀ x, f x ∈ Icc 0 1)
    (R : ℝ) : IntegrableOn (fun x ↦ f x * circ f 1 x) (disk R) :=
  (unit_L2 hm hb R).integrable_mul (unit_L2 (measurable_circ hm 1) (circ_unit_interval hb 1) R)

lemma defect_integrableOn {f : Ink → Plane → ℝ} (hm : ∀ i, Measurable (f i))
    (hb : ∀ i x, f i x ∈ Icc 0 1) (R : ℝ) : IntegrableOn (defect f) (disk R) :=
  integrable_finsetSum Finset.univ fun i _ ↦ productIntegrable (hm i) (hb i) R

lemma integral_defect {f : Ink → Plane → ℝ} (hm : ∀ i, Measurable (f i)) (hb : ∀ i x, f i x ∈ Icc 0 1)
    (R : ℝ) : (∫ x in disk R, defect f x) = ∑ i, ∫ x in disk R, f i x * circ (f i) 1 x :=
  integral_finsetSum Finset.univ fun i _ ↦ productIntegrable (hm i) (hb i) R

/-- Local convergence of total defects on every fixed disk. -/
theorem tendsto_integral_defect {u : ℕ → Ink → Plane → ℝ} {f : Ink → Plane → ℝ}
    (hu : ∀ n i, Measurable (u n i)) (hub : ∀ n i x, u n i x ∈ Icc 0 1)
    (hf : ∀ i, Measurable (f i)) (hfb : ∀ i x, f i x ∈ Icc 0 1)
    (hw : ∀ i, WeakLocal (fun n ↦ u n i) (f i)) (R : ℝ) :
    Tendsto (fun n ↦ ∫ x in disk R, defect (u n) x) atTop (𝓝 (∫ x in disk R, defect f x)) := by
  simp only [fun n ↦ integral_defect (hu n) (hub n) R, integral_defect hf hfb R]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ (hw i).tendsto_circ_product
    (fun n ↦ hu n i) (fun n ↦ hub n i) (hf i) (hfb i) R

end HN.Approx
