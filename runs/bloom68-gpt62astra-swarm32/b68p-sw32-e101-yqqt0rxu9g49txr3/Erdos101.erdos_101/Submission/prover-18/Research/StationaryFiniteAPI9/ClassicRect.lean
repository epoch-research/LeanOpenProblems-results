import FormalConjecturesUtil

/-!
# Square orbit averages for translations of the plane

`Plane` is `ℝ × ℝ` with product Lebesgue measure. For `R > 0`, `squareLaw R` is
Lebesgue measure conditioned on `[-R,R]²`. Translating the square by `h` costs at
most `4 * R * (|h.1| + |h.2|)` in symmetric-difference area. After division by
its area `(2 * R)^2`, this controls the change in every bounded measurable test.

`orbitLaw R x` pushes this law forward by `p ↦ p +ᵥ x`. The finite-radius bounds
are uniform in `x` and only use separate measurability of the action. For a continuous
action on a Borel space the measurability is automatic. `map_eq_self_of_tendsto_orbitLaw`
gives stationarity of a given weak limit, not existence of a convergent subnet.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal symmDiff BoundedContinuousFunction

namespace StationaryFiniteAPI9.ClassicRect

abbrev Plane := ℝ × ℝ

/-- The closed axis-parallel square of radius `R` about `c`. -/
def square (R : ℝ) (c : Plane) : Set Plane :=
  Icc (c.1 - R) (c.1 + R) ×ˢ Icc (c.2 - R) (c.2 + R)

@[simp] theorem square_zero (R : ℝ) :
    square R 0 = Icc (-R) R ×ˢ Icc (-R) R := by simp [square]

theorem measurableSet_square (R : ℝ) (c : Plane) : MeasurableSet (square R c) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem isCompact_square (R : ℝ) (c : Plane) : IsCompact (square R c) :=
  isCompact_Icc.prod isCompact_Icc

/-- The area of a square. -/
theorem volumeReal_square {R : ℝ} (hR : 0 ≤ R) (c : Plane) :
    volume.real (square R c) = (2 * R) ^ 2 := by
  have side (a : ℝ) : volume.real (Icc (a - R) (a + R)) = 2 * R := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  rw [square, Measure.volume_eq_prod, measureReal_prod_prod, side, side, sq]

private theorem interval_overlap (a b R : ℝ) :
    volume.real (Icc (a - R) (a + R) ∩ Icc (b - R) (b + R)) = max (2 * R - |a - b|) 0 := by
  rw [Icc_inter_Icc, Real.volume_real_Icc,
    min_add_add_right, max_sub_sub_right, abs_sub_comm a b, ← max_sub_min_eq_abs]
  congr 1
  ring

/-- Exact overlap area, including shifts larger than the side length. -/
theorem volumeReal_square_inter (R : ℝ) (c d : Plane) :
    volume.real (square R c ∩ square R d) =
      max (2 * R - |c.1 - d.1|) 0 * max (2 * R - |c.2 - d.2|) 0 := by
  rw [square, square, prod_inter_prod, Measure.volume_eq_prod, measureReal_prod_prod,
    interval_overlap, interval_overlap]

private theorem loss_le (L u v : ℝ) (hL : 0 ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    L ^ 2 - max (L - u) 0 * max (L - v) 0 ≤ L * (u + v) := by
  by_cases h : L ≤ u
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul, sub_zero, sq]
    exact mul_le_mul_of_nonneg_left (by linarith) hL
  · have hx : 0 ≤ L - u := by linarith
    rw [max_eq_left hx]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (L - v) 0) hx, mul_nonneg hu hv]

/-- Boundary estimate in (unnormalized) Lebesgue area, with no small-shift hypothesis. -/
theorem volumeReal_square_symmDiff_le {R : ℝ} (hR : 0 ≤ R) (c d : Plane) :
    volume.real (square R c ∆ square R d) ≤ 4 * R * (|c.1 - d.1| + |c.2 - d.2|) := by
  have hc := (isCompact_square R c).measure_ne_top (μ := volume)
  have hd := (isCompact_square R d).measure_ne_top (μ := volume)
  have h₁ := measureReal_inter_add_sdiff (measurableSet_square R d) hc
  have h₂ := measureReal_inter_add_sdiff (measurableSet_square R c) hd
  rw [inter_comm] at h₂
  rw [volumeReal_square_inter, volumeReal_square hR] at h₁ h₂
  rw [measureReal_symmDiff_eq (measurableSet_square R c) (measurableSet_square R d) hc hd]
  linarith [loss_le (2 * R) _ _ (by positivity) (abs_nonneg (c.1 - d.1)) (abs_nonneg (c.2 - d.2))]

/-- A bounded test only sees the symmetric difference when the integration set changes. -/
theorem norm_setIntegral_sub_le_symmDiff {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h₁ : μ s ≠ ∞) (h₂ : μ t ≠ ∞)
    {f : α → E} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖(∫ x in s, f x ∂μ) - ∫ x in t, f x ∂μ‖ ≤ C * μ.real (s ∆ t) := by
  have hfs := Measure.integrableOn_of_bounded h₁ hf (Eventually.of_forall hC)
  have hft := Measure.integrableOn_of_bounded h₂ hf (Eventually.of_forall hC)
  have hs' := setIntegral_sdiff (hs.inter ht) hfs inter_subset_left
  have ht' := setIntegral_sdiff (hs.inter ht) hft inter_subset_right
  rw [sdiff_self_inter] at hs'
  rw [sdiff_inter_self_eq_sdiff] at ht'
  calc
    _ = ‖(∫ x in s \ t, f x ∂μ) - ∫ x in t \ s, f x ∂μ‖ := by rw [hs', ht', sub_sub_sub_cancel_right]
    _ ≤ ‖∫ x in s \ t, f x ∂μ‖ + ‖∫ x in t \ s, f x ∂μ‖ := norm_sub_le _ _
    _ ≤ C * μ.real (s \ t) + C * μ.real (t \ s) :=
      add_le_add (norm_setIntegral_le_of_norm_le_const
        (measure_lt_top_of_subset sdiff_subset h₁) (fun x _ ↦ hC x))
        (norm_setIntegral_le_of_norm_le_const
          (measure_lt_top_of_subset sdiff_subset h₂) (fun x _ ↦ hC x))
    _ = _ := by rw [measureReal_symmDiff_eq hs ht h₁ h₂, mul_add]

private theorem preimage_square_add (R : ℝ) (h c : Plane) :
    (fun p : Plane ↦ h + p) ⁻¹' square R (h + c) = square R c := by
  ext p
  simp only [square, mem_preimage, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add,
    add_assoc, add_sub_assoc, add_le_add_iff_left]

/-- Moving the origin of integration is the same as moving the square. -/
theorem setIntegral_add_square (R : ℝ) (h : Plane) (f : Plane → ℝ) :
    (∫ p in square R 0, f (h + p)) = ∫ p in square R h, f p := by
  have hpre : (fun p : Plane ↦ h + p) ⁻¹' square R h = square R 0 := by
    simpa only [add_zero] using preimage_square_add R h 0
  rw [← hpre]
  exact (measurePreserving_add_left volume h).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft h).measurableEmbedding _ _

/-- Uniform Lebesgue law on `[-R,R]²` for `R > 0`; `δ₀` for `R ≤ 0` just to give a
family indexed by all real radii. -/
def squareLaw (R : ℝ) : ProbabilityMeasure Plane :=
  if hR : 0 < R then
    ⟨ProbabilityTheory.cond volume (square R 0), by
      have hpos : 0 < volume.real (square R 0) := by rw [volumeReal_square hR.le]; positivity
      exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
        (ENNReal.toReal_pos_iff.mp hpos).1.ne' (isCompact_square R 0).measure_ne_top⟩
  else ⟨Measure.dirac 0, inferInstance⟩

theorem squareLaw_toMeasure {R : ℝ} (hR : 0 < R) :
    (squareLaw R : Measure Plane) = ProbabilityTheory.cond volume (square R 0) := by
  simp [squareLaw, hR]

/-- Integration against the uniform law is normalized square integration. -/
theorem integral_squareLaw {R : ℝ} (hR : 0 < R) (f : Plane → ℝ) :
    (∫ p, f p ∂(squareLaw R)) = (∫ p in square R 0, f p) / (2 * R) ^ 2 := by
  rw [squareLaw_toMeasure hR, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, volumeReal_square hR.le, smul_eq_mul, div_eq_inv_mul]

/-- Translation changes a normalized square integral by at most the relative boundary area
multiplied by the uniform bound on the test. -/
theorem abs_integral_add_squareLaw_sub_le {R : ℝ} (hR : 0 < R) (h : Plane)
    {f : Plane → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ p, |f p| ≤ C) :
    |(∫ p, f (h + p) ∂(squareLaw R)) - ∫ p, f p ∂(squareLaw R)| ≤ C * (|h.1| + |h.2|) / R := by
  have hC₀ := (abs_nonneg (f 0)).trans (hC 0)
  have htest := norm_setIntegral_sub_le_symmDiff (μ := volume) (measurableSet_square R h)
    (measurableSet_square R 0) (isCompact_square R h).measure_ne_top
    (isCompact_square R 0).measure_ne_top hf.aestronglyMeasurable hC
  have harea : volume.real (square R h ∆ square R 0) ≤ 4 * R * (|h.1| + |h.2|) := by
    simpa only [Prod.fst_zero, Prod.snd_zero, sub_zero] using volumeReal_square_symmDiff_le hR.le h 0
  rw [integral_squareLaw hR, integral_squareLaw hR, setIntegral_add_square, ← sub_div, abs_div,
    abs_of_nonneg (sq_nonneg (2 * R))]
  calc
    _ ≤ (C * (4 * R * (|h.1| + |h.2|))) / (2 * R) ^ 2 :=
      div_le_div_of_nonneg_right (htest.trans (mul_le_mul_of_nonneg_left harea hC₀)) (sq_nonneg _)
    _ = _ := by field_simp; ring

section MeasurableAction

variable {X : Type*} [MeasurableSpace X] [AddAction Plane X] [MeasurableVAdd Plane X]

/-- The law of `p +ᵥ x` for a uniform `p` in the square: the pushforward by the orbit map. -/
def orbitLaw (R : ℝ) (x : X) : ProbabilityMeasure X :=
  (squareLaw R).map (measurable_vadd_const (M := Plane) x).aemeasurable

/-- Translation of a probability law by the fixed action element `h`. -/
def translateLaw (h : Plane) (ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ν.map (measurable_const_vadd h).aemeasurable

theorem integral_orbitLaw (R : ℝ) (x : X) {f : X → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂(orbitLaw R x)) = ∫ p : Plane, f (p +ᵥ x) ∂(squareLaw R) := by
  exact integral_map (measurable_vadd_const x).aemeasurable hf.aestronglyMeasurable

theorem integral_translateLaw (h : Plane) (ν : ProbabilityMeasure X) {f : X → ℝ}
    (hf : Measurable f) : (∫ y, f y ∂(translateLaw h ν)) = ∫ y, f (h +ᵥ y) ∂ν := by
  exact integral_map (measurable_const_vadd h).aemeasurable hf.aestronglyMeasurable

/-- Exact equivariance of the orbit law in its base point. -/
theorem translateLaw_orbitLaw (h : Plane) (R : ℝ) (x : X) :
    translateLaw h (orbitLaw R x) = orbitLaw R (h +ᵥ x) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [orbitLaw, translateLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_const_vadd h) (measurable_vadd_const x)]
  congr 1
  funext p
  simp only [Function.comp_apply, ← add_vadd, add_comm h p]

/-- Uniform in the point `x` and valid for bounded **measurable** tests. -/
theorem abs_integral_vadd_orbitLaw_sub_le {R : ℝ} (hR : 0 < R) (x : X) (h : Plane)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    |(∫ y, f (h +ᵥ y) ∂(orbitLaw R x)) - ∫ y, f y ∂(orbitLaw R x)| ≤
      C * (|h.1| + |h.2|) / R := by
  rw [integral_orbitLaw R x (f := fun y ↦ f (h +ᵥ y)) (hf.comp (measurable_const_vadd h)),
    integral_orbitLaw R x hf]
  simpa only [Function.comp_def, add_vadd] using abs_integral_add_squareLaw_sub_le hR h
    (hf.comp (measurable_vadd_const (M := Plane) x)) (fun p ↦ hC (p +ᵥ x))

/-- Setwise version: centering the indicator of an event gives a factor of `1/2`
compared with a general test bounded by `1`. -/
theorem abs_measureReal_translateLaw_orbitLaw_sub_le {R : ℝ} (hR : 0 < R) (x : X) (h : Plane)
    {A : Set X} (hA : MeasurableSet A) :
    |(translateLaw h (orbitLaw R x) : Measure X).real A - (orbitLaw R x : Measure X).real A| ≤
      (|h.1| + |h.2|) / (2 * R) := by
  let f : X → ℝ := fun y ↦ A.indicator 1 y - 1 / 2
  have hf : Measurable f := (measurable_one.indicator hA).sub measurable_const
  have hC (y : X) : |f y| ≤ 1 / 2 := by
    by_cases hy : y ∈ A <;> norm_num [f, hy]
  have hint (μ : ProbabilityMeasure X) : (∫ y, f y ∂μ) = (μ : Measure X).real A - 1 / 2 := by
    have hI : Integrable (A.indicator (1 : X → ℝ)) (μ : Measure X) :=
      (integrable_const (1 : ℝ)).indicator hA
    dsimp only [f]
    rw [integral_sub hI (integrable_const (1 / 2 : ℝ)),
      integral_indicator_one hA, integral_const]
    simp
  have hb := abs_integral_vadd_orbitLaw_sub_le hR x h hf hC
  rw [← integral_translateLaw h _ hf, hint, hint, sub_sub_sub_cancel_right] at hb
  convert hb using 1
  ring

section Tests

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- Quantitative `ProbabilityMeasure.map` estimate on bounded continuous tests. -/
theorem abs_integral_map_orbitLaw_sub_le {R : ℝ} (hR : 0 < R) (x : X) (h : Plane)
    (f : X →ᵇ ℝ) :
    |(∫ y, f y ∂(translateLaw h (orbitLaw R x))) - ∫ y, f y ∂(orbitLaw R x)| ≤
      ‖f‖ * (|h.1| + |h.2|) / R := by
  rw [integral_translateLaw h _ f.continuous.measurable]
  exact abs_integral_vadd_orbitLaw_sub_le hR x h f.continuous.measurable f.norm_coe_le_norm

/-- Asymptotic translation invariance on tests. Both the radii and the points may vary
along an arbitrary filter; the points need not form a measurable family. -/
theorem tendsto_integral_map_orbitLaw_sub {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l atTop) (x : ι → X) (h : Plane) (f : X →ᵇ ℝ) :
    Tendsto (fun i ↦ (∫ y, f y ∂(translateLaw h (orbitLaw (r i) (x i)))) -
      ∫ y, f y ∂(orbitLaw (r i) (x i))) l (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun i ↦ ‖f‖ * (|h.1| + |h.2|) / r i) ?_
    (tendsto_const_nhds.div_atTop hr)
  filter_upwards [hr.eventually_gt_atTop 0] with i hi
  exact abs_integral_map_orbitLaw_sub_le hi (x i) h f

/-- In particular, square averages from any fixed point are asymptotically invariant
as the real radius tends to infinity. -/
theorem tendsto_integral_vadd_orbitLaw_sub (x : X) (h : Plane) (f : X →ᵇ ℝ) :
    Tendsto (fun R : ℝ ↦ (∫ y, f (h +ᵥ y) ∂(orbitLaw R x)) -
      ∫ y, f y ∂(orbitLaw R x)) atTop (𝓝 0) := by
  simpa only [integral_translateLaw _ _ f.continuous.measurable, id_eq] using
    tendsto_integral_map_orbitLaw_sub tendsto_id (fun _ ↦ x) h f

/-- A weakly convergent family of square orbit laws and its fixed translate have the
same weak limit. This version does not require uniqueness of weak limits. -/
theorem tendsto_translateLaw_orbitLaw {ι : Type*} {l : Filter ι} {r : ι → ℝ} {x : ι → X}
    {ν : ProbabilityMeasure X} (hr : Tendsto r l atTop)
    (hν : Tendsto (fun i ↦ orbitLaw (r i) (x i)) l (𝓝 ν)) (h : Plane) :
    Tendsto (fun i ↦ translateLaw h (orbitLaw (r i) (x i))) l (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hsum := (tendsto_integral_map_orbitLaw_sub hr x h f).add
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f)
  simpa only [sub_add_cancel, zero_add] using hsum

end Tests
end MeasurableAction

/-- For a continuous action on a Borel space with Hausdorff weak probability topology
(e.g. a metrizable space), every weak limit along diverging radii is stationary.
This does not assert existence of a weak limit. -/
theorem map_eq_self_of_tendsto_orbitLaw {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [AddAction Plane X] [ContinuousVAdd Plane X] [T2Space (ProbabilityMeasure X)]
    {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ} {x : ι → X} {ν : ProbabilityMeasure X}
    (hr : Tendsto r l atTop) (hν : Tendsto (fun i ↦ orbitLaw (r i) (x i)) l (𝓝 ν)) (h : Plane) :
    ν.map (measurable_const_vadd h).aemeasurable = ν := by
  exact tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν (continuous_const_vadd h))
    (tendsto_translateLaw_orbitLaw hr hν h)

#print axioms volumeReal_square_symmDiff_le
#print axioms abs_integral_add_squareLaw_sub_le
#print axioms translateLaw_orbitLaw
#print axioms abs_measureReal_translateLaw_orbitLaw_sub_le
#print axioms abs_integral_map_orbitLaw_sub_le
#print axioms tendsto_integral_vadd_orbitLaw_sub
#print axioms tendsto_translateLaw_orbitLaw
#print axioms map_eq_self_of_tendsto_orbitLaw

end StationaryFiniteAPI9.ClassicRect
