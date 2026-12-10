import Mathlib
import Submission.E101.Stationary.BoxMeanDirection

/-!
# Rectangular observation averages

First average the observation vertically and then horizontally. Both side
lengths can tend to infinity along *any* common filter. Contractivity permits
replacing the inner average by its limit before taking the outer limit;
commutation makes the resulting limit fixed by both pullbacks. Translating
the entire box has exactly zero cost in the L¹ error to a constant.
-/

namespace E101.Stationary

open MeasureTheory Function Filter Finset
open scoped Topology

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {t y : X → X} {f : X → ℝ}

/-- Real observation on the half-open rectangle `[0,w) × [0,d)`, not an
`Lp` representative. The convention on an empty rectangle is zero. -/
noncomputable def boxMean (t y : X → X) (f : X → ℝ) (w d : ℕ) : X → ℝ :=
  birkhoffAverage ℝ t (birkhoffAverage ℝ y f d) w

omit [MeasurableSpace X] in
theorem boxMean_eq_sum (t y : X → X) (f : X → ℝ) (w d : ℕ) (x : X) :
    boxMean t y f w d x = ((w : ℝ) * d)⁻¹ *
      ∑ i ∈ range w, ∑ j ∈ range d, f (y^[j] (t^[i] x)) := by
  simp only [boxMean, birkhoffAverage, birkhoffSum, smul_eq_mul, ← mul_sum, mul_inv_rev]
  ring

theorem measurable_boxMean (ht : Measurable t) (hy : Measurable y) (hf : Measurable f) (w d : ℕ) :
    Measurable (boxMean t y f w d) := measurable_orbitMean ht (measurable_orbitMean hy hf d) w

theorem PairInvariant.integrable_boxMean (h : PairInvariant t y μ) (hf : Integrable f μ) (w d : ℕ) :
    Integrable (boxMean t y f w d) μ := integrable_orbitMean h.time (integrable_orbitMean h.space hf d) w

/-- Exact equality of errors, uniform in the choice of the start. `S` may
be chosen anew for each box; no bound on its displacement is needed. -/
theorem PairInvariant.integral_abs_boxMean_translate (h : PairInvariant t y μ) (hf : Integrable f μ)
    {S : X → X} (hS : MeasurePreserving S μ μ) (w d : ℕ) (c : ℝ) :
    (∫ x, |boxMean t y f w d (S x) - c| ∂μ) = ∫ x, |boxMean t y f w d x - c| ∂μ :=
  integral_observation_comp hS (((h.integrable_boxMean hf w d).aestronglyMeasurable.sub aestronglyMeasurable_const).norm)

variable [IsProbabilityMeasure μ] {l : Filter ι} {width height : ι → ℕ}

/-- Pullback by a commuting transformation also commutes with taking the L¹ limit. -/
theorem pullback_lpOrbitLimit_of_commute (ht : MeasurePreserving t μ μ) (hy : MeasurePreserving y μ μ)
    (hty : Function.Commute t y) (u : Lp ℝ 1 μ) :
    Lp.compMeasurePreserving t ht (lpOrbitLimit hy u) = lpOrbitLimit hy (Lp.compMeasurePreserving t ht u) := by
  have hlim := (Lp.isometry_compMeasurePreserving ht).continuous.continuousAt.tendsto.comp (tendsto_lpOrbitMean hy u)
  apply tendsto_nhds_unique hlim
  exact (tendsto_lpOrbitMean hy _).congr fun n => (pullback_lpOrbitMean ht hy hty n u).symm

/-- Iterated mean convergence itself needs neither ergodicity nor commutation. -/
theorem PairInvariant.tendsto_lpBoxMean (h : PairInvariant t y μ) (u : Lp ℝ 1 μ)
    (hw : Tendsto width l atTop) (hd : Tendsto height l atTop) :
    Tendsto (fun i => lpOrbitMean h.time (width i) (lpOrbitMean h.space (height i) u)) l
      (𝓝 (lpOrbitLimit h.time (lpOrbitLimit h.space u))) := by
  let v := lpOrbitLimit h.space u
  apply ((tendsto_lpOrbitMean h.time v).comp hw).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => dist_lpOrbitMean_le h.time (width i) v _) ?_
  simpa only [v, comp_apply, dist_self] using (tendsto_const_nhds (x := v)).dist ((tendsto_lpOrbitMean h.space u).comp hd)

theorem PairErgodic.iteratedLimit_ae_eq_integral (h : PairErgodic t y μ) (hty : Function.Commute t y)
    (u : Lp ℝ 1 μ) : ⇑(lpOrbitLimit h.time (lpOrbitLimit h.space u)) =ᵐ[μ] fun _ => ∫ x, u x ∂μ := by
  have hy : Lp.compMeasurePreserving y h.space (lpOrbitLimit h.time (lpOrbitLimit h.space u)) =
      lpOrbitLimit h.time (lpOrbitLimit h.space u) := by
    rw [pullback_lpOrbitLimit_of_commute h.space h.time hty.symm, pullback_lpOrbitLimit]
  simpa only [integral_lpOrbitLimit] using h.ae_eq_integral_of_pullbacks (pullback_lpOrbitLimit h.time _) hy

/-- Mean ergodic theorem for commuting jointly ergodic generators and arbitrary
diverging side lengths. The label may be signed and need not be in L². -/
theorem PairErgodic.tendsto_boxMean (h : PairErgodic t y μ) (hty : Function.Commute t y)
    (hf : Integrable f μ) (hw : Tendsto width l atTop) (hd : Tendsto height l atTop) :
    Tendsto (fun i => ∫ x, |boxMean t y f (width i) (height i) x - (∫ z, f z ∂μ)| ∂μ) l (𝓝 0) := by
  have hc := h.iteratedLimit_ae_eq_integral hty (hf.toL1 f)
  rw [integral_congr_ae hf.coeFn_toL1] at hc
  exact (tendsto_L1_iff_integral_abs_sub (fun i => coeFn_lpOrbitMean_of_ae h.time (width i)
    (coeFn_lpOrbitMean_of_ae h.space (height i) hf.coeFn_toL1)) hc).1 (h.toPairInvariant.tendsto_lpBoxMean _ hw hd)

/-- In particular this is convergence on `[0,N)²`. -/
theorem PairErgodic.tendsto_squareMean (h : PairErgodic t y μ) (hty : Function.Commute t y) (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, |boxMean t y f n n x - (∫ z, f z ∂μ)| ∂μ) atTop (𝓝 0) :=
  h.tendsto_boxMean hty hf tendsto_id tendsto_id

/-- Moving deterministic starts. E.g. for invertible generators `S i` can
be any product of positive or negative powers. -/
theorem PairErgodic.tendsto_boxMean_translated (h : PairErgodic t y μ) (hty : Function.Commute t y)
    (hf : Integrable f μ) {S : ι → X → X} (hS : ∀ i, MeasurePreserving (S i) μ μ)
    (hw : Tendsto width l atTop) (hd : Tendsto height l atTop) :
    Tendsto (fun i => ∫ x, |boxMean t y f (width i) (height i) (S i x) - (∫ z, f z ∂μ)| ∂μ) l (𝓝 0) := by
  simp_rw [fun i => h.toPairInvariant.integral_abs_boxMean_translate hf (hS i) (width i) (height i)]
  exact h.tendsto_boxMean hty hf hw hd

end E101.Stationary
