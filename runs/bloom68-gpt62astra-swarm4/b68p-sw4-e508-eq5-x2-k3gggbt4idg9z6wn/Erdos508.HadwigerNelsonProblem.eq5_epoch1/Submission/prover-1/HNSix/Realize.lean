import Submission.HNSix.BridgeSpec
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Realizing a continuous `L²` weight field as a measurable coloring of the plane. -/
noncomputable section
namespace HNSix
open MeasureTheory Set Filter TopologicalSpace Metric
open scoped Topology ENNReal

/-- A continuous family of real `L²` vectors has a product-measurable representative.
Section equality holds for *every* parameter, without any separability hypothesis on `Ω`. -/
theorem exists_jointlyMeasurable_l2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℂ → Lp ℝ 2 μ) (hf : Continuous f) :
    ∃ q : ℂ × Ω → ℝ, Measurable q ∧ ∀ x, (fun ω => q (x, ω)) =ᵐ[μ] f x := by
  classical
  let d := denseSeq ℂ
  let r (n : ℕ) := ((1 : ℝ) / 2) ^ n
  have ex (n : ℕ) (x : ℂ) : ∃ k, dist (f (d k)) (f x) < r n := by
    apply (denseRange_denseSeq ℂ).mem_nhds (s := f ⁻¹' ball (f x) (r n)) (x := x)
    exact hf.continuousAt (ball_mem_nhds _ (by dsimp [r]; positivity))
  let k (n : ℕ) (x : ℂ) := Nat.find (ex n x)
  have hk (n : ℕ) : Measurable (k n) := measurable_find (ex n) fun j =>
    (isOpen_lt (continuous_const.dist hf) continuous_const).measurableSet
  let a (n : ℕ) (x : ℂ) := f (d (k n x))
  let g (n : ℕ) (p : ℂ × Ω) := a n p.1 p.2
  have hm : Measurable (fun p : ℕ × Ω => f (d p.1) p.2) :=
    measurable_from_prod_countable_right fun j => (Lp.stronglyMeasurable (f (d j))).measurable
  have hg (n : ℕ) : Measurable (g n) := hm.comp (((hk n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun p => limsup (fun n => g n p) atTop, Measurable.limsup hg, fun x => ?_⟩
  let e (n : ℕ) := ⇑(a n x) - ⇑(f x)
  have he : ∑' n, eLpNorm (e n) 2 μ ≠ ∞ := by
    apply ne_top_of_le_ne_top summable_geometric_two.tsum_ofReal_ne_top
    apply ENNReal.tsum_le_tsum
    intro n
    change eLpNorm (⇑(a n x) - ⇑(f x)) 2 μ ≤ ENNReal.ofReal (r n)
    rw [← Lp.edist_def, edist_dist]
    exact ENNReal.ofReal_le_ofReal (Nat.find_spec (ex n x)).le
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fun n => (Lp.aestronglyMeasurable (a n x)).sub (Lp.aestronglyMeasurable (f x))) he] with ω hω
  apply Tendsto.limsup_eq
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm, g, e, Pi.sub_apply] using hω.tendsto_atTop_zero

private theorem product_zero {μ : Measure ProperColoring} (w : WeightField μ) (i : Hue)
    {x y : ℂ} (hxy : dist x y = 1) : ∀ᵐ ω ∂μ, w.W i x ω * w.W i y ω = 0 := by
  have hi : Integrable (fun ω => w.W i x ω * w.W i y ω) μ := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) (w.W i x) (w.W i y)
  apply (integral_eq_zero_iff_of_nonneg_ae (f := fun ω => w.W i x ω * w.W i y ω) ?_ hi).mp
  · simpa only [L2.inner_def, Real.inner_apply] using w.orth i x y hxy
  · filter_upwards [w.pos i x, w.pos i y] with ω hx hy using mul_nonneg hx hy

/-- Round the jointly measurable weights to a hue with positive weight. Each fixed edge
is properly colored almost surely (its exceptional samples may depend on the edge). -/
theorem WeightField.exists_jointColor {μ : Measure ProperColoring} (w : WeightField μ) :
    ∃ C : ℂ × ProperColoring → Hue, Measurable C ∧
      ∀ x y : ℂ, dist x y = 1 → ∀ᵐ ω ∂μ, C (x, ω) ≠ C (y, ω) := by
  classical
  choose q hq hrep using fun i => exists_jointlyMeasurable_l2 μ (w.W i) (w.cont i)
  let s (p : ℂ × ProperColoring) : Set Hue := {i | 0 < q i p}
  let pick (S : Set Hue) : Hue := if h : S.Nonempty then h.choose else 0
  let C := pick ∘ s
  have hs : Measurable s := measurable_set_iff.mpr fun i =>
    measurableSet_setOfPred.mp (measurableSet_lt measurable_const (hq i))
  refine ⟨C, (measurable_of_finite pick).comp hs, ?_⟩
  have hpos (x : ℂ) : ∀ᵐ ω ∂μ, 0 < w.W (C (x, ω)) x ω := by
    filter_upwards [ae_all_iff.2 (fun i => hrep i x), w.sum_one x] with ω hω hsum
    have hS : (s (x, ω)).Nonempty := by
      by_contra h
      have h0 : ∑ i, w.W i x ω ≤ 0 := Finset.sum_nonpos fun i _ =>
        le_of_not_gt fun hi => h ⟨i, show 0 < q i (x, ω) from (hω i).symm ▸ hi⟩
      linarith
    rw [← hω]
    change pick (s (x, ω)) ∈ s (x, ω)
    simpa only [pick, dif_pos hS] using hS.choose_spec
  intro x y hxy
  filter_upwards [hpos x, hpos y, ae_all_iff.2 (fun i => product_zero w i hxy)] with ω hx hy hz
  intro he
  rw [he] at hx
  exact (mul_pos hx hy).ne' (hz _)

/-- Any prescribed countable set of unit displacements can be realized simultaneously
by a single measurable coloring. -/
theorem WeightField.realize_countable {μ : Measure ProperColoring} [IsProbabilityMeasure μ]
    (w : WeightField μ) (D : Set ℂ) (hD : D.Countable) (hunit : ∀ u ∈ D, ‖u‖ = 1) :
    ∃ c : ℂ → Hue, Measurable c ∧ ∀ u ∈ D, ∀ᵐ x : ℂ, c x ≠ c (x + u) := by
  obtain ⟨C, hC, he⟩ := w.exists_jointColor
  have hd (u : ℂ) (hu : u ∈ D) : ∀ᵐ ω ∂μ, ∀ᵐ x : ℂ, C (x, ω) ≠ C (x + u, ω) := by
    apply (Measure.ae_ae_comm (μ := volume) (ν := μ) (p := fun x ω => C (x, ω) ≠ C (x + u, ω)) ?_).mp
    · exact ae_of_all _ fun x => he x (x + u) (by simpa [dist_eq_norm] using hunit u hu)
    · exact (measurableSet_eq_fun hC (hC.comp ((measurable_fst.add measurable_const).prodMk measurable_snd))).compl
  obtain ⟨ω, hω⟩ := ((ae_ball_iff hD).2 hd).exists
  exact ⟨fun x => C (x, ω), hC.comp (measurable_id.prodMk measurable_const), hω⟩

open scoped Pointwise

/-- A.e. avoidance is closed under limits of directions. Indeed, if a positive-measure
set `S` of starting points sees the same hue at displacement `u`, then `u + (S - S)`
contains a neighborhood of `u` by Steinhaus. We discard the countably many exceptional
sets first, so a collision in a dense direction is then an outright contradiction. -/
theorem ae_proper_of_dense_directions (c : ℂ → Hue) (hc : Measurable c) {d : ℕ → Circle}
    (hd : DenseRange d) (he : ∀ n, ∀ᵐ x : ℂ, c x ≠ c (x + (d n : ℂ))) :
    ∀ u : ℂ, ‖u‖ = 1 → ∀ᵐ x : ℂ, c x ≠ c (x + u) := by
  intro u hu
  let B := {x : ℂ | ∀ n, c x ≠ c (x + (d n : ℂ))}
  have hB : MeasurableSet B := (Measurable.forall fun n =>
    (hc.eq (hc.comp (measurable_id.add (measurable_const (a := (d n : ℂ)))))).not).setOf
  let S (i : Hue) := {x : ℂ | x ∈ B ∧ c x = i ∧ c (x + u) = i}
  have hz (i : Hue) : volume (S i) = 0 := by
    by_contra hn
    have hm : MeasurableSet (S i) := hB.inter ((hc.eq_const i).setOf.inter
      (((hc.comp (measurable_id.add measurable_const)).eq_const i).setOf))
    have hU := Measure.sub_mem_nhds_zero_of_addHaar_pos volume (S i) hm (pos_iff_ne_zero.mpr hn)
    let v : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
    have ht : Tendsto (fun z : Circle => (z : ℂ) - u) (𝓝 v) (𝓝 0) := by
      rw [← sub_self u]
      exact (continuous_subtype_val.sub continuous_const :
        Continuous (fun z : Circle => (z : ℂ) - u)).tendsto v
    obtain ⟨n, hn⟩ := hd.mem_nhds (ht hU)
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp hn
    have hdir : b + (d n : ℂ) = a + u := by
      change a - b = (d n : ℂ) - u at hab
      linear_combination -hab
    exact hb.1 n (by rw [hdir, hb.2.1, ha.2.2])
  filter_upwards [ae_all_iff.2 he, ae_all_iff.2 fun i => measure_eq_zero_iff_ae_notMem.mp (hz i)]
    with x hx hS
  exact fun h => hS (c x) ⟨hx, rfl, h.symm⟩

/-- Realize the continuous weight field by one Borel coloring. The null set of starting
points is allowed to depend on the unit displacement. -/
theorem WeightField.realize {μ : Measure ProperColoring} [IsProbabilityMeasure μ]
    (w : WeightField μ) : ∃ c : ℂ → Hue, Measurable c ∧
      ∀ u : ℂ, ‖u‖ = 1 → ∀ᵐ x : ℂ, c x ≠ c (x + u) := by
  let d := TopologicalSpace.denseSeq Circle
  obtain ⟨c, hc, he⟩ := w.realize_countable (range fun n => (d n : ℂ)) (countable_range _)
    (by rintro _ ⟨n, rfl⟩; exact Circle.norm_coe _)
  exact ⟨c, hc, ae_proper_of_dense_directions c hc (TopologicalSpace.denseRange_denseSeq Circle)
    (fun n => he _ ⟨n, rfl⟩)⟩

end HNSix
