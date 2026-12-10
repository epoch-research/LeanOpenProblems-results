import FormalConjecturesUtil

/-!
# Subsequence stability of measurable colorings under translation

Compare each color class inside a ball with its small translates. Choose one
subsequence with summable symmetric-difference errors on growing balls. The
resulting almost-everywhere statement for plane volume pulls back along any
sum of two steps with absolutely continuous law.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal symmDiff

namespace HNReg

/-- On sets of finite volume, preimages under converging translations converge
in the symmetric-difference distance. -/
private lemma tendsto_translate_symmDiff {s : Set ℂ} (hs : MeasurableSet s)
    (hvol : volume s ≠ ∞) {xₙ : ℕ → ℂ} {x : ℂ} (hx : Tendsto xₙ atTop (𝓝 x)) :
    Tendsto (fun k ↦ volume (((fun z ↦ xₙ k + z) ⁻¹' s) ∆ ((fun z ↦ x + z) ⁻¹' s)))
      atTop (𝓝 0) := by
  let τ : C(ℂ, C(ℂ, ℂ)) := (⟨fun p ↦ p.1 + p.2, continuous_add⟩ : C(ℂ × ℂ, ℂ)).curry
  have hmp (y : ℂ) : MeasurePreserving (τ y) volume volume := measurePreserving_add_left volume y
  have hτ : Tendsto (fun k ↦ τ (xₙ k)) atTop (𝓝 (τ x)) := (τ.continuous.tendsto x).comp hx
  exact tendsto_measure_symmDiff_preimage_nhds_zero (μ := volume) (ν := volume)
    (f := fun k ↦ τ (xₙ k)) (g := τ x) (s := s) hτ
    (.of_forall fun k ↦ hmp (xₙ k)) (hmp x) hs.nullMeasurableSet hvol

/-- There is a single subsequence giving eventual color equality at almost
every plane point, even if the original color classes have infinite volume. -/
theorem exists_subseq_translate_volume_ae {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {f : ℂ → α} (hf : Measurable f)
    {xₙ : ℕ → ℂ} {x : ℂ} (hx : Tendsto xₙ atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂volume, ∀ᶠ n in atTop,
      f (xₙ (φ n) + z) = f (x + z) := by
  let S (n : ℕ) (a : α) := Metric.ball (0 : ℂ) n ∩ f ⁻¹' {a}
  have hS (n : ℕ) (a : α) : MeasurableSet (S n a) :=
    Metric.isOpen_ball.measurableSet.inter (hf (measurableSet_singleton a))
  have hvol (n : ℕ) (a : α) : volume (S n a) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono inter_subset_left)
  let D (n k : ℕ) (a : α) := ((fun z ↦ xₙ k + z) ⁻¹' S n a) ∆ ((fun z ↦ x + z) ⁻¹' S n a)
  have hsmall (n : ℕ) : ∀ᶠ k in atTop, ∀ a : α, volume (D n k a) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    apply eventually_all.mpr
    intro a
    exact ENNReal.tendsto_nhds_zero.mp (tendsto_translate_symmDiff (hS n a) (hvol n a) hx)
      _ (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n)
  obtain ⟨φ, hφ, hD⟩ := extraction_forall_of_eventually hsmall
  have hgood (a : α) : ∀ᵐ z ∂volume, ∀ᶠ n in atTop, z ∉ D n (φ n) a := by
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun n ↦ hD n a))
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ae_all_iff.mpr hgood] with z hz
  have hball : ∀ᶠ n : ℕ in atTop, x + z ∈ Metric.ball (0 : ℂ) n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (dist (x + z) 0))
  filter_upwards [hball, hz (f (x + z))] with n hn hnot
  have hmem : x + z ∈ S n (f (x + z)) := ⟨hn, rfl⟩
  have hmem' : xₙ (φ n) + z ∈ S n (f (x + z)) := by
    by_contra h
    exact hnot (Or.inr ⟨hmem, h⟩)
  exact hmem'.2

/-- If the sum of two independent `σ`-steps has absolutely continuous law,
there is a subsequence giving eventual color equality for almost every first
step and almost every second step. -/
theorem exists_subseq_translate_ae {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (σ : Measure ℂ) [IsProbabilityMeasure σ]
    (hsum : (Measure.map (fun p : ℂ × ℂ ↦ p.1 + p.2) (σ.prod σ)).AbsolutelyContinuous volume)
    {f : ℂ → α} (hf : Measurable f) {xₙ : ℕ → ℂ} {x : ℂ}
    (hx : Tendsto xₙ atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ u ∂σ, ∀ᵐ v ∂σ, ∀ᶠ n in atTop,
      f (xₙ (φ n) + u + v) = f (x + u + v) := by
  obtain ⟨φ, hφ, h⟩ := exists_subseq_translate_volume_ae hf hx
  have hmap : Measure.QuasiMeasurePreserving (fun p : ℂ × ℂ ↦ p.1 + p.2) (σ.prod σ) volume :=
    ⟨measurable_add, hsum⟩
  refine ⟨φ, hφ, ?_⟩
  simpa only [add_assoc] using Measure.ae_ae_of_ae_prod (hmap.ae h)

end HNReg
