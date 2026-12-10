import Mathlib

/-! # Order properties of a projection onto continuous trajectories in real L²

This applies equally to trajectories under rational translations on a line and
to trajectories under all translations. The operators can be pullbacks under
measure-preserving maps. No identification of the factor with a sigma field is needed.
-/

noncomputable section
namespace HN
open Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Real L² inner products preserve nonnegativity on the positive cone. -/
theorem l2_inner_nonneg_of_nonneg {f g : Lp ℝ 2 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ inner ℝ f g := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [(Lp.coeFn_nonneg f).2 hf, (Lp.coeFn_nonneg g).2 hg] with t ht ht'
  exact (Real.inner_apply _ _).symm ▸ mul_nonneg ht ht'

/-- Positive and negative parts are orthogonal in real L², in the form used below. -/
theorem l2_inner_negPart (f : Lp ℝ 2 μ) : inner ℝ f (Lp.negPart f) = -‖Lp.negPart f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_negPart_eq_max f] with t ht
  simp only [Real.inner_apply, ht]
  by_cases ht' : f t ≤ 0
  · rw [max_eq_left (by linarith : 0 ≤ -(f t))]; ring
  · rw [max_eq_right (by linarith : -(f t) ≤ 0)]; ring

/-- The orthogonal projection of a nonnegative element to a closed real linear
subspace stable under positive parts is itself nonnegative. -/
theorem starProjection_nonneg_of_mem_posPart (K : Submodule ℝ (Lp ℝ 2 μ))
    [K.HasOrthogonalProjection] (hK : ∀ f ∈ K, Lp.posPart f ∈ K) {f : Lp ℝ 2 μ}
    (hf : 0 ≤ f) : 0 ≤ K.starProjection f := by
  let g := K.starProjection f
  have hg : g ∈ K := K.starProjection_apply_mem _
  have hgm : Lp.negPart g ∈ K := hK _ (K.neg_mem hg)
  have hm0 : 0 ≤ Lp.negPart g := (Lp.coeFn_nonneg _).1 <| by
    filter_upwards [Lp.coeFn_negPart_eq_max g] with t ht
    exact ht.symm ▸ le_max_right _ _
  have horth : inner ℝ (f - g) (Lp.negPart g) = 0 :=
    Submodule.starProjection_inner_eq_zero f _ hgm
  rw [inner_sub_left, l2_inner_negPart] at horth
  have hnorm : ‖Lp.negPart g‖ = 0 := by
    nlinarith [l2_inner_nonneg_of_nonneg hf hm0, sq_nonneg ‖Lp.negPart g‖, norm_nonneg (Lp.negPart g)]
  have hzero : Lp.negPart g = 0 := norm_eq_zero.mp hnorm
  apply (Lp.coeFn_nonneg g).1
  have hz := Lp.coeFn_negPart_eq_max g
  rw [hzero] at hz
  filter_upwards [hz, Lp.coeFn_zero ℝ 2 μ] with t ht ht'
  have hle := le_max_left (-(g t)) 0
  change (0 : ℝ) ≤ g t
  rw [← ht, ht'] at hle
  simpa using hle

/-- Stability of a continuous-trajectory subspace under positive parts. -/
theorem posPart_mem_continuous_subspace {A : Type*} [TopologicalSpace A]
    (K : Submodule ℝ (Lp ℝ 2 μ)) (T : A → Lp ℝ 2 μ → Lp ℝ 2 μ)
    (hK : ∀ f, f ∈ K ↔ Continuous (fun a => T a f))
    (hT : ∀ a f, T a (Lp.posPart f) = Lp.posPart (T a f)) :
    ∀ f ∈ K, Lp.posPart f ∈ K := by
  intro f hf
  apply (hK _).2
  simp only [hT]
  exact Lp.continuous_posPart.comp ((hK f).1 hf)

/-- The same test when continuity of the orbit is characterized just by its limit at zero. -/
theorem posPart_mem_tendsto_subspace {A : Type*} (l : Filter A)
    (K : Submodule ℝ (Lp ℝ 2 μ)) (T : A → Lp ℝ 2 μ → Lp ℝ 2 μ)
    (hK : ∀ f, f ∈ K ↔ Tendsto (fun a => T a f) l (𝓝 f))
    (hT : ∀ a f, T a (Lp.posPart f) = Lp.posPart (T a f)) :
    ∀ f ∈ K, Lp.posPart f ∈ K := by
  intro f hf
  apply (hK _).2
  simp only [hT]
  exact Lp.continuous_posPart.continuousAt.tendsto.comp ((hK f).1 hf)

/-- The pullback used for the translation representation preserves positive parts. -/
theorem l2_compMeasurePreserving_posPart {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {g : Ω → Ω'} (hg : MeasurePreserving g μ ν) (f : Lp ℝ 2 ν) :
    Lp.compMeasurePreserving g hg (Lp.posPart f) =
      Lp.posPart (Lp.compMeasurePreserving g hg f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.posPart f) hg,
    hg.quasiMeasurePreserving.ae_eq (Lp.coeFn_posPart f),
    Lp.coeFn_posPart (Lp.compMeasurePreserving g hg f), Lp.coeFn_compMeasurePreserving f hg]
    with t h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (h₃.trans (congrArg (fun v : ℝ => max v 0) h₄)).symm)

/-- The projection preserves a finite partition of unity, provided the constant
(sum) belongs to its target. The bounds use the usual almost-everywhere order. -/
theorem l2_project_partition {ι : Type*} [Fintype ι] (f : ι → Lp ℝ 2 μ)
    (K : Submodule ℝ (Lp ℝ 2 μ)) [K.HasOrthogonalProjection]
    (hK : ∀ g ∈ K, Lp.posPart g ∈ K) (hf : ∀ i, 0 ≤ f i) (one : Lp ℝ 2 μ)
    (hsum : ∑ i, f i = one) (hOne : one ∈ K) :
    (∑ i, K.starProjection (f i)) = one ∧
    ∀ i, 0 ≤ K.starProjection (f i) ∧ K.starProjection (f i) ≤ one := by
  have hsum' : (∑ i, K.starProjection (f i)) = one := by
    rw [← map_sum, hsum]
    exact Submodule.starProjection_eq_self_iff.2 hOne
  refine ⟨hsum', fun i => ⟨starProjection_nonneg_of_mem_posPart K hK (hf i), ?_⟩⟩
  rw [← hsum']
  exact Finset.single_le_sum (fun j _ => starProjection_nonneg_of_mem_posPart K hK (hf j))
    (Finset.mem_univ i)

end HN
