import Submission.HN.JointRepresentative
import Submission.HN.JointRounding

/-! # O5: from continuous orthogonal `L²` propensities to Borel classes -/

open MeasureTheory Set Filter

noncomputable section
namespace HNFormal.O5

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Orthogonality of two nonnegative real `L²` vectors means that their positive
supports do not meet, modulo a null set. -/
lemma ae_not_both_pos_of_inner_zero {v w : Lp ℝ 2 ν}
    (hv : ∀ᵐ ω ∂ν, 0 ≤ v ω) (hw : ∀ᵐ ω ∂ν, 0 ≤ w ω) (hvw : inner ℝ v w = 0) :
    ∀ᵐ ω ∂ν, ¬(0 < v ω ∧ 0 < w ω) := by
  have hn : 0 ≤ᵐ[ν] fun ω ↦ inner ℝ (v ω) (w ω) := by
    filter_upwards [hv, hw] with ω h₁ h₂ using (Real.inner_apply _ _).symm ▸ mul_nonneg h₁ h₂
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (L2.integrable_inner (𝕜 := ℝ) v w)).mp hvw
  filter_upwards [hz] with ω hω hpos
  exact (mul_pos hpos.1 hpos.2).ne' (by simpa only [Real.inner_apply, Pi.zero_apply] using hω)

/-- The `L²` sum-to-one equation implies that some label is strictly positive a.e. -/
lemma ae_exists_pos_of_sum_one [IsFiniteMeasure ν] {v : Fin k → Lp ℝ 2 ν}
    (hs : ∑ i, v i = Lp.const 2 ν (1 : ℝ)) : ∀ᵐ ω ∂ν, ∃ i, 0 < v i ω := by
  have h := Lp.coeFn_fun_finsetSum Finset.univ v
  rw [hs] at h
  filter_upwards [h, Lp.coeFn_const 2 ν (1 : ℝ)] with ω he hc
  have h' : ∑ i, v i ω = 1 := he.symm.trans hc
  by_contra! hn
  have := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ hn i)
  linarith

/-- For any jointly measurable representatives, the rounded partition works for
almost every sample. In particular no measurability of point evaluation on `L²` is assumed. -/
theorem ae_rounded [IsFiniteMeasure ν] (σ : Measure ℂ) [SFinite σ]
    (hu : ∀ᵐ u ∂σ, ‖u‖ = 1) (F : Fin k → ℂ → Lp ℝ 2 ν)
    {f : Fin k → ℂ × Ω → ℝ} (hm : ∀ i, Measurable (f i))
    (hrep : ∀ i x, (fun ω ↦ f i (x, ω)) =ᵐ[ν] ⇑(F i x))
    (hn : ∀ i x, ∀ᵐ ω ∂ν, 0 ≤ F i x ω)
    (hs : ∀ x, ∑ i, F i x = Lp.const 2 ν (1 : ℝ))
    (ho : ∀ i x u, ‖u‖ = 1 → inner ℝ (F i x) (F i (x + u)) = 0) :
    ∀ᵐ ω ∂ν, Rounded σ (positiveClass f ω) := by
  apply ae_rounded_of_positive_sections σ hm
  · intro x
    filter_upwards [ae_exists_pos_of_sum_one (hs x), ae_all_iff.mpr fun i ↦ hrep i x]
      with ω ⟨i, hi⟩ eqs
    exact ⟨i, (eqs i).symm ▸ hi⟩
  · intro i
    have hz : ∀ᵐ z ∂(volume.prod σ : Measure (ℂ × ℂ)), ‖z.2‖ = 1 :=
      Measure.quasiMeasurePreserving_snd.ae hu
    filter_upwards [hz] with z hunit
    filter_upwards [ae_not_both_pos_of_inner_zero (hn i z.1) (hn i (z.1 + z.2))
      (ho i z.1 z.2 hunit), hrep i z.1, hrep i (z.1 + z.2)] with ω h e₁ e₂
    simpa only [e₁, e₂] using h

/-- **O5.** For a given unit-supported Borel step law there exists a disjoint Borel
partition modulo area-zero with no same-class edges modulo `volume.prod σ`. The classes
come from positive propensity rounding of a single sample. -/
theorem exists_rounded [IsProbabilityMeasure ν] (σ : Measure ℂ) [SFinite σ]
    (hu : ∀ᵐ u ∂σ, ‖u‖ = 1) (F : Fin k → ℂ → Lp ℝ 2 ν)
    (hF : ∀ i, Continuous (F i)) (hn : ∀ i x, ∀ᵐ ω ∂ν, 0 ≤ F i x ω)
    (hs : ∀ x, ∑ i, F i x = Lp.const 2 ν (1 : ℝ))
    (ho : ∀ i x u, ‖u‖ = 1 → inner ℝ (F i x) (F i (x + u)) = 0) :
    ∃ B : Fin k → Set ℂ, Rounded σ B := by
  choose f hm hrep using fun i ↦ exists_joint_representative (hF i)
  obtain ⟨ω, hω⟩ := (ae_rounded σ hu F hm hrep hn hs ho).exists
  exact ⟨positiveClass f ω, hω⟩

/-- Unbundled conclusion in both Fubini orders. The Borel sets are even disjoint
as sets (not merely modulo null sets). -/
theorem exists_borel_partition [IsProbabilityMeasure ν] (σ : Measure ℂ) [SFinite σ]
    (hu : ∀ᵐ u ∂σ, ‖u‖ = 1) (F : Fin k → ℂ → Lp ℝ 2 ν)
    (hF : ∀ i, Continuous (F i)) (hn : ∀ i x, ∀ᵐ ω ∂ν, 0 ≤ F i x ω)
    (hs : ∀ x, ∑ i, F i x = Lp.const 2 ν (1 : ℝ))
    (ho : ∀ i x u, ‖u‖ = 1 → inner ℝ (F i x) (F i (x + u)) = 0) :
    ∃ B : Fin k → Set ℂ, (∀ i, MeasurableSet (B i)) ∧
      (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧ (∀ᵐ x ∂(volume : Measure ℂ), ∃! i, x ∈ B i) ∧
      (∀ i, ∀ᵐ x ∂(volume : Measure ℂ), ∀ᵐ u ∂σ, ¬(x ∈ B i ∧ x + u ∈ B i)) ∧
      (∀ i, ∀ᵐ u ∂σ, ∀ᵐ x ∂(volume : Measure ℂ), ¬(x ∈ B i ∧ x + u ∈ B i)) := by
  obtain ⟨B, h⟩ := exists_rounded σ hu F hF hn hs ho
  exact ⟨B, h.meas, h.disj, h.unique_ae, h.area_first, h.step_first⟩

end HNFormal.O5
