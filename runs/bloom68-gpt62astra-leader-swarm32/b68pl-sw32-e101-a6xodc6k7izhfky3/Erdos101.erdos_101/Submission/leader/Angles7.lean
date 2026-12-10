import Submission.PalmCore11

/-!
# A positive uniform angle and speed cut with simultaneous conditional rates

First cut the hot set by countably many measurable speed and angle tests. Only
then prune for conditional density, so that the four final rates are those of
`K` itself, computed under the original ambient probability measure.
-/

namespace Erdos101.Angles7

open MeasureTheory Filter Set Topology

noncomputable section

/-- The coordinate expression of `Erdos101.Seed.Ordinal.wedge` (OrdinalSeed21).
Using the expression directly keeps that geometric import out of this module. -/
abbrev det (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

private def good (v : Fin 4 → Ω → ℂ) (n : ℕ) (x : Ω) : Prop :=
  (∀ i, ‖v i x‖ ≤ (n : ℝ) + 1) ∧ ∀ i j, i ≠ j →
    (1 / ((n : ℝ) + 1)) * ‖v i x‖ ^ 2 * ‖v j x‖ ^ 2 ≤ det (v i x) (v j x) ^ 2

private lemma measurable_good (v : Fin 4 → Ω → ℂ) (hv : ∀ i, Measurable (v i)) (n : ℕ) :
    MeasurableSet {x | good v n x} := by
  apply Measurable.setOf
  unfold good det
  fun_prop

omit m₀ in
private lemma eventually_good (v : Fin 4 → Ω → ℂ) (x : Ω)
    (hd : ∀ i j, i ≠ j → det (v i x) (v j x) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, good v n x := by
  apply Eventually.and
  · apply eventually_all.mpr; intro i
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖v i x‖] with n hn
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  · apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have lim : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * ‖v i x‖ ^ 2 * ‖v j x‖ ^ 2)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖v i x‖ ^ 2)).mul_const
          (‖v j x‖ ^ 2)
    exact (lim.eventually_lt_const (sq_pos_of_ne_zero (hd i j hij))).mono fun _ hn _ => hn.le

/-- Uniform speed and angle bounds hold *everywhere* on a single measurable
positive-mass subfamily. No finiteness or normalization of `μ` is needed here. -/
theorem exists_uniform_cut (μ : Measure Ω) (H : Set Ω) (hH : MeasurableSet H) (hpos : 0 < μ H)
    (v : Fin 4 → Ω → ℂ) (hv : ∀ i, Measurable (v i))
    (htrans : ∀ᵐ x ∂μ, x ∈ H → ∀ i j, i ≠ j → det (v i x) (v j x) ≠ 0) :
    ∃ (J : Set Ω) (θ U : ℝ), MeasurableSet J ∧ J ⊆ H ∧ 0 < μ J ∧ 0 < θ ∧ 1 ≤ U ∧
      ∀ x ∈ J, (∀ i, ‖v i x‖ ≤ U) ∧ ∀ i j, i ≠ j →
        θ * ‖v i x‖ ^ 2 * ‖v j x‖ ^ 2 ≤ det (v i x) (v j x) ^ 2 := by
  let D (n : ℕ) := H ∩ {x | good v n x}
  have hcover : H ≤ᵐ[μ] ⋃ n, D n := by
    filter_upwards [htrans] with x hx hxH
    obtain ⟨n, hn⟩ := (eventually_good v x (hx hxH)).exists
    exact mem_iUnion.mpr ⟨n, hxH, hn⟩
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (hpos.trans_le (measure_mono_ae hcover)).ne'
  refine ⟨D n, 1 / ((n : ℝ) + 1), (n : ℝ) + 1, hH.inter (measurable_good v hv n),
    inter_subset_left, hn, by positivity, ?_, fun _ hx => hx.2⟩
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

/-- Uniform angle and speed cut, pruned for all four sub-sigma algebras at
once. The lower bounds use `μ[K.indicator 1 | m i]`, not the conditional rates
of the unpruned cut, nor conditional expectations under a restricted measure. -/
theorem exists_cut (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : Fin 4 → MeasurableSpace Ω) (hm : ∀ i, m i ≤ m₀)
    (H : Set Ω) (hH : MeasurableSet H) (hpos : 0 < μ H)
    (v : Fin 4 → Ω → ℂ) (hv : ∀ i, Measurable (v i))
    (htrans : ∀ᵐ x ∂μ, x ∈ H → ∀ i j, i ≠ j → det (v i x) (v j x) ≠ 0) :
    ∃ (K : Set Ω) (θ U ρ : ℝ), MeasurableSet K ∧ K ⊆ H ∧ 0 < μ K ∧
      0 < θ ∧ 1 ≤ U ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      (∀ᵐ x ∂μ, x ∈ K → ∀ i,
        ρ ≤ (μ[K.indicator (1 : Ω → ℝ) | m i]) x ∧ ‖v i x‖ ≤ U) ∧
      (∀ᵐ x ∂μ, x ∈ K → ∀ i j, i ≠ j →
        θ * ‖v i x‖ ^ 2 * ‖v j x‖ ^ 2 ≤ det (v i x) (v j x) ^ 2) := by
  obtain ⟨J, θ, U, hJ, hJH, hJpos, hθ, hU, hb⟩ := exists_uniform_cut μ H hH hpos v hv htrans
  have hJreal : 0 < μ.real J := ENNReal.toReal_pos hJpos.ne' (measure_ne_top μ J)
  let a := μ.real J / 8
  have ha : 0 < a := div_pos hJreal (by norm_num)
  obtain ⟨G, _, hK, hretain, hG⟩ := PalmCore.exists_dense_core μ m hm J hJ a ha
  let K := J ∩ ⋂ i, G i
  have hmass : μ.real J ≤ μ.real K + a * 4 := by simpa only [Fintype.card_fin, Nat.cast_ofNat] using hretain
  have hKreal : 0 < μ.real K := by dsimp [a] at hmass; linarith
  refine ⟨K, θ, U, a / 2, hK, inter_subset_left.trans hJH, (ENNReal.toReal_pos_iff.mp hKreal).1,
    hθ, hU, by positivity, ?_, ?_, ?_⟩
  · dsimp [a]; linarith [measureReal_le_one (μ := μ) (s := J)]
  · filter_upwards [ae_all_iff.mpr hG] with x hx hxK i
    exact ⟨hx i (mem_iInter.mp hxK.2 i), (hb x hxK.1).1 i⟩
  · exact Eventually.of_forall fun x hxK => (hb x hxK.1).2

end

end Erdos101.Angles7
