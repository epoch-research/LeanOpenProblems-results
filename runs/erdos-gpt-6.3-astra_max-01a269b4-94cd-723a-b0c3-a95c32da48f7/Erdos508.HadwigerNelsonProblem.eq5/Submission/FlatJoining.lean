import Submission.Means
import Submission.FieldRotations

/-!
# A joining with vanishing nontrivial Fourier coefficients of the quotient

Independent sums of small shifts handle finitely many Fourier tests at once.
Realizing each shift as a chord gives a mixture of pairs of rotations with fixed
marginals. Compactness then lets us impose all the tests simultaneously.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace HN.Harm

/-! ### Simultaneous small waves -/

private def Mix.indepSum (m n : Mix) : Mix where
  I := m.I × n.I
  w ij := m.w ij.1 * n.w ij.2
  t ij := m.t ij.1 + n.t ij.2
  nonneg ij := mul_nonneg (m.nonneg _) (n.nonneg _)
  total := by rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, m.total, n.total, one_mul]

private lemma Mix.wave_indepSum (m n : Mix) (z : A) (χ : X) :
    (m.indepSum n).wave z χ = m.wave z χ * n.wave z χ := by
  dsimp only [wave, avg, indepSum]
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  simp only [mul_add, ev_add, smul_mul_smul_comm]

/-- Each frequency can be tested at its own positive tolerance. -/
private structure WaveTest where
  z : A
  nz : z ≠ 0
  ε : ℝ
  pos : 0 < ε

variable {μ : Measure X}

private lemma Thin.small_wave (ht : Thin μ) (a : WaveTest) {r : ℝ} (hr : 0 < r) :
    ∃ m : Mix, m.Small r ∧ (∫ χ, ‖m.wave a.z χ‖ ∂μ) < a.ε := by
  have hz := norm_pos_iff.mpr a.nz
  obtain ⟨m, hm, h⟩ := ht (r * ‖a.z‖) (mul_pos hr hz) a.ε a.pos
  refine ⟨{m with t := fun i => m.t i / a.z}, ?_, ?_⟩
  · intro i
    change ‖m.t i / a.z‖ < r
    rw [norm_div, div_lt_iff₀ hz]
    exact hm i
  · simpa only [Mix.wave, Mix.avg, mul_div_cancel₀ _ a.nz, one_mul] using h

private lemma Thin.small_waves [IsFiniteMeasure μ] (ht : Thin μ) (F : Finset WaveTest)
    {r : ℝ} (hr : 0 < r) :
    ∃ m : Mix, m.Small r ∧ ∀ a ∈ F, (∫ χ, ‖m.wave a.z χ‖ ∂μ) < a.ε := by
  classical
  induction F using Finset.induction_on generalizing r with
  | empty =>
    obtain ⟨m, hm, _⟩ := ht r hr 1 one_pos
    exact ⟨m, hm, by simp⟩
  | @insert a F _ ih =>
    obtain ⟨m, hm, ha⟩ := ht.small_wave a (half_pos hr)
    obtain ⟨n, hn, hF⟩ := ih (half_pos hr)
    refine ⟨m.indepSum n, ?_, ?_⟩
    · rintro ⟨i, j⟩
      exact (norm_add_le _ _).trans_lt ((add_lt_add (hm i) (hn j)).trans_eq (add_halves r))
    · intro b hb
      have hi := ((m.indepSum n).integrable_wave b.z μ).norm
      rcases Finset.mem_insert.mp hb with rfl | hb
      · refine (integral_mono hi (m.integrable_wave _ μ).norm ?_).trans_lt ha
        intro χ
        simp only [Mix.wave_indepSum, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (n.wave_le _ _)
      · refine (integral_mono hi (n.integrable_wave _ μ).norm ?_).trans_lt (hF b hb)
        intro χ
        simp only [Mix.wave_indepSum, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (m.wave_le _ _)

/-! ### Mixtures of pairs of rotations -/

private def quotientEv (z : A) : BoundedContinuousFunction (X × X) ℂ :=
  .mkOfCompact ⟨fun p => ev z (p.1 / p.2), by fun_prop⟩

private def joinings (ν : ProbabilityMeasure X) : Set (ProbabilityMeasure (X × X)) :=
  {J | J.map measurable_fst.aemeasurable = ν} ∩ {J | J.map measurable_snd.aemeasurable = ν}

/-- Realize the wave integral as a Fourier coefficient of the quotient. Both
projections of every term in the mixture preserve the original measure. -/
private lemma Mix.rotation_joining [IsProbabilityMeasure μ] (m : Mix) (hm : m.Small 2)
    (hr : Radial μ) :
    ∃ J ∈ joinings ⟨μ, inferInstance⟩, ∀ z : A,
      (∫ p, quotientEv z p ∂J) = ∫ χ, m.wave z χ ∂μ := by
  choose u v hu hv huv using fun i => chord (m.t i) (hm i).le
  let g (i : m.I) (χ : X) := (act (u i) χ, act (v i) χ)
  have hg (i : m.I) : Measurable (g i) :=
    ((continuous_act _).prodMk (continuous_act _)).measurable
  let w (i : m.I) : ℝ≥0 := ⟨m.w i, m.nonneg i⟩
  have hw : ∑ i, w i = 1 := NNReal.eq (by rw [NNReal.coe_sum]; exact m.total)
  let J : Measure (X × X) := ∑ i, w i • μ.map (g i)
  have marginal (f : X × X → X) (hf : Measurable f)
      (hp : ∀ i, MeasurePreserving (f ∘ g i) μ μ) : J.map f = μ := by
    unfold J
    rw [Measure.map_finset_sum' hf.aemeasurable]
    calc
      _ = ∑ i, w i • μ := Finset.sum_congr rfl fun i _ => by
        rw [Measure.map_smul, Measure.map_map hf (hg i), (hp i).map_eq]
      _ = μ := by rw [← Finset.sum_smul, hw, one_smul]
  have h₁ := marginal Prod.fst measurable_fst (fun i => hr _ (hu i))
  have h₂ := marginal Prod.snd measurable_snd (fun i => hr _ (hv i))
  have hprob : IsProbabilityMeasure J := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
    rw [h₁]
    infer_instance
  refine ⟨⟨J, hprob⟩, ⟨ProbabilityMeasure.toMeasure_injective h₁,
    ProbabilityMeasure.toMeasure_injective h₂⟩, ?_⟩
  intro z
  change (∫ p, quotientEv z p ∂J) = _
  dsimp only [J, Mix.wave, Mix.avg]
  rw [integral_finsetSum_measure (fun i _ => (quotientEv z).integrable _),
    integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_nnreal_measure, integral_map (hg i).aemeasurable
      (quotientEv z).continuous.aestronglyMeasurable, integral_smul]
    change m.w i • (∫ χ, ev z (act (u i) χ / act (v i) χ) ∂μ) = _
    simp_rw [ev_div, ev_act, ← ev_sub, ← sub_mul, huv i, mul_comm (m.t i)]
  · exact fun i _ => (integrable_ev (z * m.t i) μ).smul (m.w i)

/-! ### Weak compactness -/

private lemma compact_joinings (ν : ProbabilityMeasure X) : IsCompact (joinings ν) :=
  ((isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).inter
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const)).isCompact

private lemma continuous_quotient_integral (z : A) :
    Continuous (fun J : ProbabilityMeasure (X × X) => ∫ p, quotientEv z p ∂J) := by
  rw [continuous_iff_continuousAt]
  intro J
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 J)) (quotientEv z)

/-- A thin radial probability admits a self-joining for which the quotient
has zero Fourier coefficient at every nonzero frequency. -/
theorem Thin.joining {μ : Measure X} [IsProbabilityMeasure μ] (ht : Thin μ) (hr : Radial μ) :
    ∃ J : Measure (X × X), IsProbabilityMeasure J ∧ MeasurePreserving Prod.fst J μ ∧
      MeasurePreserving Prod.snd J μ ∧ ∀ z : A, z ≠ 0 → (∫ p, ev z (p.1 / p.2) ∂J) = 0 := by
  let ν : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  let C (a : WaveTest) : Set (ProbabilityMeasure (X × X)) :=
    {J | ‖∫ p, quotientEv a.z p ∂J‖ ≤ a.ε}
  have hc (a : WaveTest) : IsClosed (C a) :=
    isClosed_le (continuous_quotient_integral a.z).norm continuous_const
  have hf (F : Finset WaveTest) : (joinings ν ∩ ⋂ a ∈ F, C a).Nonempty := by
    obtain ⟨m, hm, hF⟩ := ht.small_waves F (r := 2) (by norm_num)
    obtain ⟨J, hJ, h⟩ := m.rotation_joining hm hr
    refine ⟨J, hJ, mem_iInter₂.mpr ?_⟩
    intro a ha
    change ‖∫ p, quotientEv a.z p ∂J‖ ≤ a.ε
    rw [h]
    exact (norm_integral_le_integral_norm _).trans (hF a ha).le
  obtain ⟨J, ⟨h₁, h₂⟩, hJ⟩ := (compact_joinings ν).inter_iInter_nonempty C hc hf
  refine ⟨J, J.property, ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure h₁⟩,
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure h₂⟩, ?_⟩
  intro z hz
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  exact mem_iInter.mp hJ ⟨z, hz, ε, hε⟩

end HN.Harm
