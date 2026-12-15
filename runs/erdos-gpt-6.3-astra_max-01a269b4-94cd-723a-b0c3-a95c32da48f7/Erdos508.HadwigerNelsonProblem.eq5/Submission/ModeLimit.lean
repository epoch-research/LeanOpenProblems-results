import Submission.Modes
import Submission.MeanCenter

/-!
# The continuous part of the representation

For the center `v` of small translation averages, the orbit `modulate · v`
is uniformly continuous. This forces the same small averages applied to `v`
to converge to `v`. On the other hand their pointwise limit, after passage
to a subsequence, is `v²`. Thus `v` is an indicator and the part of the
measure where `v` vanishes is thin.
-/

open MeasureTheory Set Filter Topology
noncomputable section
namespace HN.Harm

section

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : Measure Ω}

lemma Mix.avg_ae (m : Mix) {f : A → Lp E 2 ν} {g : A → Ω → E}
    (h : ∀ z, (f z : Ω → E) =ᵐ[ν] g z) :
    (fun ω => (m.avg f) ω) =ᵐ[ν] fun ω => m.avg fun z => g z ω := by
  have he : ∀ᵐ ω ∂ν, ∀ i, (m.w i • f (m.t i) : Lp E 2 ν) ω = m.w i • g (m.t i) ω := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (m.w i) (f (m.t i)),h (m.t i)] with ω h₁ h₂
    rw [h₁,Pi.smul_apply,h₂]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  exact he.mono fun ω hω => Finset.sum_congr rfl fun i _ => hω i

omit [NormedSpace ℝ E] in
lemma seq_almost_everywhere {f : ℕ → Lp E 2 ν} {v : Lp E 2 ν} {g : ℕ → Ω → E}
    (h : Tendsto f atTop (𝓝 v)) (he : ∀ n, (f n : Ω → E) =ᵐ[ν] g n) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂ν, Tendsto (fun n => g (k n) ω) atTop (𝓝 (v ω)) := by
  obtain ⟨k,hk,hl⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [hl,ae_all_iff.mpr he] with ω hω hω'
  exact hω.congr (fun n => hω' (k n))

end

variable {μ : Measure X} [IsFiniteMeasure μ]

private lemma choose_limit (hr : Radial μ) :
    ∃ (v : H μ) (m : ℕ → Mix),
      (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, (m n).Small r) ∧
      Tendsto (fun n => (m n).avg (mode μ)) atTop (𝓝 v) ∧
      UniformContinuous (fun z => modulate z v) ∧
      ∀ u : A, ‖u‖ = 1 → (fun χ => v (act u χ)) =ᵐ[μ] v := by
  obtain ⟨v,m,hs,ht,h⟩ := Mix.center (mode μ)
  refine ⟨v,m,hs,ht,Metric.uniformContinuous_iff.mpr ?_,?_⟩
  · intro ε hε
    obtain ⟨r,hr,hT⟩ := h ε hε
    refine ⟨r,hr,fun z w hzw => ?_⟩
    rw [modulate_dist]
    rw [dist_eq_norm] at hzw
    refine hT _ fun t ht => ⟨z-w+t,?_,modulate_mode μ _ _⟩
    rw [two_mul]
    exact (norm_add_le _ _).trans_lt (add_lt_add hzw ht)
  · intro u hu
    have he : Lp.compMeasurePreservingₗᵢ ℝ _ (hr u hu) v = v := by
      apply dist_le_zero.mp
      apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      obtain ⟨r,hr',hT⟩ := h ε hε
      refine (hT _ fun z hz => ⟨u*z,?_,rotate_mode hr hu z⟩).le
      rw [norm_mul,hu,one_mul]
      linarith
    have hae : (Lp.compMeasurePreservingₗᵢ ℝ _ (hr u hu) v : X → ℂ) =ᵐ[μ]
        fun χ => v (act u χ) := Lp.coeFn_compMeasurePreserving _ _
    rw [he] at hae
    exact hae.symm

variable {v : H μ} {m : ℕ → Mix}

omit [IsFiniteMeasure μ] in
private lemma modulate_limit (hc : UniformContinuous (fun z => modulate z v))
    (hs : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, (m n).Small r) :
    Tendsto (fun n => (m n).avg fun z => modulate z v) atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr,hδ⟩ := Metric.uniformContinuous_iff.mp hc ε hε
  filter_upwards [hs r hr] with n hn
  apply (convex_ball v ε).sum_mem (fun i _ => (m n).nonneg i) (m n).total
  intro i _
  have hi : dist ((m n).t i) 0 < r := by rw [dist_zero_right]; exact hn i
  simpa only [Metric.mem_ball,modulate_zero] using hδ hi

private lemma avg_wave (μ : Measure X) [IsFiniteMeasure μ] (q : Mix) :
    (fun χ => q.avg (mode μ) χ) =ᵐ[μ] fun χ => q.wave 1 χ := by
  simpa only [Mix.wave, one_mul] using q.avg_ae (mode_ae μ)

omit [IsFiniteMeasure μ] in
private lemma avg_modulate (v : H μ) (q : Mix) :
    (fun χ => q.avg (fun z => modulate z v) χ) =ᵐ[μ] fun χ => q.wave 1 χ * v χ := by
  simpa only [Mix.wave, Mix.avg,one_mul,Finset.sum_mul,smul_mul_assoc] using
    q.avg_ae (fun z => modulate_ae z v)

private lemma idempotent (hs : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, (m n).Small r)
    (ht : Tendsto (fun n => (m n).avg (mode μ)) atTop (𝓝 v))
    (hc : UniformContinuous (fun z => modulate z v)) :
    ∀ᵐ χ ∂μ, v χ = 0 ∨ v χ = 1 := by
  obtain ⟨k,hk,hkl⟩ := seq_almost_everywhere ht (fun n => avg_wave μ (m n))
  obtain ⟨l,hl,hll⟩ := seq_almost_everywhere ((modulate_limit hc hs).comp hk.tendsto_atTop)
    (fun n => avg_modulate v (m (k n)))
  filter_upwards [hkl,hll] with χ hχ hχ'
  have he : v χ * v χ = v χ :=
    tendsto_nhds_unique ((hχ.comp hl.tendsto_atTop).mul_const (v χ)) hχ'
  exact or_iff_not_imp_left.mpr fun hn => mul_left_cancel₀ hn (he.trans (mul_one _).symm)

private lemma thin_zero_set (hs : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, (m n).Small r)
    (ht : Tendsto (fun n => (m n).avg (mode μ)) atTop (𝓝 v)) :
    Thin (μ.restrict {χ | v χ = 0}) := by
  let S := {χ | v χ = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (Lp.stronglyMeasurable v).measurable
    measurable_const
  obtain ⟨k,hk,hkl⟩ := seq_almost_everywhere ht (fun n => avg_wave μ (m n))
  let f (n : ℕ) (χ : X) := ‖(m (k n)).wave 1 χ‖
  have hf : ∀ᵐ χ ∂μ.restrict S, Tendsto (fun n => f n χ) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae hkl,ae_restrict_mem hS] with χ hχ (hz : v χ = 0)
    simpa only [f,hz,norm_zero] using hχ.norm
  have ht' : Tendsto (fun n => ∫ χ in S, f n χ ∂μ) atTop (𝓝 0) := by
    have hle (n : ℕ) : ∀ᵐ χ ∂μ.restrict S, ‖f n χ‖ ≤ (1:ℝ) :=
      .of_forall fun χ => by unfold f; rw [norm_norm]; exact Mix.wave_le _ _ _
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := μ.restrict S) (F := f) (f := fun _ => 0) (fun _ => 1)
      (fun n => ((m (k n)).continuous_wave 1).norm.aestronglyMeasurable)
      (integrable_const _) hle hf
  intro r hr ε hε
  obtain ⟨n,hn,hε'⟩ := ((hk.tendsto_atTop.eventually (hs r hr)).and
    (ht'.eventually_lt_const hε)).exists
  exact ⟨m (k n),hn,hε'⟩

/-- The part where the limit vanishes is invariant and thin. -/
theorem Radial.split (hr : Radial μ) :
    ∃ (v : H μ) (m : ℕ → Mix),
      Tendsto (fun n => (m n).avg (mode μ)) atTop (𝓝 v) ∧
      UniformContinuous (fun z => modulate z v) ∧
      (∀ᵐ χ ∂μ, v χ = 0 ∨ v χ = 1) ∧
      Thin (μ.restrict {χ | v χ = 0}) ∧ Radial (μ.restrict {χ | v χ = 0}) := by
  obtain ⟨v,m,hs,ht,hc,hrv⟩ := choose_limit hr
  refine ⟨v,m,ht,hc,idempotent hs ht hc,thin_zero_set hs ht,fun u hu => ?_⟩
  have hm : MeasurableSet {χ | v χ = 0} := measurableSet_eq_fun
    (Lp.stronglyMeasurable v).measurable measurable_const
  have he : act u ⁻¹' {χ | v χ = 0} =ᵐ[μ] {χ | v χ = 0} := by
    filter_upwards [hrv u hu] with χ hχ
    exact propext (show v (act u χ) = 0 ↔ v χ = 0 by rw [hχ])
  have hp := (hr u hu).restrict_preimage hm
  rwa [Measure.restrict_congr_set he] at hp

end HN.Harm
