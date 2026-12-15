import Submission.FlatJoining
import Submission.Collision
import Submission.SpanSuccess
import Submission.RateLimit
import Submission.CheapRules

/-!
# Fourier rigidity for radial measures

A thin radial measure has zero first Fourier coefficient. Otherwise we have
a positive compact prediction set `K`. Condition on the event that a rotation
into `K` is possible. Almost surely the successful directions now generate
a nonzero integer, and each successful direction has negligible trajectory
description rate. But we can couple two such samples so that their character
quotient has all its nontrivial Fourier coefficients zero. This is impossible
even on the part of that coupling where we use fixed recipes to generate a
common integer from successful directions in each copy.
-/

open MeasureTheory Set Filter Topology
noncomputable section
namespace HN.Harm

private def generates {n : ℕ} (u : Fin n → A) : Prop :=
  (∀ i, ‖u i‖ = 1) ∧ ∃ (m : ℕ) (b : Fin n → ℤ), 0 < m ∧ (∑ i, b i • u i) = (m : A)

private abbrev Recipe := Σ n, {u : Fin n → A // generates u}

private def sites (K : Set X) (s : Recipe) : Set X := {χ | ∀ i, act (s.2.val i) χ ∈ K}

variable {μ : Measure X} {K : Set X}

private lemma sites_meas (hK : MeasurableSet K) (s : Recipe) : MeasurableSet (sites K s) := by
  unfold sites
  rw [ofPred_forall]
  exact .iInter fun _ => hK.preimage (continuous_act _).measurable

private lemma exists_sites [IsFiniteMeasure μ] (hr : Radial μ) (hK : MeasurableSet K)
    (hu : ∀ᵐ χ ∂μ, Usable K χ) : ∀ᵐ χ ∂μ, ∃ s : Recipe, χ ∈ sites K s := by
  filter_upwards [hu,spanning_ae hr hK] with χ hχ h
  obtain ⟨n,m,u,b,hm,hs,hi⟩ := h hχ
  exact ⟨⟨n,u,fun i => (hi i).1,m,b,hm,hs⟩,fun i => (hi i).2⟩

variable {J : Measure (X × X)} [IsProbabilityMeasure J]

private lemma cheap_multiple [IsProbabilityMeasure μ] (hr : Radial μ) (hK : MeasurableSet K)
    (hc : Cheap μ K id) {f : X × X → X} (hf : MeasurePreserving f J μ)
    {E : Set (X × X)} {s : Recipe} (hs : E ⊆ f ⁻¹' sites K s) :
    ∃ m : ℕ, 0 < m ∧ ∀ l : ℕ, Cheap J E (fun p => act ((l*m : ℕ) : A) (f p)) := by
  obtain ⟨hu,m,b,hm,he⟩ := s.2.property
  refine ⟨m,hm,fun l => ?_⟩
  have he' : (∑ i, ((l:ℤ) * b i) • s.2.val i) = ((l*m : ℕ) : A) := by
    simp_rw [mul_smul, ← Finset.smul_sum, he, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_mul]
  apply Cheap.linear he'
  intro i
  exact hc.pull hK ((hr (s.2.val i) (hu i)).comp hf) (fun _ h => hs h i)

private lemma pair_null [IsProbabilityMeasure μ] (hr : Radial μ) (hK : MeasurableSet K)
    (hc : Cheap μ K id) (hl : MeasurePreserving Prod.fst J μ) (hr' : MeasurePreserving Prod.snd J μ)
    (h0 : ∀ z : A, z ≠ 0 → (∫ p, ev z (p.1 / p.2) ∂J) = 0) (s t : Recipe) :
    J (sites K s ×ˢ sites K t) = 0 := by
  let E := sites K s ×ˢ sites K t
  obtain ⟨m,hm,hM⟩ := cheap_multiple hr hK hc hl (s := s) (E := E) (fun _ h => h.1)
  obtain ⟨n,hn,hN⟩ := cheap_multiple hr hK hc hr' (s := t) (E := E) (fun _ h => h.2)
  have h := hM n
  rw [Nat.mul_comm] at h
  refine (h.div (hN m)).null ((sites_meas hK s).prod (sites_meas hK t)) (by fun_prop) ?_
  intro z hz
  have hmn : ((m*n : ℕ) : A) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'
  simpa only [ev_div,ev_act] using h0 _ (mul_ne_zero hmn hz)

private lemma no_usable [IsProbabilityMeasure μ] (ht : Thin μ) (hr : Radial μ)
    (hk : IsCompact K) (hp : Predicts K) (hu : ∀ᵐ χ ∂μ, Usable K χ) : False := by
  obtain ⟨J,hJ,hl,hr',h0⟩ := ht.joining hr
  have hsite := exists_sites hr hk.measurableSet hu
  have hpair : ∀ᵐ p ∂J, ∀ s t : Recipe, p ∉ sites K s ×ˢ sites K t :=
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => measure_eq_zero_iff_ae_notMem.mp
      (pair_null hr hk.measurableSet (hp.cheap hk hr) hl hr' h0 s t)
  obtain ⟨p,hp',⟨s,hs⟩,⟨t,ht'⟩⟩ := (hpair.and
    ((hl.quasiMeasurePreserving.ae hsite).and (hr'.quasiMeasurePreserving.ae hsite))).exists
  exact hp' s t ⟨hs,ht'⟩

open ProbabilityTheory in
private lemma Thin.cond [IsFiniteMeasure μ] (ht : Thin μ) {S : Set X} (hS : μ S ≠ 0) :
    Thin (ProbabilityTheory.cond μ S) := by
  intro r hr ε hε
  have hp := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ S))
    (ENNReal.inv_ne_top.mpr hS)
  obtain ⟨m,hm,he⟩ := ht r hr _ (div_pos hε hp)
  refine ⟨m,hm,?_⟩
  rw [ProbabilityTheory.cond, integral_smul_measure,smul_eq_mul,mul_comm,← lt_div_iff₀ hp]
  exact (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => norm_nonneg _)
    (m.integrable_wave _ μ).norm).trans_lt he

open ProbabilityTheory in
private lemma thin_probability [IsProbabilityMeasure μ] (ht : Thin μ) (hr : Radial μ) :
    (∫ χ, ev 1 χ ∂μ) = 0 := by
  by_contra h
  obtain ⟨K,hk,hpos,hp⟩ := exists_predictor μ hr h
  let S := {χ | Usable K χ}
  have hS : μ S ≠ 0 := (hpos.trans_le (measure_mono
    (show K ⊆ S from fun χ hχ => ⟨1,norm_one,by rwa [act_one]⟩))).ne'
  have := cond_isProbabilityMeasure hS
  refine no_usable (ht.cond hS) (fun u hu =>
    ((hr.restrict_usable hk.measurableSet) u hu).smul_measure _) hk hp ?_
  exact ae_cond_mem (usable_meas hk.measurableSet)

/-- The discontinuous remainder of a radial law, in the sense of `Thin`,
contributes nothing to unit-distance correlations. -/
theorem Thin.zero [IsFiniteMeasure μ] (ht : Thin μ) (hr : Radial μ) : (∫ χ, ev 1 χ ∂μ) = 0 := by
  by_cases h : μ univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h, integral_zero_measure]
  have := ProbabilityTheory.cond_isProbabilityMeasure h
  have hr' : Radial (ProbabilityTheory.cond μ univ) := by
    rw [ProbabilityTheory.cond,Measure.restrict_univ]
    exact fun u hu => (hr u hu).smul_measure _
  have h0 := thin_probability (ht.cond h) hr'
  rw [ProbabilityTheory.cond,Measure.restrict_univ,integral_smul_measure] at h0
  have hc := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ univ))
    (ENNReal.inv_ne_top.mpr h)
  exact not_not.mp fun hne => smul_ne_zero hc.ne' hne h0

end HN.Harm
