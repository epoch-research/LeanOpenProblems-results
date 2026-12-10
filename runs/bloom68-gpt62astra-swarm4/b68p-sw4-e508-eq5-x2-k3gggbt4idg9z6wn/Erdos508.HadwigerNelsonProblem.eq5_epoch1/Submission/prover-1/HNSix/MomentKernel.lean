import Submission.HNSix.MomentHaar

/-! # Stationarity of the weighted three-branch operator

No conditional densities, inverse-branch Jacobian or change of variables for
the roots are assumed. We identify the sum of the three weighted image
measures by its scalar moments. -/

namespace HNSix.MomentTrace
open MeasureTheory Set PowerSeries
open scoped ENNReal

/-- The parts of the continuous root/weight data needed in the trace argument.
No ordering, permutation or branch-inverse hypothesis is needed. -/
structure RootWeights (r : Circle → Fin 3 → Circle) (s : Circle → ℝ) : Prop where
  continuous_root : ∀ i, Continuous fun u => r u i
  continuous_weight : Continuous s
  root_zero : ∀ u, r u 0 = u
  weight_pos : ∀ u, 0 < s u
  weight_lt_half : ∀ u, s u < 1/2
  total : ∀ u, ∑ i, s (r u i) = 1

/-- Scalar, pointwise moment identity furnished by the root algebra. -/
def RootMoments (r : Circle → Fin 3 → Circle) (s : Circle → ℝ) (B : Circle → Circle)
    (P : PowerSeries ℂ) : Prop := ∀ u n,
  ∑ i, (s (r u i) : ℂ) * (r u i : ℂ)^n =
    ∑ k ∈ Finset.range (n/2+1), coeff n (P^k) * (B u : ℂ)^k

variable {r : Circle → Fin 3 → Circle} {s : Circle → ℝ}

/-- The averaging operator, for either real or complex tests. -/
noncomputable def transfer (r : Circle → Fin 3 → Circle) (s : Circle → ℝ)
    {E : Type*} [AddCommMonoid E] [SMul ℝ E] (f : Circle → E) (u : Circle) : E :=
  ∑ i, s (r u i) • f (r u i)

noncomputable def branchLaw (r : Circle → Fin 3 → Circle) (s : Circle → ℝ) (i : Fin 3) :
    Measure Circle := (volume.withDensity (fun u => ENNReal.ofReal (s (r u i)))).map (fun u => r u i)

/-- The distribution of the weighted roots above a Haar-distributed input. -/
noncomputable def rootLaw (r : Circle → Fin 3 → Circle) (s : Circle → ℝ) : Measure Circle :=
  ∑ i, branchLaw r s i

lemma RootWeights.law_finite (H : RootWeights r s) : IsFiniteMeasure (rootLaw r s) := by
  have hb (i : Fin 3) : IsFiniteMeasure (branchLaw r s i) := by
    have h := H.continuous_weight.comp (H.continuous_root i)
    have hi := h.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
    have : IsFiniteMeasure (volume.withDensity fun u => ENNReal.ofReal (s (r u i))) :=
      isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
    exact Measure.isFiniteMeasure_map _ _
  unfold rootLaw
  infer_instance

/-- Change the integral against the weighted root distribution into an integral
of the transfer operator. Also gives integrability of the latter, not just a
formal equality of possibly undefined Bochner integrals. -/
theorem RootWeights.integral_transfer_law (H : RootWeights r s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Circle → E} (hf : Integrable f (rootLaw r s)) :
    Integrable (transfer r s f) ∧ (∫ u, transfer r s f u) = ∫ z, f z ∂rootLaw r s := by
  have hi (i : Fin 3) : Integrable f (branchLaw r s i) := integrable_finsetSum_measure.mp hf i (Finset.mem_univ _)
  have hw i : Measurable fun u => ENNReal.ofReal (s (r u i)) :=
    (H.continuous_weight.comp (H.continuous_root i)).measurable.ennreal_ofReal
  have ht (i : Fin 3) : Integrable fun u => s (r u i) • f (r u i) := by
    have hc := (hi i).comp_measurable (H.continuous_root i).measurable
    simpa only [ENNReal.toReal_ofReal (H.weight_pos _).le, Function.comp_apply] using
      (integrable_withDensity_iff_integrable_smul' (hw i) (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hc
  have he (i : Fin 3) : (∫ z, f z ∂branchLaw r s i) = ∫ u, s (r u i) • f (r u i) := by
    rw [branchLaw, integral_map (H.continuous_root i).measurable.aemeasurable (hi i).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (hw i) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (H.weight_pos _).le]
  refine ⟨integrable_finsetSum _ (fun i _ => ht i), ?_⟩
  simp only [transfer, integral_finsetSum _ (fun i _ => ht i), rootLaw,
    integral_finsetSum_measure (fun i _ => hi i), he]

/-- **Haar stationarity**. The all-degree root identities suffice; no
Jacobian or independence of branches is required. -/
theorem RootWeights.rootLaw_eq_volume (H : RootWeights r s) {P : PowerSeries ℂ} {B : Circle → Circle}
    (hB : Continuous B) (hmean : ∀ k : ℕ, k ≠ 0 → (∫ u, (B u : ℂ)^k) = 0)
    (hm : RootMoments r s B P) : rootLaw r s = volume := by
  have := H.law_finite
  apply measure_ext_moments
  intro n
  have hpow : Continuous fun u : Circle => (u : ℂ)^n := continuous_subtype_val.pow n
  rw [← (H.integral_transfer_law (hpow.integrable_of_hasCompactSupport (.of_compactSpace _))).2]
  simp only [transfer, Complex.real_smul]
  simp_rw [hm _ n]
  have hi k : Integrable fun u => coeff n (P^k) * (B u : ℂ)^k :=
    (((continuous_subtype_val.comp hB).pow k).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp_rw [integral_const_mul]
  by_cases hn : n = 0
  · subst n; simp
  · rw [integral_circle_pow hn]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = 0
    · simp [hk, coeff_one, hn]
    · simp [hmean k hk]

/-- Once the measure is identified, **every integrable test**, not just every
monomial or continuous test, has unchanged integral. -/
theorem RootWeights.integral_transfer (H : RootWeights r s) (hstat : rootLaw r s = volume)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Circle → E} (hf : Integrable f) :
    Integrable (transfer r s f) ∧ (∫ u, transfer r s f u) = ∫ z, f z := by
  simpa [hstat] using H.integral_transfer_law (hstat.symm ▸ hf)

end HNSix.MomentTrace
