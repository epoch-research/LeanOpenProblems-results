import Submission.HNWork.GaussianDual

/-! # Conditional Cauchy–Schwarz and diffuse-fiber cancellation

`K` need not be Markov: in the application it is the original conditional
probability restricted to the diffuse set. The normalization of the averaging
operator, on the other hand, is precisely that of the complete unit orbit. -/

noncomputable section
open Function Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory ComplexConjugate
namespace HNWork.GD
open HNWork.GaussianTower HNWork.Dual

private def pairTest (z : B) (u : Y × Y) : ℂ := e z u.1 * conj (e z u.2)

private theorem continuous_pairTest (z : B) : Continuous (pairTest z) :=
  ((e z).continuous.comp continuous_fst).mul (Complex.continuous_conj.comp ((e z).continuous.comp continuous_snd))

private def orbitMean (z : B) (n h : ℕ) (u : Y × Y) : ℂ :=
  (∑ j : Fin (4*5^h), pairTest (rotate n j.val z) u) / (((4*5^h : ℕ) : ℝ) : ℂ)

private theorem continuous_orbitMean (z : B) (n h : ℕ) : Continuous (orbitMean z n h) :=
  (continuous_finsetSum _ fun _ _ ↦ continuous_pairTest _).div_const _

private theorem orbitMean_eq (z : B) (n h : ℕ) (u : Y × Y) :
    orbitMean z n h u = pairAverage (hom u.1) (hom u.2) z n h := by
  have he (b : B) : circlePhase (hom u.1 b - hom u.2 b) = pairTest b u := by
    rw [circlePhase.map_sub_eq_div]; change e b u.1 / e b u.2 = e b u.1 * conj (e b u.2)
    rw [div_eq_mul_inv, Complex.inv_eq_conj (norm_e _ _)]
  simp only [orbitMean, pairAverage, he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- The invariances act on precisely the site frequencies used in `pairAverage`. -/
theorem coeff_rotate {μ : Measure Y} (hμ : Invariant μ) (z : B) (n j : ℕ) :
    coeff μ (rotate n j z) = coeff μ z := by
  have powc (a : B) (ha : ∀ b, coeff μ (a*b) = coeff μ b) (b : B) (k : ℕ) :
      coeff μ (a^k*b) = coeff μ b := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_assoc,ha,ih]
  have hV (b : B) : coeff μ (vAut b) = coeff μ b := (coeff_map_precomp μ _ b).symm.trans
    (congrArg (fun m : Measure Y ↦ coeff m b) hμ.1.map_eq)
  have hW (b : B) : coeff μ (wAut b) = coeff μ b := (coeff_map_precomp μ _ b).symm.trans
    (congrArg (fun m : Measure Y ↦ coeff m b) hμ.2.map_eq)
  exact (powc ⟨w,B0_le_B w_mem⟩ hW _ j).trans (powc ⟨v,v_mem_B⟩ hV z n)

section Integral
variable {S : Type*} [MeasurableSpace S] (ρ : Measure S) [IsFiniteMeasure ρ]

private theorem integral_sq_bound {g : S → ℂ} (hg : Integrable g ρ)
    (h2 : Integrable (fun a ↦ ‖g a‖ ^ 2) ρ) :
    ‖∫ a, g a ∂ρ‖ ^ 2 ≤ ρ.real univ * ∫ a, ‖g a‖^2 ∂ρ := by
  by_cases hρ : ρ = 0
  · simp [hρ]
  have : NeZero ρ := ⟨hρ⟩
  have hm := measureReal_univ_pos (μ := ρ)
  have hj := (even_two.convexOn_pow (𝕜 := ℝ)).map_average_le (μ := ρ)
    (continuous_id.pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hg.norm h2
  simp only [average_eq, smul_eq_mul] at hj
  field_simp [hm] at hj
  calc ‖∫ a, g a ∂ρ‖^2 ≤ (∫ a, ‖g a‖ ∂ρ)^2 := by gcongr; exact norm_integral_le_integral_norm _
       _ ≤ _ := by linarith only [hj]

omit [IsFiniteMeasure ρ] in
private theorem integrate_mixture {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : Kernel S Z) {f : Z → E} (hf : Integrable f (K ∘ₘ ρ)) :
    ∫ z, f z ∂(K ∘ₘ ρ) = ∫ s, ∫ z, f z ∂K s ∂ρ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact Kernel.integral_comp hf

variable (K : Kernel S Y) [IsFiniteKernel K]

/-- The relative product turns the squared conditional Fourier coefficient into
one linear test integral. -/
private theorem pair_integral (z : B) :
    (∫ u, pairTest z u ∂((K ×ₖ K) ∘ₘ ρ)).re = ∫ s, ‖coeff (K s) z‖^2 ∂ρ := by
  have hi (s : S) : ∫ u, pairTest z u ∂(K ×ₖ K) s = ((‖coeff (K s) z‖^2 : ℝ) : ℂ) := by
    rw [Kernel.prod_apply]; unfold pairTest
    rw [integral_prod_mul (e z) (fun y ↦ conj (e z y)), integral_conj, Complex.mul_conj']
    norm_cast
  rw [integrate_mixture ρ (K ×ₖ K) ((continuous_pairTest z).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp_rw [hi]; rw [integral_complex_ofReal, Complex.ofReal_re]

private theorem coeff_le_pair_integral (z : B) :
    ‖coeff (K ∘ₘ ρ) z‖^2 ≤ ρ.real univ * (∫ u, pairTest z u ∂((K ×ₖ K) ∘ₘ ρ)).re := by
  let g (a : S) := coeff (K a) z
  have hg : StronglyMeasurable g := (e z).continuous.stronglyMeasurable.integral_kernel
  have hb (a) : ‖g a‖ ≤ K.bound.toReal := calc
    _ ≤ 1 * (K a).real univ := norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦ (norm_e ..).le)
    _ ≤ _ := by rw [one_mul]; exact ENNReal.toReal_mono K.bound_ne_top (K.measure_le_bound ..)
  have hcoef : coeff (K ∘ₘ ρ) z = ∫ a, g a ∂ρ := integrate_mixture ρ K
    ((e z).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [hcoef, pair_integral]
  apply integral_sq_bound ρ (Integrable.of_bound hg.aestronglyMeasurable _ (ae_of_all _ hb))
  refine Integrable.of_bound ((hg.measurable.norm.pow_const 2).aestronglyMeasurable) (K.bound.toReal^2) <|
    ae_of_all _ fun a ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]; gcongr; exact hb a

/-- Averaging conditional Cauchy–Schwarz over a complete unit orbit. -/
private theorem coeff_le_orbit (hμ : Invariant (K ∘ₘ ρ)) (z : B) (n h : ℕ) :
    ‖coeff (K ∘ₘ ρ) z‖^2 ≤ ρ.real univ * (∫ u, orbitMean z n h u ∂((K ×ₖ K) ∘ₘ ρ)).re := by
  let J := (K ×ₖ K) ∘ₘ ρ
  let N := 4*5^h
  have hb (j : Fin N) := coeff_le_pair_integral ρ K (rotate n j.val z)
  simp_rw [coeff_rotate hμ] at hb
  change _ ≤ ρ.real univ * (∫ u, (∑ j : Fin N, pairTest (rotate n j.val z) u) / ((N : ℝ) : ℂ) ∂J).re
  rw [integral_div, integral_finsetSum, Complex.div_ofReal_re, Complex.re_sum, ← mul_div_assoc]
  · apply (le_div_iff₀ (by dsimp [N]; positivity)).2
    rw [Finset.mul_sum, mul_comm]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hb j))
  · intro j _; exact (continuous_pairTest _).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- No invariant or ergodic decomposition is required. A finite invariant
mixture with distinct same-base relative pairs has all nonconstant coefficients zero. -/
theorem coeff_zero_of_diffuse_pairs (hμ : Invariant (K ∘ₘ ρ))
    (hs : ∀ᵐ u : Y × Y ∂((K ×ₖ K) ∘ₘ ρ), P u.1 = P u.2 ∧ u.1 ≠ u.2) (z : B) (hz : z ≠ 0) :
    coeff (K ∘ₘ ρ) z = 0 := by
  let h (n : ℕ) := ((n : ℤ) - kappaOrder z hz - 1).toNat
  let J := (K ×ₖ K) ∘ₘ ρ
  have hl : Tendsto (fun n ↦ ∫ u, orbitMean z n (h n) u ∂J) atTop (𝓝 0) := by
    rw [← integral_zero (μ := J) (Y × Y) ℂ]
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (continuous_orbitMean _ _ _).aestronglyMeasurable) (integrable_const _)
    · exact fun n ↦ ae_of_all _ fun u ↦ (orbitMean_eq z n _ u) ▸ norm_pairAverage_le_one _ _ _ _ _
    · filter_upwards [hs] with u hu
      have hbase (b : B) (hb : b.val ∈ B0) : hom u.1 b = hom u.2 b :=
        congrArg (fun t : Y0 ↦ t.val ⟨b.val,hb⟩) hu.1
      have hne : hom u.1 ≠ hom u.2 := fun e ↦ hu.2 (congrArg ofHom e)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_pairAverage_zero _ _ hbase hne z hz] with n hn
      exact ((orbitMean_eq _ _ _ _).trans hn).symm
  have lim := Tendsto.const_mul (ρ.real univ) ((Complex.continuous_re.tendsto _).comp hl)
  have he := ge_of_tendsto' lim (fun n ↦ coeff_le_orbit ρ K hμ z n (h n))
  simp only [Complex.zero_re, mul_zero] at he
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (coeff (K ∘ₘ ρ) z)])

end Integral
end HNWork.GD
