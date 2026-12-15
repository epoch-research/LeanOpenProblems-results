import Submission.GPY.FrequencyTailBounds
import Submission.GPY.RawEulerPolynomialBound

/-!
# Bounding the extreme-frequency part of the GPY Mellin tails

The global polynomial raw Euler-product bound and the explicit vertical
kernel decay control the frequency integral beyond a sufficiently large
power of the logarithmic scale.  This result does **not** control the
intermediate region between a fixed frequency box and that growing power;
that intermediate region remains the local analytic obstacle.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 4000000
namespace GPY.ExtremeFrequency
open GPY.EulerAbsolute GPY.EulerLimit GPY.ScaledMellinIntegral GPY.ScaledIntegrability
open GPY.MellinFrequency GPY.FrequencyTailBounds GPY.PoleKernel GPY.RawEulerPolynomialBound
open GPY.RootDensity GPY.SingularConvergence GPY.EulerGrowthWindow

/-- Universal constant from the degree-one vertical kernel tail. -/
noncomputable def tailConstant : ℝ := 4 * Real.exp 1 * kernelMass 1

theorem tailConstant_nonneg : 0 ≤ tailConstant := by
  unfold tailConstant
  exact mul_nonneg (by positivity) (kernelMass_nonneg 1)

/-- The extreme tail of an actual scaled Euler integrand under a global
raw-product bound. -/
theorem scaled_tail_le (d u : ℕ) (hu : 0 < u) (ν : ArithmeticFunction ℝ)
    (L K B : ℝ) (hL : 0 < L) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hraw : ∀ t w : ℝ, ‖rawProduct ν (1 / L) t w‖ ≤ B) :
    ‖∫ z in (frequencyBox K)ᶜ, scaledIntegrand d (d + u) ν L z.1 z.2
        ∂(volume.prod volume)‖ ≤ (L ^ d * B) * (tailConstant / K) := by
  have hB' : 0 ≤ L ^ d * B := mul_nonneg (pow_nonneg hL.le _) hB
  apply norm_frequency_tail_le_first (d + u) (by omega) K (L ^ d * B) hK hB'
  intro z hz
  have hb := hraw (z.1 / L) (z.2 / L)
  unfold scaledIntegrand kernelMajorant
  simp only [norm_mul, norm_pow, Complex.norm_of_nonneg hL.le]
  have hmul := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (mul_nonneg (norm_nonneg (unitKernel (d + u) z.1))
      (norm_nonneg (unitKernel (d + u) z.2))) (pow_nonneg hL.le d))
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hmul

/-- The pole model has the analogous universal tail bound. -/
theorem pole_tail_le (d u : ℕ) (hu : 0 < u) (σ : ℂ) (K : ℝ) (hK : 1 ≤ K) :
    ‖∫ z in (frequencyBox K)ᶜ, σ * poleIntegrand d u u 1 1 z.1 z.2
        ∂(volume.prod volume)‖ ≤ ‖σ‖ * (tailConstant / K) := by
  apply norm_frequency_tail_le_first u hu K ‖σ‖ hK (norm_nonneg _)
  intro z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_pole_le d u z.1 z.2) (norm_nonneg _)

/-- The actual-minus-model extreme tail is bounded by the sum of the raw
Euler and pole-model tail bounds. -/
theorem difference_tail_le (d u : ℕ) (hu : 0 < u) (ν : ArithmeticFunction ℝ)
    (C L K B : ℝ) (hC : 0 ≤ C) (hL : 0 < L) (hK : 1 ≤ K) (hB : 0 ≤ B) (σ : ℂ)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ))
    (hraw : ∀ t w : ℝ, ‖rawProduct ν (1 / L) t w‖ ≤ B) :
    ‖∫ z in (frequencyBox K)ᶜ, frequencyDifference d u ν L σ z
        ∂(volume.prod volume)‖ ≤
      (L ^ d * B + ‖σ‖) * (tailConstant / K) := by
  have ha := scaledIntegrand_integrable d (d + u) (by omega) ν C L hC hL hν
  have hp := poleIntegrand_integrable d u u hu hu 1 1 (by norm_num)
  have hset : MeasurableSet (frequencyBox K)ᶜ := (measurableSet_frequencyBox K).compl
  have heq : (∫ z in (frequencyBox K)ᶜ, frequencyDifference d u ν L σ z
      ∂(volume.prod volume)) =
      (∫ z in (frequencyBox K)ᶜ, scaledIntegrand d (d + u) ν L z.1 z.2
        ∂(volume.prod volume)) -
      (∫ z in (frequencyBox K)ᶜ, σ * poleIntegrand d u u 1 1 z.1 z.2
        ∂(volume.prod volume)) := by
    calc
      _ = ∫ z in (frequencyBox K)ᶜ,
          (scaledIntegrand d (d + u) ν L z.1 z.2 -
            σ * poleIntegrand d u u 1 1 z.1 z.2) ∂(volume.prod volume) := by
              apply setIntegral_congr_fun hset
              intro z hz
              exact frequencyDifference_eq d u ν L σ z
      _ = _ := MeasureTheory.integral_sub ha.restrict (hp.const_mul σ).restrict
  rw [heq]
  have ht1 := scaled_tail_le d u hu ν L K B hL hK hB hraw
  have ht2 := pole_tail_le d u hu σ K hK
  calc
    _ ≤ ‖∫ z in (frequencyBox K)ᶜ, scaledIntegrand d (d + u) ν L z.1 z.2
          ∂(volume.prod volume)‖ +
        ‖∫ z in (frequencyBox K)ᶜ, σ * poleIntegrand d u u 1 1 z.1 z.2
          ∂(volume.prod volume)‖ := norm_sub_le _ _
    _ ≤ (L ^ d * B) * (tailConstant / K) + ‖σ‖ * (tailConstant / K) := add_le_add ht1 ht2
    _ = _ := by ring

/-- Beyond the polynomially expanding box `L^(7k+2)`, the full
actual-minus-model tail is `O_k(1/L)`, provided the singular-series factor
is at most `L`.  The density bound includes both GPY mass and prime local
forms. -/
theorem extreme_difference_tail_bound :
    ∃ C : ℝ, 1 < C ∧ ∀ (k d u : ℕ), d ≤ k → 0 < u →
      ∀ (ν : ArithmeticFunction ℝ),
        (∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ)) →
        ∀ (L : ℝ), 1 ≤ L → ∀ σ : ℂ, ‖σ‖ ≤ L →
          ‖∫ z in (frequencyBox (L ^ (7 * k + 2)))ᶜ,
            frequencyDifference d u ν L σ z ∂(volume.prod volume)‖ ≤
              tailConstant * (C ^ (6 * k) + 1) / L := by
  obtain ⟨C, hC, hraw⟩ := raw_product_polynomial_bound
  refine ⟨C, hC, ?_⟩
  intro k d u hd hu ν hν L hL σ hσ
  let K : ℝ := L ^ (7 * k + 2)
  let B : ℝ := (C * L) ^ (6 * k)
  have hL0 : 0 < L := by linarith
  have hC0 : 0 < C := by linarith
  have hK : 1 ≤ K := by dsimp [K]; exact one_le_pow₀ hL
  have hK0 : 0 < K := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hνN : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ ((2 * k : ℕ) : ℝ) / (p : ℝ) := by
    intro p hp
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hν p hp
  have hraw' : ∀ t w, ‖rawProduct ν (1 / L) t w‖ ≤ B := by
    intro t w
    have h := hraw (2 * k) ν hνN L hL t w
    simpa only [show 3 * (2 * k) = 6 * k by omega, B] using h
  have hdiff := difference_tail_le d u hu ν (2 * (k : ℝ)) L K B (by positivity) hL0 hK hB σ hν hraw'
  have hpowd : L ^ d ≤ L ^ k := pow_le_pow_right₀ hL hd
  have hscale : L ^ d * B ≤ C ^ (6 * k) * L ^ (7 * k) := by
    calc
      _ = C ^ (6 * k) * (L ^ d * L ^ (6 * k)) := by dsimp [B]; rw [mul_pow]; ring
      _ ≤ C ^ (6 * k) * (L ^ k * L ^ (6 * k)) := by gcongr
      _ = _ := by rw [← pow_add, show k + 6 * k = 7 * k by omega]
  have hfrac1 : L ^ d * B / K ≤ C ^ (6 * k) / L := by
    have hfrac0 := div_le_div_of_nonneg_right hscale hK0.le
    have heq : (C ^ (6 * k) * L ^ (7 * k)) / K = C ^ (6 * k) / L ^ 2 := by
      dsimp [K]
      rw [pow_add]
      field_simp
    have hLsq : L ≤ L ^ 2 := by nlinarith
    have hfrac2 : C ^ (6 * k) / L ^ 2 ≤ C ^ (6 * k) / L :=
      div_le_div₀ (by positivity) le_rfl hL0 hLsq
    exact hfrac0.trans (heq.le.trans hfrac2)
  have hKsq : L ^ 2 ≤ K := by
    dsimp [K]
    exact pow_le_pow_right₀ hL (by omega)
  have hfrac2 : ‖σ‖ / K ≤ 1 / L := by
    have hfirst := div_le_div_of_nonneg_right hσ hK0.le
    have hsecond : L / K ≤ L / L ^ 2 :=
      div_le_div₀ hL0.le le_rfl (pow_pos hL0 _) hKsq
    have heq : L / L ^ 2 = 1 / L := by field_simp
    exact hfirst.trans (hsecond.trans heq.le)
  have hsum : (L ^ d * B + ‖σ‖) / K ≤ (C ^ (6 * k) + 1) / L := by
    rw [add_div, add_div]
    exact add_le_add hfrac1 hfrac2
  calc
    _ ≤ (L ^ d * B + ‖σ‖) * (tailConstant / K) := hdiff
    _ = tailConstant * ((L ^ d * B + ‖σ‖) / K) := by ring
    _ ≤ tailConstant * ((C ^ (6 * k) + 1) / L) :=
      mul_le_mul_of_nonneg_left hsum tailConstant_nonneg
    _ = _ := by ring

/-- For each fixed tuple size, the extreme tail tends to zero uniformly in
the density, effective degree, and pole coefficient subject to the stated
bounds. -/
theorem extreme_difference_tail_uniform (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (d u : ℕ), d ≤ k → 0 < u →
      ∀ (ν : ArithmeticFunction ℝ),
        (∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ)) →
        ∀ σ : ℂ, ‖σ‖ ≤ L →
          ‖∫ z in (frequencyBox (L ^ (7 * k + 2)))ᶜ,
            frequencyDifference d u ν L σ z ∂(volume.prod volume)‖ ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := extreme_difference_tail_bound
  let D : ℝ := tailConstant * (C ^ (6 * k) + 1)
  have hD : 0 ≤ D := mul_nonneg tailConstant_nonneg (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (D / ε)] with L hL hlarge
    d u hd hu ν hν σ hσ
  have hL0 : 0 < L := by linarith
  have hsmall : D / L ≤ ε := by
    apply (div_le_iff₀ hL0).2
    have h := (div_lt_iff₀ hε).mp hlarge
    linarith
  exact (hbound k d u hd hu ν hν L hL σ hσ).trans hsmall

/-- Singular series for mass tuples in logarithmic windows are eventually
bounded by the logarithmic scale itself. -/
theorem mass_singularSeries_le_scale (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
        ‖(singularSeries S : ℂ)‖ ≤ L := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    mass_product_div_scale_uniform k A hA 1 (by norm_num)] with L hL hbound H S hH hk hs
  have h := hbound H S hH hk hs 0 0 (by simp) (by simp)
  rw [GPY.MassEulerAnalytic.tprod_at_zero] at h
  have hL0 : 0 < L := by linarith
  have hh := (div_le_iff₀ hL0).mp h
  simpa using hh

/-- The corresponding bound for the augmented singular series. -/
theorem prime_singularSeries_le_scale (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
        ‖(singularSeries (insert h S) : ℂ)‖ ≤ L := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    prime_product_div_scale_uniform k A hA 1 (by norm_num)] with L hL hbound H S h hH hk hs hh
  have hb := hbound H S h hH hk hs hh 0 0 (by simp) (by simp)
  rw [GPY.PrimeEulerAnalytic.tprod_at_zero] at hb
  have hL0 : 0 < L := by linarith
  have h := (div_le_iff₀ hL0).mp hb
  simpa using h

/-- The mass actual-minus-model integral beyond `L^(7k+2)` vanishes
uniformly for all tuples in a logarithmic window. -/
theorem mass_extreme_tail_uniform (k ell : ℕ) (hell : 0 < ell) (A : ℝ) (hA : 0 ≤ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H →
        ‖∫ z in (frequencyBox (L ^ (7 * k + 2)))ᶜ,
          frequencyDifference k ell (massDensity S) L (singularSeries S : ℂ) z
            ∂(volume.prod volume)‖ ≤ ε := by
  filter_upwards [extreme_difference_tail_uniform k ε hε,
    mass_singularSeries_le_scale k A hA] with L htail hseries H S hH hk hs
  have hν : ∀ p, p.Prime → ‖(massDensity S p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ) := by
    intro p hp
    calc
      _ ≤ (k : ℝ) / (p : ℝ) := by simpa only [hk] using massDensity_prime_norm_le S hp
      _ ≤ (2 * (k : ℝ)) / (p : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact htail k ell (le_refl k) hell (massDensity S) hν (singularSeries S : ℂ)
    (hseries H S hH hk hs)

/-- The prime-conditioned actual-minus-model extreme-frequency tail
vanishes uniformly, including both inside and outside shifts. -/
theorem prime_extreme_tail_uniform (k u : ℕ) (hu : 0 < u) (A : ℝ) (hA : 0 ≤ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ),
      (H : ℝ) ≤ A * L → S.card = k → S.sup id ≤ H → h ≤ H →
        ‖∫ z in (frequencyBox (L ^ (7 * k + 2)))ᶜ,
          frequencyDifference (GPY.PrimeEulerAnalytic.degree S h) u (primeDensity S h) L
            (singularSeries (insert h S) : ℂ) z ∂(volume.prod volume)‖ ≤ ε := by
  filter_upwards [extreme_difference_tail_uniform k ε hε,
    prime_singularSeries_le_scale k A hA] with L htail hseries H S h hH hk hs hh
  have hd : GPY.PrimeEulerAnalytic.degree S h ≤ k := by
    simpa only [hk] using GPY.UniformEulerFactors.prime_degree_le_card S h
  have hν : ∀ p, p.Prime → ‖(primeDensity S h p : ℂ)‖ ≤ (2 * (k : ℝ)) / (p : ℝ) := by
    intro p hp
    simpa only [hk] using primeDensity_prime_norm_le S h hp
  exact htail (GPY.PrimeEulerAnalytic.degree S h) u hd hu (primeDensity S h) hν
    (singularSeries (insert h S) : ℂ) (hseries H S h hH hk hs hh)

#print axioms tailConstant_nonneg
#print axioms scaled_tail_le
#print axioms pole_tail_le
#print axioms difference_tail_le
#print axioms extreme_difference_tail_bound
#print axioms extreme_difference_tail_uniform
#print axioms mass_extreme_tail_uniform
#print axioms prime_extreme_tail_uniform
end GPY.ExtremeFrequency
