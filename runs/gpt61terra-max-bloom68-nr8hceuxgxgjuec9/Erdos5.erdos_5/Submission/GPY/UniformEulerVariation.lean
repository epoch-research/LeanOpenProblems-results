import Submission.GPY.EulerProductVariation

/-!
# Quantitative near-origin variation for growing GPY tuples

For each fixed tuple size, these estimates hold uniformly for all tuples and
shifts in a window `[0,H]`, even if a local factor or the singular series
vanishes.  A free cutoff `T ≥ max(H,2)` separates the `log(p)/p` variation
from the summable `1/p²` tail.  These are unconditional estimates for the
normalized Euler products, not yet truncated-divisor asymptotics.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.UniformEulerVariation
open GPY.EulerProductVariation GPY.UniformEulerProduct GPY.UniformEulerFactors
open GPY.LocalFactorVariation GPY.LocalAnalytic GPY.MassEulerAnalytic GPY.ScaleBounds
open GPY.SingularConvergence

/-- Uniform mass-product variation around its singular-series value. -/
theorem mass_product_variation (k : ℕ) :
    ∃ Cprod : ℝ, 0 < Cprod ∧ ∃ m : ℕ, ∃ Cvar : ℝ, 0 ≤ Cvar ∧
      ∃ Cprime : ℝ, 0 < Cprime ∧ ∃ Ctail : ℝ, 0 ≤ Ctail ∧
        ∀ (H : ℕ) (S : Finset ℕ), S.card = k → S.sup id ≤ H →
        ∀ (T : ℕ), 2 ≤ T → H ≤ T → ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
          ‖(∏' p : ℕ, GPY.MassEulerAnalytic.factor S p (s, t)) -
              (singularSeries S : ℂ)‖ ≤
            (Cprod * logScale H ^ m) ^ 2 *
              (Cvar * (‖s‖ + ‖t‖) * (Real.log (T : ℝ) + Cprime) +
                Ctail / (T : ℝ)) := by
  obtain ⟨Cprod, hCprod, m, hprod⟩ := mass_finite_product_uniform k
  obtain ⟨Cvar, hCvar, hvar⟩ := mass_factor_variation k
  obtain ⟨Cprime, hCprime, hgeneric⟩ := norm_tprod_sub_tprod_le
  refine ⟨Cprod, hCprod, m, Cvar, hCvar, Cprime, hCprime,
    2 * normalizedBound k, mul_nonneg (by norm_num) (normalizedBound_nonneg k), ?_⟩
  intro H S hk hsup T hT hHT s t hs ht
  let f : ℕ → ℂ := fun p => GPY.MassEulerAnalytic.factor S p (s, t)
  let g : ℕ → ℂ := fun p => GPY.MassEulerAnalytic.factor S p (0, 0)
  let K : ℝ := Cprod * logScale H ^ m
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg hCprod.le (pow_nonneg (le_trans (by norm_num) (logScale_ge_one H)) _)
  have hfm : Multipliable f :=
    ((GPY.MassEulerAnalytic.hasProdLocallyUniformlyOn_factor S).hasProd
      (nonnegative_pair_mem_region s t hs ht)).multipliable
  have hgm : Multipliable g :=
    ((GPY.MassEulerAnalytic.hasProdLocallyUniformlyOn_factor S).hasProd
      (nonnegative_pair_mem_region 0 0 (by simp) (by simp))).multipliable
  have hdiff := hgeneric T hT f g (Cvar * (‖s‖ + ‖t‖)) (2 * normalizedBound k) K
    (mul_nonneg hCvar (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (by norm_num) (normalizedBound_nonneg k)) hK hfm hgm
    (fun P => hprod H S hk hsup s t hs ht P)
    (fun P => hprod H S hk hsup 0 0 (by simp) (by simp) P)
    (by intro p hp; simp [f, g, GPY.MassEulerAnalytic.factor, hp])
    (by
      intro p hp hpT
      simpa only [f, g, mul_assoc] using hvar S hk hp s t hs ht)
    (by
      intro p hp hpT
      have hsp : S.sup id < p := lt_of_le_of_lt (hsup.trans hHT) hpT
      have h1 := norm_mass_factor_sub_one_le S hp hsp s t hs ht
      have h2 := norm_mass_factor_sub_one_le S hp hsp 0 0 (by simp) (by simp)
      have heq : f p - g p = (f p - 1) - (g p - 1) := by ring
      rw [heq]
      have htri := norm_sub_le (f p - 1) (g p - 1)
      rw [hk] at h1 h2
      dsimp [f, g] at htri ⊢
      nlinarith)
  have hzero : (∏' p : ℕ, g p) = (singularSeries S : ℂ) :=
    GPY.MassEulerAnalytic.tprod_at_zero S
  simpa only [f, K, hzero, mul_assoc] using hdiff

/-- Uniform prime-conditioned product variation for inside and outside
shifts, including zero local factors. -/
theorem prime_product_variation (k : ℕ) :
    ∃ Cprod : ℝ, 0 < Cprod ∧ ∃ m : ℕ, ∃ Cvar : ℝ, 0 ≤ Cvar ∧
      ∃ Cprime : ℝ, 0 < Cprime ∧ ∃ Ctail : ℝ, 0 ≤ Ctail ∧
        ∀ (H : ℕ) (S : Finset ℕ) (h : ℕ), S.card = k → S.sup id ≤ H → h ≤ H →
        ∀ (T : ℕ), 2 ≤ T → H ≤ T → ∀ (s t : ℂ), 0 ≤ s.re → 0 ≤ t.re →
          ‖(∏' p : ℕ, GPY.PrimeEulerAnalytic.factor S h p (s, t)) -
              (singularSeries (insert h S) : ℂ)‖ ≤
            (Cprod * logScale H ^ m) ^ 2 *
              (Cvar * (‖s‖ + ‖t‖) * (Real.log (T : ℝ) + Cprime) +
                Ctail / (T : ℝ)) := by
  obtain ⟨Cprod, hCprod, m, hprod⟩ := prime_finite_product_uniform k
  obtain ⟨Cvar, hCvar, hvar⟩ := prime_factor_variation k
  obtain ⟨Cprime, hCprime, hgeneric⟩ := norm_tprod_sub_tprod_le
  refine ⟨Cprod, hCprod, m, Cvar, hCvar, Cprime, hCprime,
    2 * primeTailBound k, mul_nonneg (by norm_num) (primeTailBound_nonneg k), ?_⟩
  intro H S h hk hsup hh T hT hHT s t hs ht
  let f : ℕ → ℂ := fun p => GPY.PrimeEulerAnalytic.factor S h p (s, t)
  let g : ℕ → ℂ := fun p => GPY.PrimeEulerAnalytic.factor S h p (0, 0)
  let K : ℝ := Cprod * logScale H ^ m
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg hCprod.le (pow_nonneg (le_trans (by norm_num) (logScale_ge_one H)) _)
  have hfm : Multipliable f :=
    ((GPY.PrimeEulerAnalytic.hasProdLocallyUniformlyOn_factor S h).hasProd
      (nonnegative_pair_mem_region s t hs ht)).multipliable
  have hgm : Multipliable g :=
    ((GPY.PrimeEulerAnalytic.hasProdLocallyUniformlyOn_factor S h).hasProd
      (nonnegative_pair_mem_region 0 0 (by simp) (by simp))).multipliable
  have hdiff := hgeneric T hT f g (Cvar * (‖s‖ + ‖t‖)) (2 * primeTailBound k) K
    (mul_nonneg hCvar (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (by norm_num) (primeTailBound_nonneg k)) hK hfm hgm
    (fun P => hprod H S h hk hsup hh s t hs ht P)
    (fun P => hprod H S h hk hsup hh 0 0 (by simp) (by simp) P)
    (by intro p hp; simp [f, g, GPY.PrimeEulerAnalytic.factor, hp])
    (by
      intro p hp hpT
      simpa only [f, g, mul_assoc] using hvar S hk h hp s t hs ht)
    (by
      intro p hp hpT
      have hsu : (insert h S).sup id ≤ H := by
        simp only [Finset.sup_insert, id_eq]
        exact max_le hh hsup
      have hsp : (insert h S).sup id < p := lt_of_le_of_lt (hsu.trans hHT) hpT
      have h1 := norm_prime_factor_sub_one_le S h hp hsp s t hs ht
      have h2 := norm_prime_factor_sub_one_le S h hp hsp 0 0 (by simp) (by simp)
      have hd : GPY.PrimeEulerAnalytic.degree S h ≤ k := by
        simpa only [hk] using prime_degree_le_card S h
      have hb := primeBound_le_primeTailBound hd
      have heq : f p - g p = (f p - 1) - (g p - 1) := by ring
      rw [heq]
      have htri := norm_sub_le (f p - 1) (g p - 1)
      dsimp [f, g] at htri ⊢
      have hmul := mul_le_mul_of_nonneg_right hb (sq_nonneg (1 / (p : ℝ)))
      nlinarith)
  have hzero : (∏' p : ℕ, g p) = (singularSeries (insert h S) : ℂ) :=
    GPY.PrimeEulerAnalytic.tprod_at_zero S h
  simpa only [f, K, hzero, mul_assoc] using hdiff

#print axioms mass_product_variation
#print axioms prime_product_variation
end GPY.UniformEulerVariation
