import Submission.PrimeDistribution.Newman
import Submission.PrimeDistribution.ZetaSetup
import Submission.PrimeDistribution.MonotoneGap
import Mathlib.Tactic

/-!
# Primes in arbitrarily short relative intervals

`eventually_exists_prime_near` proves that for every `ε > 0` and all sufficiently
large real `x`, a prime lies in `[(1-ε)*x, x]`.

Newman's theorem first gives convergence of the normalized `ψ` error integral.
The estimate `ψ(x) - θ(x) = O(√x)` removes higher prime powers. The weak monotone
Tauberian consequence then rules out prime-free relative intervals.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos241.PrimeDistribution

lemma tendsto_integral_newmanG :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, newmanG t) atTop
      (𝓝 (laplaceRemainder 0).re) := by
  have h := newman_tauberian
    (g := fun t : ℝ => (newmanG t : ℂ)) (F := laplaceRemainder)
    (Complex.continuous_ofReal.measurable.comp measurable_newmanG)
    (fun t => by simpa only [Complex.norm_real] using norm_newmanG_le t)
    isOpen_continuationDomain rightHalfPlane_subset_continuationDomain
    analyticOnNhd_laplaceRemainder
    (fun s hs => (laplace_newmanG_eq hs).symm)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  change Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, (newmanG t : ℂ)).re) atTop _ at hr
  simpa only [intervalIntegral.integral_ofReal, Complex.ofReal_re] using hr

noncomputable def thetaError (t : ℝ) : ℝ :=
  Real.exp (-t) * Chebyshev.theta (Real.exp t) - 1

noncomputable def higherPowersError (t : ℝ) : ℝ :=
  Real.exp (-t) * (Chebyshev.psi (Real.exp t) - Chebyshev.theta (Real.exp t))

lemma measurable_thetaError : Measurable thetaError :=
  (Real.measurable_exp.comp measurable_neg |>.mul
    (Chebyshev.theta_mono.measurable.comp Real.measurable_exp)).sub measurable_const

lemma measurable_higherPowersError : Measurable higherPowersError :=
  (Real.measurable_exp.comp measurable_neg).mul
    ((Chebyshev.psi_mono.measurable.comp Real.measurable_exp).sub
      (Chebyshev.theta_mono.measurable.comp Real.measurable_exp))

lemma norm_thetaError_le (t : ℝ) : ‖thetaError t‖ ≤ Real.log 4 + 5 := by
  have hp := Chebyshev.theta_nonneg (Real.exp t)
  have hu := (Chebyshev.theta_le_psi (Real.exp t)).trans
    (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
  have he := Real.exp_pos t
  have hb : Real.exp (-t) * Chebyshev.theta (Real.exp t) ≤ Real.log 4 + 4 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ he]
    exact hu
  have hn : 0 ≤ Real.exp (-t) * Chebyshev.theta (Real.exp t) := by positivity
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [thetaError, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

lemma locallyIntegrable_thetaError : LocallyIntegrable thetaError volume := by
  refine (continuous_const.locallyIntegrable (f := fun _ : ℝ => Real.log 4 + 5)).mono
    measurable_thetaError.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => (norm_thetaError_le t).trans (le_abs_self _)

lemma integrableOn_higherPowersError : IntegrableOn higherPowersError (Ioi 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 0).const_mul C).mono'
    measurable_higherPowersError.aestronglyMeasurable
  filter_upwards with t
  have hnonneg : 0 ≤ higherPowersError t :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
  rw [Real.norm_of_nonneg hnonneg]
  calc
    higherPowersError t ≤ Real.exp (-t) * (C * (Real.exp t).sqrt) :=
      mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le
    _ = C * Real.exp ((-1/2 : ℝ) * t) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      rw [← mul_assoc, mul_comm (Real.exp (-t)) C, mul_assoc, ← Real.exp_add]
      congr 2
      ring

lemma tendsto_integral_thetaError :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, thetaError t) atTop
      (𝓝 ((laplaceRemainder 0).re - ∫ t in Ioi 0, higherPowersError t)) := by
  have hp := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_higherPowersError tendsto_id
  have h := tendsto_integral_newmanG.sub hp
  apply h.congr'
  filter_upwards with T
  have he : (∫ t in (0 : ℝ)..T, higherPowersError t) =
      (∫ t in (0 : ℝ)..T, newmanG t) - ∫ t in (0 : ℝ)..T, thetaError t := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_of_locallyIntegrable locallyIntegrable_newmanG _ _)
      (intervalIntegrable_of_locallyIntegrable locallyIntegrable_thetaError _ _)]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [newmanG, thetaError, higherPowersError]
    ring
  dsimp only [id_eq]
  linarith

lemma eventually_theta_exp_lt {d : ℝ} (hd : 0 < d) :
    ∀ᶠ T : ℝ in atTop, Chebyshev.theta (Real.exp T) < Chebyshev.theta (Real.exp (T + 2*d)) := by
  exact eventually_strict_growth_of_integral Chebyshev.theta_mono
    (intervalIntegrable_of_locallyIntegrable locallyIntegrable_thetaError)
    tendsto_integral_thetaError hd

lemma exists_prime_of_theta_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hθ : Chebyshev.theta a < Chebyshev.theta b) :
    ∃ p : ℕ, Nat.Prime p ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  classical
  by_contra! hno
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := by
    intro p hp
    obtain ⟨hp, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp.trans (Nat.floor_mono hab), hprime⟩
  have hsub' : Nat.primesLE ⌊b⌋₊ ⊆ Nat.primesLE ⌊a⌋₊ := by
    intro p hp
    obtain ⟨hp, hprime⟩ := Nat.mem_primesLE.mp hp
    have hp_b : (p : ℝ) ≤ b := (Nat.le_floor_iff (ha.trans hab)).mp hp
    have hp_a : (p : ℝ) ≤ a := by
      by_contra! h
      exact (not_lt_of_ge hp_b) (hno p hprime h)
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff ha).mpr hp_a, hprime⟩
  have heq : Chebyshev.theta a = Chebyshev.theta b := by
    simp only [Chebyshev.theta_eq_sum_primesLE]
    rw [Finset.Subset.antisymm hsub hsub']
  exact (ne_of_lt hθ) heq

/-- Every sufficiently large real `x` has a prime in `[(1-ε)x,x]`,
for each fixed positive `ε`. -/
theorem eventually_exists_prime_near (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ,
      Nat.Prime p ∧ (1 - ε) * x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have hshift : Tendsto (fun x : ℝ => Real.log x - ε) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-ε) Real.tendsto_log_atTop
  have hgrowth := hshift.eventually (eventually_theta_exp_lt (half_pos hε))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hgrowth] with x hx hg
  have hupper : Real.exp (Real.log x - ε + 2 * (ε/2)) = x := by
    convert Real.exp_log hx using 1
    congr 1
    ring
  have hlower : Real.exp (Real.log x - ε) = Real.exp (-ε) * x := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx, mul_comm]
  rw [hupper] at hg
  have hab : Real.exp (Real.log x - ε) ≤ x := by
    rw [hlower]
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε.le)) hx.le).trans_eq (one_mul x)
  obtain ⟨p, hp, hlo, hhi⟩ := exists_prime_of_theta_lt (Real.exp_pos _).le hab hg
  refine ⟨p, hp, ?_, hhi⟩
  apply le_trans _ hlo.le
  rw [hlower]
  apply mul_le_mul_of_nonneg_right _ hx.le
  linarith [Real.add_one_le_exp (-ε)]

end Erdos241.PrimeDistribution
