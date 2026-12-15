import Submission.Tail

/-! # The frequency threshold for the prime cost test

In the range of logarithmic harmonic orders, the prime cost tends to infinity
exactly when the order tends to infinity. This yields uniform decay in the
tail of the finite harmonic vectors, but not the fixed-order signs.
-/
noncomputable section
open Finset Filter Real Polynomial
open scoped Topology
namespace Erdos975

variable {f : ℤ[X]} {k t : ℝ}

lemma wave_prime_upper (hd : f.natDegree ≠ 0) (hi : Irreducible f) :
    ∃ D > (0 : ℝ), ∀ (t : ℝ) (N : ℕ),
      primeMass f (phaseCost (wave t)) N ≤ D * (|t| * log N) := by
  obtain ⟨d,hd⟩ := rho_prime_pow_bound f hd hi
  let B := (d:ℝ)+1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B*2,by positivity,fun t N => ?_⟩
  have hL := log_natCast_nonneg N
  have h := log_prime_sum_bound (abs_nonneg t) (mul_nonneg (abs_nonneg t) hL)
    N.primesLE fun p hp => by
      obtain ⟨hp',hp⟩ := Nat.mem_primesLE.mp hp
      exact ⟨hp, mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hp.pos)
        (Nat.cast_le.mpr hp')) (abs_nonneg t)⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hB.le)
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hp' := (Nat.mem_primesLE.mp hp).2
  have hb : (rho f p : ℝ) ≤ B := by
    have he := hd p hp' 1
    rw [pow_one] at he
    exact (Nat.cast_le.mpr he).trans (le_add_of_nonneg_right one_pos.le)
  have hn := mul_nonneg (abs_nonneg t) (log_natCast_nonneg p)
  have ha : 1 - cos (|t| * log p) ≤ |t| * log p := by
    have hc := abs_cos_sub_cos_le 0 (|t| * log p)
    rw [cos_zero,zero_sub,abs_neg,abs_of_nonneg hn] at hc
    exact (le_abs_self _).trans hc
  rw [wave_cost,rootWt,← mul_div_assoc,← mul_div_assoc,mul_comm B]
  exact div_le_div_of_nonneg_right (mul_le_mul ha hb (Nat.cast_nonneg _) hn) (Nat.cast_nonneg _)

/-- Angular frequency in the unscaled logarithm. -/
def rate (k : ℝ) (j N : ℕ) : ℝ := ↑(j+1) * (2*π) / k / log N

private lemma rate_mul (hk : 0 < k) {N : ℕ} (hN : 0 < log N) (j : ℕ) :
    |rate k j N| * log N = (↑(j+1):ℝ) * (2*π/k) := by
  rw [rate,abs_of_pos (by positivity),div_mul_cancel₀ _ hN.ne',mul_div_assoc]

private lemma rate_bdd (hk : 0 < k) {a : ℕ → ℕ}
    (ha : ∀ᶠ N : ℕ in atTop, (a N : ℝ) ≤ log N) :
    ∀ᶠ N : ℕ in atTop, |rate k (a N) N| ≤ 2 * (2*π/k) := by
  filter_upwards [ha, log_N_atTop.eventually_gt_atTop 1] with N h hN
  have hl : 0 < log N := by linarith
  rw [← mul_le_mul_iff_left₀ hl,rate_mul hk hl,Nat.cast_succ,mul_right_comm 2]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma rate_grows (hk : 0 < k) {a : ℕ → ℕ} (ht : Tendsto a atTop atTop) :
    Tendsto (fun N : ℕ => |rate k (a N) N| * log N) atTop atTop := by
  have hc : Tendsto (fun N => (↑(a N+1):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_succ (a n)) ht)
  refine (hc.atTop_mul_const (by positivity : 0 < 2*π/k)).congr' ?_
  filter_upwards [log_N_atTop.eventually_gt_atTop 0] with N hN using (rate_mul hk hN _).symm

/-- On the critical logarithmic scale there is a sharp distinction between
orders tending to infinity and orders with a bounded subsequence. -/
theorem prime_test_iff (hd : f.natDegree ≠ 0) (hi : Irreducible f) (hk : 0 < k)
    {a : ℕ → ℕ} (ha : ∀ᶠ N : ℕ in atTop, (a N : ℝ) ≤ log N) :
    Tendsto (fun N => primeMass f (phaseCost (wave (rate k (a N) N))) N) atTop atTop ↔
      Tendsto a atTop atTop := by
  refine ⟨fun h => ?_,fun ht => wave_prime_divergence hd hi (by positivity : 0 < 2 * (2*π/k))
    (rate_bdd hk ha) (rate_grows hk ht)⟩
  obtain ⟨D,hD,hu⟩ := wave_prime_upper hd hi
  rw [tendsto_atTop]
  intro m
  filter_upwards [h.eventually_gt_atTop (D * ((m:ℝ) * (2*π/k))),
    log_N_atTop.eventually_gt_atTop 0] with N hN hl
  have he := lt_of_lt_of_le hN (hu _ _)
  rw [rate_mul hk hl,mul_lt_mul_iff_right₀ hD,mul_lt_mul_iff_left₀ (by positivity : 0 < 2*π/k),
    Nat.cast_lt] at he
  omega

private lemma band_all (m : ℕ) : band (-1) (log m) m = m.divisors := by
  apply filter_true_of_mem
  intro d hd
  exact ⟨by linarith [log_natCast_nonneg d], log_le_log
    (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)) (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1))⟩

/-- Cancellation of the actual harmonic averages at moving orders. -/
theorem harmMean_moving (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) {a : ℕ → ℕ}
    (ha : ∀ᶠ N : ℕ in atTop, (a N : ℝ) ≤ log N) (ht : Tendsto a atTop atTop) :
    Tendsto (fun N => harmMean f (a N) N) atTop (𝓝 0) := by
  have hk : 0 < (f.natDegree : ℝ) := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := high_frequency hd hi hpos (by positivity : 0 < 2 * (2*π/f.natDegree))
    (rate_bdd hk ha) (rate_grows hk ht) (half_pos hε)
  filter_upwards [h, scale_atTop.eventually_gt_atTop 0] with N hN hS
  rw [Real.dist_eq,sub_zero,harmMean,testSum,abs_div,abs_of_pos hS]
  refine lt_of_le_of_lt ((div_le_iff₀ hS).mpr ?_) (half_lt_self hε)
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (hN (fun _ => -1) (fun n => log (polyVal f n))))
  apply sum_le_sum
  intro n _
  rw [band_all]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.re_sum]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [wave,Complex.exp_ofReal_mul_I_re,tone,logScale,rate]
  congr 1
  ring

end Erdos975
