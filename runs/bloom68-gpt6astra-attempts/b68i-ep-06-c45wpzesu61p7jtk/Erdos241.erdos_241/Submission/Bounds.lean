import Submission.B3
import Submission.BoseChowla
import Submission.MixedCount

/-!
# Verified elementary bounds for the B₃ maximum

The Bose–Chowla construction supplies the lower bound at prime-power cubes.
Powers of two then give a uniform lower bound with constant `1/2` for all
large intervals. These results prove growth of order `N^(1/3)`, not the
leading-constant-one asymptotic conjecture.
-/

open Filter Finset
open scoped Asymptotics

namespace B3

/-- Enlarging the interval cannot reduce the finite maximum. -/
theorem maxSize_mono (r : ℕ) : Monotone (fun N ↦ maxSize N r) := by
  intro N M hNM
  apply Finset.sup_mono
  intro A hA
  obtain ⟨hAN, hAr⟩ := mem_candidates.mp hA
  exact mem_candidates.mpr ⟨hAN.trans (Icc_subset_Icc_right hNM), hAr⟩

/-- The classical lower bound at every prime-power cube. -/
theorem primePower_le_maxSize_cube {q : ℕ} (hq : IsPrimePow q) :
    q ≤ maxSize (q ^ 3) 3 := by
  obtain ⟨A, hAN, hcard, hA⟩ := BoseChowla.exists_b3_of_prime_power q hq
  calc
    q = A.card := hcard.symm
    _ ≤ maxSize (q ^ 3) 3 := card_le_maxSize hAN hA

/-- In particular, the finite maximum is unbounded. -/
theorem tendsto_maxSize_atTop : Tendsto (fun N ↦ maxSize N 3) atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone (maxSize_mono 3)
  intro M
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes M
  exact ⟨p ^ 3, hMp.trans (primePower_le_maxSize_cube hp.isPrimePow)⟩

/-- Cubic density at least one occurs on arbitrarily large intervals.
A fixed gain strictly above one would be needed to disprove the conjecture. -/
theorem frequently_cube_le_maxSize_cube :
    ∃ᶠ N : ℕ in atTop, N ≤ maxSize N 3 ^ 3 := by
  apply frequently_atTop.mpr
  intro M
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes M
  exact ⟨p ^ 3, hMp.trans (Nat.le_self_pow (by decide) p),
    Nat.pow_le_pow_left (primePower_le_maxSize_cube hp.isPrimePow) 3⟩

/-- An elementary uniform lower bound, using only prime powers of two. -/
theorem lt_eight_mul_maxSize_cube {N : ℕ} (hN : 8 ≤ N) :
    N < 8 * maxSize N 3 ^ 3 := by
  let k := Nat.log 8 N
  have hk : 0 < k := Nat.log_pos (by decide) hN
  have hq : IsPrimePow (2 ^ k) :=
    (Nat.prime_two.isPrimePow).pow hk.ne'
  have hpow : (2 ^ k) ^ 3 = 8 ^ k := by
    rw [← pow_mul, Nat.mul_comm k 3, pow_mul]
    norm_num
  have hqN : (2 ^ k) ^ 3 ≤ N := by
    rw [hpow]
    exact Nat.pow_log_le_self 8 (by omega)
  have hqf : 2 ^ k ≤ maxSize N 3 :=
    (primePower_le_maxSize_cube hq).trans (maxSize_mono 3 hqN)
  calc
    N < 8 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) N
    _ = 8 * (2 ^ k) ^ 3 := by rw [pow_succ, hpow]; ring
    _ ≤ 8 * maxSize N 3 ^ 3 :=
      Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hqf 3)

/-- The uniform lower bound in the exact real-power notation of the problem. -/
theorem cuberoot_le_two_mul_maxSize {N : ℕ} (hN : 8 ≤ N) :
    (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (maxSize N 3 : ℝ) := by
  have h : (N : ℝ) ≤ (2 * (maxSize N 3 : ℝ)) ^ 3 := by
    have h' : (N : ℝ) < 8 * (maxSize N 3 : ℝ) ^ 3 := by
      exact_mod_cast lt_eight_mul_maxSize_cube hN
    nlinarith
  calc
    (N : ℝ) ^ ((1 : ℝ) / 3) ≤
        ((2 * (maxSize N 3 : ℝ)) ^ 3) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) h (by norm_num)
    _ = 2 * (maxSize N 3 : ℝ) := by
      simpa [one_div] using Real.pow_rpow_inv_natCast
        (by positivity : 0 ≤ 2 * (maxSize N 3 : ℝ)) (by decide : (3 : ℕ) ≠ 0)

/-- The elementary counting upper bound in real-power notation. -/
theorem maxSize_le_cuberoot_bound (N : ℕ) :
    (maxSize N 3 : ℝ) ≤ (18 : ℝ) ^ ((1 : ℝ) / 3) *
      (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have h : (maxSize N 3 : ℝ) ^ 3 ≤ 18 * (N : ℝ) := by
    exact_mod_cast maxSize_cube_le N
  calc
    (maxSize N 3 : ℝ) = ((maxSize N 3 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
      symm
      simpa [one_div] using Real.pow_rpow_inv_natCast
        (Nat.cast_nonneg (maxSize N 3)) (by decide : (3 : ℕ) ≠ 0)
    _ ≤ (18 * (N : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = _ := Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)

/-- The established order of growth; this is weaker than asymptotic equivalence. -/
theorem maxSize_isTheta_cuberoot :
    (fun N ↦ (maxSize N 3 : ℝ)) =Θ[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound ((18 : ℝ) ^ ((1 : ℝ) / 3))
    exact Filter.Eventually.of_forall fun N ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (maxSize N 3) : (0 : ℝ) ≤ (maxSize N 3 : ℝ)),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using
        maxSize_le_cuberoot_bound N
  · apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (8 : ℕ)] with N hN
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (maxSize N 3) : (0 : ℝ) ≤ (maxSize N 3 : ℝ)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using
      cuberoot_le_two_mul_maxSize hN

/-- The reduced-mixed-sum count gives the elementary upper cubic constant `6`.
The conjecture would require replacing `6 + ε` by `1 + ε`. -/
theorem eventually_maxSize_cube_le_six_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (maxSize N 3 : ℝ) ^ 3 ≤ (6 + ε) * (N : ℝ) := by
  have htop : Tendsto (fun N ↦ (maxSize N 3 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_maxSize_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    htop.eventually_ge_atTop ((6 + ε) / ε)] with N hN hlarge
  have hbound : (maxSize N 3 : ℝ) ^ 3 + 2 * (maxSize N 3 : ℝ) + 4 ≤
      6 * (N : ℝ) + (maxSize N 3 : ℝ) ^ 2 := by
    exact_mod_cast maxSize_cube_add_le hN
  have hlarge' : 6 + ε ≤ (maxSize N 3 : ℝ) * ε := (div_le_iff₀ hε).mp hlarge
  have hmul := mul_nonneg (sub_nonneg.mpr hlarge') (sq_nonneg (maxSize N 3 : ℝ))
  have hscaled := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 6 + ε by linarith)
  have hm : 0 ≤ (maxSize N 3 : ℝ) := Nat.cast_nonneg _
  nlinarith

end B3
