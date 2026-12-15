import Submission.Transfer

namespace Erdos1057
open Filter Finset ArithmeticFunction

/-- A large weighted von Mangoldt sum forces many primes with smooth predecessor,
even if the weights are allowed to be negative. -/
theorem smooth_of_weight {a u : ℕ} (hu : 4 ≤ u) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℝ,
      (∀ m ∈ Ioc (n^u / 4) (n^u), 10000 * w m * Real.log (n^u : ℕ) ≤ (n:ℝ)) →
      (∀ m ∈ Ioc (n^u / 4) (n^u), Nat.Prime m → 0 < w m →
        ∀ q ∈ (m-1).primeFactors, q ≤ n^a) →
      ((n:ℝ)^u ≤ 100 * ∑ m ∈ Ioc (n^u / 4) (n^u), w m * vonMangoldt m) →
      SmoothShifts a u n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  intro w hw hsmooth hmass
  rw [← Nat.cast_pow] at hmass
  set X := n^u
  set S := Ioc (X / 4) X
  let P := (S.filter Nat.Prime).filter (fun m => 0 < w m)
  have hn0 : 0 < n := by omega
  have hX : 1 < (X:ℝ) := by
    exact_mod_cast (show 1 < n by omega).trans_le (Nat.le_self_pow (by omega : u ≠ 0) n)
  have hlog := Real.log_pos hX
  -- Each prime with positive weight contributes at most n / 10000.
  have hprime : 10000 * (∑ m ∈ S with m.Prime, w m * vonMangoldt m) ≤ (P.card:ℝ) * n := by
    calc
      _ ≤ ∑ _m ∈ P, (n:ℝ) := by
        unfold P
        rw [mul_sum, sum_filter (fun m => 0 < w m)]
        refine sum_le_sum fun m hm => ?_
        obtain ⟨hm, hp⟩ := mem_filter.mp hm
        rw [← mul_assoc]
        split_ifs with hpos
        · have hmlog : Real.log m ≤ Real.log X := Real.log_le_log
            (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Ioc.mp hm).2)
          exact (mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans hmlog)
            (by positivity)).trans (hw m hm)
        · exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (not_lt.mp hpos)) vonMangoldt_nonneg
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  -- Keep log X on both sides so the logarithm in the Chebyshev bound cancels.
  have hother : 10000 * (∑ m ∈ S with ¬m.Prime, w m * vonMangoldt m) ≤ 2 * (X:ℝ) := by
    have hsq : n^2 ≤ X := Nat.pow_le_pow_right hn0 (by omega)
    have hsqrt : (n:ℝ) ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by exact_mod_cast hsq)
    apply le_of_mul_le_mul_right _ hlog
    calc
      _ ≤ (n:ℝ) * ∑ m ∈ S with ¬m.Prime, vonMangoldt m := by
        rw [mul_sum, sum_mul, mul_sum]
        refine sum_le_sum fun m hm => ?_
        rw [← mul_assoc, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (hw m (mem_filter.mp hm).1) vonMangoldt_nonneg
      _ ≤ (n:ℝ) * (Chebyshev.psi X - Chebyshev.theta X) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
          (fun _ _ _ => vonMangoldt_nonneg)) (by positivity)
        intro m hm
        obtain ⟨hm, hnp⟩ := mem_filter.mp hm
        obtain ⟨hl, hr⟩ := mem_Ioc.mp hm
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hl, hr⟩, hnp⟩
      _ ≤ (n:ℝ) * (2 * Real.sqrt X * Real.log X) :=
        mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hX.le) (by positivity)
      _ ≤ Real.sqrt X * (2 * Real.sqrt X * Real.log X) :=
        mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ = 2 * Real.sqrt X ^ 2 * Real.log X := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  rw [← sum_filter_add_sum_filter_not S Nat.Prime] at hmass
  have hcount : (X:ℝ) ≤ (P.card:ℝ) * n := by linarith only [hX, hmass, hprime, hother]
  refine ⟨P, Nat.le_of_mul_le_mul_right ?_ hn0, ?_⟩
  · rw [← pow_succ, show u-1+1 = u by omega]
    exact_mod_cast hcount
  · intro p hp
    obtain ⟨hp, hpos⟩ := mem_filter.mp hp
    obtain ⟨hp, hpr⟩ := mem_filter.mp hp
    exact ⟨hpr, (mem_Ioc.mp hp).2, hsmooth p hp hpr hpos⟩

end Erdos1057
