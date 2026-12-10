import Submission.Subpolynomial

/-!
# A quantitative subpolynomial upper bound

Optimizing the explicit power inequality gives the eventual estimate
`sumRep cubeSet n ≤ exp (5 * log n / log (log n))`.

This remains weaker than the conjectured fixed logarithmic-power bound.
The last theorem verifies that this upper envelope itself is not bounded by
any fixed power of `log n`; it is not a disproof concerning `sumRep`.
-/

open AdditiveCombinatorics Asymptotics Filter

namespace Erdos829.Arithmetic

private theorem sumRep_pow_le_geometric (k n : ℕ) (hn : n ≠ 0) :
    sumRep cubeSet n ^ k ≤ (2 ^ (1 + (k + 1) * 2 ^ k)) ^ k * n := by
  have hf : k.factorial ≤ (2 ^ k) ^ k :=
    (Nat.factorial_le_pow k).trans
      (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) k)
  have hC : k.factorial * 2 ^ k ≤ 2 ^ (k * (k + 1)) := by
    calc
      k.factorial * 2 ^ k ≤ (2 ^ k) ^ k * 2 ^ k := Nat.mul_le_mul_right _ hf
      _ = 2 ^ (k * (k + 1)) := by
        rw [← pow_mul, ← pow_add]
        congr 1
  have hc : 2 ^ k * (k.factorial * 2 ^ k) ^ (2 ^ k) ≤
      (2 ^ (1 + (k + 1) * 2 ^ k)) ^ k := by
    calc
      2 ^ k * (k.factorial * 2 ^ k) ^ (2 ^ k) ≤
          2 ^ k * (2 ^ (k * (k + 1))) ^ (2 ^ k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC _)
      _ = (2 ^ (1 + (k + 1) * 2 ^ k)) ^ k := by
        rw [← pow_mul, ← pow_add, ← pow_mul]
        congr 1
        ring
  exact (sumRep_pow_le k n hn).trans (Nat.mul_le_mul_right _ hc)

private theorem exp_half_ge_two_mul_sq {t : ℝ} (ht : 32 ≤ t) :
    2 * t ^ 2 ≤ Real.exp (t / 2) := by
  have ht0 : 0 ≤ t / 2 := by linarith
  have h := Real.pow_div_factorial_le_exp (t / 2) ht0 4
  norm_num [Nat.factorial] at h
  have ht2 : 1024 ≤ t ^ 2 := by nlinarith
  have hprod : 0 ≤ (t ^ 2) * (t ^ 2 - 768) :=
    mul_nonneg (sq_nonneg t) (by linarith)
  nlinarith

private theorem exists_moment_order {t : ℝ} (ht : 32 ≤ t) :
    ∃ k : ℕ, 0 < k ∧ t / 4 ≤ (k : ℝ) ∧
      (1 + ((k : ℝ) + 1) * (2 : ℝ) ^ k) * Real.log 2 ≤ Real.exp t / t := by
  let k := ⌈t / 4⌉₊
  have ht0 : 0 < t := by linarith
  have hk0 : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkl : t / 4 ≤ (k : ℝ) := Nat.le_ceil _
  have hku : (k : ℝ) < t / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkhalf : (k : ℝ) ≤ t / 2 := by linarith
  have hksucc : (k : ℝ) + 1 ≤ t := by linarith
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpow : (2 : ℝ) ^ k ≤ Real.exp (t / 2) := by
    calc
      (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr <|
        (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)).trans (by simpa using hkhalf)
  have hexp1 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hone : 1 ≤ t * Real.exp (t / 2) := by nlinarith
  have hupper : (1 + ((k : ℝ) + 1) * (2 : ℝ) ^ k) * Real.log 2 ≤
      2 * t * Real.exp (t / 2) := by
    calc
      (1 + ((k : ℝ) + 1) * (2 : ℝ) ^ k) * Real.log 2 ≤
          1 + ((k : ℝ) + 1) * (2 : ℝ) ^ k := by
        nlinarith [show 0 ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ k by positivity]
      _ ≤ 1 + t * Real.exp (t / 2) := by
        gcongr
      _ ≤ 2 * t * Real.exp (t / 2) := by linarith
  refine ⟨k, hk0, hkl, hupper.trans ?_⟩
  apply (le_div_iff₀ ht0).mpr
  have hm := mul_le_mul_of_nonneg_right (exp_half_ge_two_mul_sq ht)
    (Real.exp_pos (t / 2)).le
  have he : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hm
  nlinarith

/-- An explicit bound past a fixed (very large) threshold. -/
theorem sumRep_le_exp_log_div_loglog {n : ℕ} (hn : 1 < n)
    (hlog : 32 ≤ Real.log (Real.log (n : ℝ))) :
    (sumRep cubeSet n : ℝ) ≤
      Real.exp (5 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  by_cases hr : sumRep cubeSet n = 0
  · simp only [hr, Nat.cast_zero]
    exact (Real.exp_pos _).le
  have hrpos : (0 : ℝ) < sumRep cubeSet n := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have ht : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  obtain ⟨k, hk, hkl, hb⟩ := exists_moment_order hlog
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : (sumRep cubeSet n : ℝ) ^ k ≤
      ((2 : ℝ) ^ (1 + (k + 1) * 2 ^ k)) ^ k * (n : ℝ) := by
    exact_mod_cast sumRep_pow_le_geometric k n (by omega)
  have hp := Real.log_le_log (pow_pos hrpos k) hpow
  rw [Real.log_pow, Real.log_mul (by positivity) hnpos.ne',
    Real.log_pow, Real.log_pow] at hp
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hp
  have hlogr : Real.log (sumRep cubeSet n : ℝ) ≤
      (1 + ((k : ℝ) + 1) * (2 : ℝ) ^ k) * Real.log 2 + Real.log (n : ℝ) / k := by
    apply (mul_le_mul_iff_right₀ hkpos).mp
    nlinarith [div_mul_cancel₀ (Real.log (n : ℝ)) hkpos.ne']
  have hfrac : Real.log (n : ℝ) / k ≤
      4 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    apply (div_le_div_iff₀ hkpos ht).mpr
    nlinarith [mul_le_mul_of_nonneg_left hkl hL.le]
  rw [Real.exp_log hL] at hb
  apply (Real.log_le_iff_le_exp hrpos).mp
  calc
    Real.log (sumRep cubeSet n : ℝ) ≤
        (1 + ((k : ℝ) + 1) * (2 : ℝ) ^ k) * Real.log 2 + Real.log (n : ℝ) / k := hlogr
    _ ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) +
        4 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := add_le_add hb hfrac
    _ = 5 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by ring

/-- A quantitative subpolynomial bound, still weaker than any fixed-power
logarithmic upper bound. -/
theorem eventually_sumRep_le_exp_log_div_loglog :
    ∀ᶠ n : ℕ in atTop, (sumRep cubeSet n : ℝ) ≤
      Real.exp (5 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  have hlim : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop 1, hlim.eventually_ge_atTop 32] with n hn hlog
  exact sumRep_le_exp_log_div_loglog hn hlog

theorem sumRep_isBigO_exp_log_div_loglog :
    (fun n : ℕ => (sumRep cubeSet n : ℝ)) =O[atTop]
      (fun n : ℕ => Real.exp (5 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_sumRep_le_exp_log_div_loglog] with n hn
  simpa only [one_mul, Real.norm_eq_abs, Nat.abs_cast, abs_of_pos (Real.exp_pos _)] using hn

private theorem eventually_log_pow_le_exp_log_div_loglog (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ (C + 1) ≤
      Real.exp (5 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  have hLlim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htlim := Real.tendsto_log_atTop.comp hLlim
  filter_upwards [hLlim.eventually_gt_atTop 0,
    htlim.eventually_ge_atTop (6 * ((C : ℝ) + 1))] with n hL ht
  change 6 * ((C : ℝ) + 1) ≤ Real.log (Real.log (n : ℝ)) at ht
  have htpos : 0 < Real.log (Real.log (n : ℝ)) := by
    linarith [Nat.cast_nonneg (α := ℝ) C]
  have hseries := Real.pow_div_factorial_le_exp
    (Real.log (Real.log (n : ℝ))) htpos.le 3
  norm_num [Nat.factorial] at hseries
  rw [Real.exp_log hL] at hseries
  have hprod := mul_nonneg (sub_nonneg.mpr ht)
    (sq_nonneg (Real.log (Real.log (n : ℝ))))
  have hexponent : ((C : ℝ) + 1) * Real.log (Real.log (n : ℝ)) ≤
      5 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    apply (le_div_iff₀ htpos).mpr
    nlinarith
  calc
    (Real.log (n : ℝ)) ^ (C + 1) =
        Real.exp (((C : ℝ) + 1) * Real.log (Real.log (n : ℝ))) := by
      rw [← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log hL]
    _ ≤ Real.exp (5 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
      Real.exp_le_exp.mpr hexponent

/-- The upper envelope obtained here is not logarithmic-power bounded.
This says nothing contrary to the conjecture about the smaller representation count. -/
theorem not_isBigO_exp_log_div_loglog_log_pow (C : ℕ) :
    ¬ ((fun n : ℕ => Real.exp (5 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      =O[atTop] (fun n : ℕ => (Real.log (n : ℝ)) ^ C)) := by
  intro h
  obtain ⟨K, hK, hb⟩ := Asymptotics.isBigO_iff'.mp h
  have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hb, eventually_log_pow_le_exp_log_div_loglog C,
      hlim.eventually_gt_atTop K, hlim.eventually_gt_atTop 0] with n hb hlower hlarge hpos
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (pow_nonneg hpos.le C)] at hb
    have hstrict : K * (Real.log (n : ℝ)) ^ C < (Real.log (n : ℝ)) ^ (C + 1) := by
      simpa [pow_succ, mul_comm] using mul_lt_mul_of_pos_right hlarge (pow_pos hpos C)
    exact (not_le_of_gt hstrict) (hlower.trans hb)
  obtain ⟨n, hn⟩ := hfalse.exists
  exact hn

end Erdos829.Arithmetic
