import Submission.PartialDivisor

/-!
# Subpolynomial bounds for the number of sums of two cubes

The number of divisors of a nonzero natural number, and hence the number of
ordered representations as a sum of two cubes, has every fixed power bounded
by a constant times the number itself.  The proof uses only elementary natural
number estimates and the prime factorization formula for the divisor count.
In particular, these bounds do not prove the conjectured polylogarithmic bound.
-/

open AdditiveCombinatorics Asymptotics Filter Finset Topology

namespace Erdos829

/-- A uniform elementary bound for a polynomial by powers of two. -/
theorem succ_pow_le_factorial_mul_two_pow (k e : ℕ) :
    (e + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ e := by
  calc
    (e + 1) ^ k ≤ (e + 1).ascFactorial k := Nat.pow_succ_le_ascFactorial _ _
    _ = k.factorial * (e + k).choose k := Nat.ascFactorial_eq_factorial_mul_choose e k
    _ ≤ k.factorial * 2 ^ (e + k) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow (e + k) k)
    _ = (k.factorial * 2 ^ k) * 2 ^ e := by rw [pow_add]; ac_rfl

/-- The local factor in the divisor-count estimate.  Only bases below `2^k`
incur the fixed multiplicative cost. -/
theorem divisor_local_pow_bound (k e p : ℕ) (hp : 2 ≤ p) :
    (e + 1) ^ k ≤ (if p < 2 ^ k then k.factorial * 2 ^ k else 1) * p ^ e := by
  by_cases hsmall : p < 2 ^ k
  · rw [if_pos hsmall]
    exact (succ_pow_le_factorial_mul_two_pow k e).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e))
  · rw [if_neg hsmall, one_mul]
    calc
      (e + 1) ^ k ≤ (2 ^ e) ^ k :=
        Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) k
      _ = (2 ^ k) ^ e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e k]
      _ ≤ p ^ e := Nat.pow_le_pow_left (Nat.le_of_not_gt hsmall) e

/-- For every exponent `k`, the `k`th power of the divisor count is bounded
by a constant depending only on `k` times `n`.  The bound includes `k = 0`
and `n = 1`. -/
theorem divisors_card_pow_le (k n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ^ k ≤ (k.factorial * 2 ^ k) ^ (2 ^ k) * n := by
  classical
  have hcard : (n.primeFactors.filter (fun p => p < 2 ^ k)).card ≤ 2 ^ k := by
    calc
      _ ≤ (Finset.range (2 ^ k)).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = _ := Finset.card_range _
  have hA : 0 < k.factorial * 2 ^ k :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by decide))
  calc
    n.divisors.card ^ k = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ k := by
      rw [Nat.card_divisors hn, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < 2 ^ k then k.factorial * 2 ^ k else 1) * p ^ n.factorization p := by
      apply Finset.prod_le_prod'
      intro p hp
      exact divisor_local_pow_bound k (n.factorization p) p
        (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (k.factorial * 2 ^ k) ^
        (n.primeFactors.filter (fun p => p < 2 ^ k)).card * n := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
        ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ (k.factorial * 2 ^ k) ^ (2 ^ k) * n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA hcard)

/-- An explicit constant for the bound on ordered sums of two cubes. -/
theorem sumRep_cubes_pow_le (k n : ℕ) (hn : n ≠ 0) :
    (sumRep cubes n) ^ k ≤
      (2 ^ k * (k.factorial * 2 ^ k) ^ (2 ^ k)) * n := by
  calc
    (sumRep cubes n) ^ k ≤ (2 * n.divisors.card) ^ k :=
      Nat.pow_le_pow_left (sumRep_le_twice_divisors n hn) k
    _ = 2 ^ k * n.divisors.card ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * ((k.factorial * 2 ^ k) ^ (2 ^ k) * n) :=
      Nat.mul_le_mul_left _ (divisors_card_pow_le k n hn)
    _ = _ := by rw [mul_assoc]

/-- Every fixed power of the number of representations is `O(n)`, with a
natural-number constant.  This holds also for `k = 0`. -/
theorem exists_sumRep_cubes_pow_le (k : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 → (sumRep cubes n) ^ k ≤ C * n := by
  exact ⟨2 ^ k * (k.factorial * 2 ^ k) ^ (2 ^ k), sumRep_cubes_pow_le k⟩

/-- Natural-number bounds for all positive powers give real-power bounds
for every positive real exponent. -/
private theorem exists_rpow_bound_of_pow_le (f : ℕ → ℕ)
    (hf : ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 → f n ^ k ≤ C * n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (f n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  let k : ℕ := j + 1
  have hk : k ≠ 0 := by simp [k]
  have hrecip : (k : ℝ)⁻¹ ≤ ε := by
    simpa [k, one_div] using hj.le
  obtain ⟨C, hC⟩ := hf k
  refine ⟨(C : ℝ) ^ (k : ℝ)⁻¹, Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  intro n hn
  have hpow : (f n : ℝ) ^ k ≤ (C : ℝ) * (n : ℝ) := by
    exact_mod_cast hC n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  calc
    (f n : ℝ) = ((f n : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hk).symm
    _ ≤ ((C : ℝ) * (n : ℝ)) ^ (k : ℝ)⁻¹ :=
      Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) k) hpow
        (inv_nonneg.mpr (Nat.cast_nonneg k))
    _ = (C : ℝ) ^ (k : ℝ)⁻¹ * (n : ℝ) ^ (k : ℝ)⁻¹ :=
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ ≤ (C : ℝ) ^ (k : ℝ)⁻¹ * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hrecip)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The divisor-count function is pointwise `O(n^ε)` for any positive real
`ε`, with the bound holding for every nonzero `n`. -/
theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  apply exists_rpow_bound_of_pow_le (fun n => n.divisors.card) ?_ ε hε
  intro k
  exact ⟨(k.factorial * 2 ^ k) ^ (2 ^ k), divisors_card_pow_le k⟩

/-- The ordered representation count is pointwise `O(n^ε)` for every
positive real `ε`, with the bound holding for every nonzero `n`. -/
theorem sumRep_cubes_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
      (sumRep cubes n : ℝ) ≤ C * (n : ℝ) ^ ε :=
  exists_rpow_bound_of_pow_le (fun n => sumRep cubes n)
    exists_sumRep_cubes_pow_le ε hε

/-- The representation count is `O(n^ε)` for every `ε > 0`. -/
theorem sumRep_cubes_isBigO_rpow (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (sumRep cubes n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ε) := by
  obtain ⟨C, _, hC⟩ := sumRep_cubes_le_rpow ε hε
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hC n (by omega)

/-- Since the bound holds for every positive exponent, it is in fact
`o(n^ε)` for every `ε > 0`. -/
theorem sumRep_cubes_isLittleO_rpow (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (sumRep cubes n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ε) := by
  have hhalf : 0 < ε / 2 := by linarith
  refine (sumRep_cubes_isBigO_rpow (ε / 2) hhalf).trans_isLittleO ?_
  have hnonzero : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ε = 0 → (n : ℝ) ^ (ε / 2) = 0 := by
    filter_upwards [eventually_ne_atTop 0] with n hn hzero
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact ((Real.rpow_pos_of_pos hnpos ε).ne' hzero).elim
  apply (isLittleO_iff_tendsto' hnonzero).2
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ε / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hhalf).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsub : ε / 2 - ε = -(ε / 2) := by ring
  rw [← Real.rpow_sub hnpos, hsub]

/-- A coarse double-exponential upper bound on the explicit constant. -/
private theorem sumRep_explicit_constant_le_double_pow (k : ℕ) (hk : 1 ≤ k) :
    2 ^ k * (k.factorial * 2 ^ k) ^ (2 ^ k) ≤ 2 ^ (2 ^ (4 * k)) := by
  have hs : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hk2 : k ≤ 2 ^ k := by omega
  have hA : k.factorial * 2 ^ k ≤ 2 ^ (k * k + k) := by
    calc
      _ ≤ k ^ k * 2 ^ k := Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)
      _ ≤ (2 ^ k) ^ k * 2 ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk2 k)
      _ = _ := by rw [← pow_mul, ← pow_add]
  have hexp : k * k + k ≤ 2 ^ (2 * k) := by
    calc
      _ = k * (k + 1) := by ring
      _ ≤ (2 ^ k) * (2 ^ k) := Nat.mul_le_mul hk2 hs
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hA' : k.factorial * 2 ^ k ≤ 2 ^ (2 ^ (2 * k)) :=
    hA.trans (Nat.pow_le_pow_right (by decide) hexp)
  have heq : (2 ^ (2 ^ (2 * k)) : ℕ) ^ (2 ^ k) = 2 ^ (2 ^ (3 * k)) := by
    rw [← pow_mul, ← pow_add]
    congr 2; omega
  have hkle : k ≤ 2 ^ (3 * k) :=
    hk2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hexp' : k + 2 ^ (3 * k) ≤ 2 ^ (4 * k) := by
    calc
      _ ≤ 2 ^ (3 * k) + 2 ^ (3 * k) := Nat.add_le_add_right hkle _
      _ = 2 ^ (3 * k + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 ^ k * (2 ^ (2 ^ (2 * k))) ^ (2 ^ k) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA' _)
    _ = 2 ^ (k + 2 ^ (3 * k)) := by rw [heq, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp'

/-- If the binary logarithm is large enough, the high moment costs at most `n²`. -/
private theorem sumRep_cubes_pow_le_square_of_log (k n : ℕ) (hk : 1 ≤ k) (hn : n ≠ 0)
    (hsize : 2 ^ (4 * k) ≤ Nat.log 2 n) :
    (sumRep cubes n) ^ k ≤ n ^ 2 := by
  have hC : 2 ^ k * (k.factorial * 2 ^ k) ^ (2 ^ k) ≤ n := by
    calc
      _ ≤ 2 ^ (2 ^ (4 * k)) := sumRep_explicit_constant_le_double_pow k hk
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hsize
      _ ≤ n := Nat.pow_log_le_self 2 hn
  calc
    _ ≤ (2 ^ k * (k.factorial * 2 ^ k) ^ (2 ^ k)) * n :=
      sumRep_cubes_pow_le k n hn
    _ ≤ n * n := Nat.mul_le_mul_right n hC
    _ = n ^ 2 := by ring

/-- Taking a moment growing with `n`: for `n ≥ 65536`, the
`⌊log₂(log₂ n)/4⌋`th power of the representation count is at most `n²`. -/
theorem sumRep_cubes_pow_natLog_le_square (n : ℕ) (hn : 65536 ≤ n) :
    (sumRep cubes n) ^ (Nat.log 2 (Nat.log 2 n) / 4) ≤ n ^ 2 := by
  have hn' : 2 ^ 16 ≤ n := by norm_num; exact hn
  have hn0 : n ≠ 0 := by omega
  have hN : 16 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn'
  have hM : 4 ≤ Nat.log 2 (Nat.log 2 n) := by
    apply Nat.le_log_of_pow_le (by decide)
    norm_num
    exact hN
  apply sumRep_cubes_pow_le_square_of_log _ n (by omega) hn0
  calc
    _ ≤ 2 ^ Nat.log 2 (Nat.log 2 n) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ Nat.log 2 n := Nat.pow_log_le_self 2 (by omega)

/-- A uniform quantitative subpolynomial bound for all `n ≥ 65536`.
The coefficient `16` is deliberately coarse; this is not a polylogarithmic
bound. -/
theorem sumRep_cubes_le_exp_log_div_loglog (n : ℕ) (hn : 65536 ≤ n) :
    (sumRep cubes n : ℝ) ≤
      Real.exp (16 * Real.log n / Real.log (Real.log n)) := by
  let N : ℕ := Nat.log 2 n
  let M : ℕ := Nat.log 2 N
  let k : ℕ := M / 4
  have hn' : 2 ^ 16 ≤ n := by norm_num; exact hn
  have hn0 : n ≠ 0 := by omega
  have hN : 16 ≤ N := Nat.le_log_of_pow_le (by decide) hn'
  have hM : 4 ≤ M := by
    apply Nat.le_log_of_pow_le (by decide)
    norm_num
    exact hN
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have hlog2lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hlog2upper : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hloglower : (16 : ℝ) * Real.log 2 ≤ Real.log n := by
    calc
      _ = Real.log ((2 : ℝ) ^ 16) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast hn')
  have hlogpos : 0 < Real.log n := by linarith
  have hloglogpos : 0 < Real.log (Real.log n) := Real.log_pos (by linarith)
  have hnle : n ≤ 2 ^ (N + 1) := by
    exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) n)
  have hNle : N + 1 ≤ 2 ^ (M + 1) := by
    exact Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) N)
  have hlogle : Real.log n ≤ (N : ℝ) + 1 := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (N + 1)) :=
        Real.log_le_log hnpos (by exact_mod_cast hnle)
      _ = ((N : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (N : ℝ) + 1 := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
  have hMkle : M + 1 ≤ 8 * k := by dsimp [k]; omega
  have hloglogle : Real.log (Real.log n) ≤ 8 * (k : ℝ) := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (M + 1)) :=
        Real.log_le_log hlogpos (hlogle.trans (by exact_mod_cast hNle))
      _ = ((M : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (M : ℝ) + 1 := by nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ))]
      _ ≤ 8 * (k : ℝ) := by exact_mod_cast hMkle
  have hratio : (2 : ℝ) / (k : ℝ) ≤ 16 / Real.log (Real.log n) := by
    apply (div_le_div_iff₀ hkpos hloglogpos).2
    linarith
  have hpow : (sumRep cubes n : ℝ) ^ k ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast sumRep_cubes_pow_natLog_le_square n hn
  calc
    (sumRep cubes n : ℝ) = ((sumRep cubes n : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hk0).symm
    _ ≤ ((n : ℝ) ^ 2) ^ (k : ℝ)⁻¹ :=
      Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) k) hpow (inv_nonneg.mpr hkpos.le)
    _ = Real.exp ((2 / (k : ℝ)) * Real.log n) := by
      rw [Real.rpow_def_of_pos (pow_pos hnpos _), Real.log_pow]
      congr 1
      ring
    _ ≤ Real.exp (16 * Real.log n / Real.log (Real.log n)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (16 / Real.log (Real.log n)) * Real.log n :=
          mul_le_mul_of_nonneg_right hratio hlogpos.le
        _ = _ := by ring

/-- The explicit uniform estimate as a big-O statement. -/
theorem sumRep_cubes_isBigO_exp_log_div_loglog :
    (fun n : ℕ => (sumRep cubes n : ℝ)) =O[atTop]
      (fun n : ℕ => Real.exp (16 * Real.log n / Real.log (Real.log n))) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 65536] with n hn
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (sumRep cubes n) : (0 : ℝ) ≤ _),
    abs_of_pos (Real.exp_pos _), one_mul] using sumRep_cubes_le_exp_log_div_loglog n hn

/-- A positive log/log-log exponential is little-o of every positive power. -/
theorem exp_log_div_loglog_isLittleO_rpow (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    (fun n : ℕ => Real.exp (a * Real.log n / Real.log (Real.log n))) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ε) := by
  have hhalf : 0 < ε / 2 := by linarith
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hbig : (fun n : ℕ => Real.exp (a * Real.log n / Real.log (Real.log n))) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (ε / 2)) := by
    apply IsBigO.of_bound 1
    filter_upwards [hloglog.eventually_ge_atTop (2 * a / ε), eventually_ge_atTop 2] with n hlog hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlogpos : 0 < Real.log (Real.log n) := (div_pos (by positivity) hε).trans_le hlog
    have hle : 2 * a ≤ Real.log (Real.log n) * ε := (div_le_iff₀ hε).mp hlog
    have hratio : a / Real.log (Real.log n) ≤ ε / 2 := by
      apply (div_le_iff₀ hlogpos).2
      nlinarith
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul]
    rw [Real.rpow_def_of_pos hnpos]
    apply Real.exp_le_exp.mpr
    calc
      _ = (a / Real.log (Real.log n)) * Real.log n := by ring
      _ ≤ (ε / 2) * Real.log n :=
        mul_le_mul_of_nonneg_right hratio (Real.log_natCast_nonneg n)
      _ = _ := by ring
  refine hbig.trans_isLittleO ?_
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (isLittleO_exp_mul_rpow_of_lt 0 (show ε / 2 < ε by linarith)).comp_tendsto hl
  refine ht.congr' ?_ ?_
  all_goals
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp [Real.rpow_def_of_pos hnpos, mul_comm]

/-- Every fixed logarithmic power is little-o of a positive log/log-log
exponential.  This compares the bound's scale, not the representation count. -/
theorem log_pow_isLittleO_exp_log_div_loglog (a : ℝ) (ha : 0 < a) (C : ℕ) :
    (fun n : ℕ => (Real.log n) ^ C) =o[atTop]
      (fun n : ℕ => Real.exp (a * Real.log n / Real.log (Real.log n))) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpoly : (fun n : ℕ => (Real.log n) ^ C) =o[atTop]
      (fun n : ℕ => (Real.log n) ^ (C + 1)) :=
    (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (Nat.lt_succ_self C)).comp_tendsto hl
  have hdpos : 0 < (C : ℝ) + 1 := by positivity
  have hcpos : 0 < a / ((C : ℝ) + 1) := div_pos ha hdpos
  have hsmall := ((Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto hl).bound hcpos
  have hbig : (fun n : ℕ => (Real.log n) ^ (C + 1)) =O[atTop]
      (fun n : ℕ => Real.exp (a * Real.log n / Real.log (Real.log n))) := by
    apply IsBigO.of_bound 1
    filter_upwards [hsmall, hl.eventually_gt_atTop 1] with n hs hn
    have hLpos : 0 < Real.log n := by linarith
    have htpos : 0 < Real.log (Real.log n) := Real.log_pos hn
    have hs' : (Real.log (Real.log n)) ^ 2 ≤ a / ((C : ℝ) + 1) * Real.log n := by
      simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (Real.log (Real.log n))), abs_of_pos hLpos] using hs
    have hmul := mul_le_mul_of_nonneg_left hs' hdpos.le
    have heq : ((C : ℝ) + 1) * (a / ((C : ℝ) + 1) * Real.log n) = a * Real.log n := by
      field_simp
    rw [heq] at hmul
    have hexp : ((C : ℝ) + 1) * Real.log (Real.log n) ≤
        a * Real.log n / Real.log (Real.log n) := by
      apply (le_div_iff₀ htpos).2
      nlinarith [hmul]
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hLpos.le _),
      abs_of_pos (Real.exp_pos _), one_mul]
    calc
      _ = Real.exp (Real.log ((Real.log n) ^ (C + 1))) :=
        (Real.exp_log (pow_pos hLpos _)).symm
      _ = Real.exp (((C : ℝ) + 1) * Real.log (Real.log n)) := by
        rw [Real.log_pow]; push_cast; ring
      _ ≤ _ := Real.exp_le_exp.mpr hexp
  exact hpoly.trans_isBigO hbig

end Erdos829
