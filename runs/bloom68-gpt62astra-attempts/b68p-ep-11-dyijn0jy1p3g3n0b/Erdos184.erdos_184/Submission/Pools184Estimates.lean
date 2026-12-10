import Submission.Pools184Counting

/-!
# Probability estimates for routing pools

Each test on `k` vertices is allotted probability `s^(-3000*k)`. For the
lower tail we tilt by `-1`; for the upper tail we tilt by `4 log s`.
-/

namespace EG184.Routing.PoolSampling

open scoped BigOperators

noncomputable section

/-- Per-test failure budget. -/
def rate (s k : ℕ) : ℝ := 1 / ((s : ℝ)^3000)^k

private theorem exp_rate {s : ℕ} (hs : 0 < s) (k : ℕ) :
    Real.exp (-(3000 * Real.log s) * (k : ℝ)) = rate s k := by
  rw [neg_mul, Real.exp_neg, mul_comm _ (k : ℝ), Real.exp_nat_mul,
    show (3000 : ℝ) = ((3000 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hs)]
  simp [rate]

/-- For cuts there is one distinguished label. The assumed number of trials
leaves a factor of order `s^27` between the mean and the required cut size. -/
theorem cut_tail {α : Type*} [DecidableEq α] [Fintype α] {s k : ℕ} (hs : 10000 ≤ s)
    (B : Finset α) (L : Finset (Fin (s^16))) (hL : L.card = 1)
    (hm : s^983 * k ≤ B.card) (P : (α → Fin (s^16)) → Prop)
    (h : ∀ w, P w → hits B L w < s^940 * k) : prob P ≤ rate s k := by
  classical
  have hs' : 10000 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1 : 1 ≤ (s : ℝ) := by linarith
  have hs0 : 0 < (s : ℝ) := by linarith
  let _ : NeZero (s^16) := ⟨pow_ne_zero 16 (by omega)⟩
  have hm' : (s : ℝ)^967 * k ≤ (B.card : ℝ)/(s : ℝ)^16 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc _ = (s : ℝ)^983 * k := by ring
         _ ≤ _ := by exact_mod_cast hm
  have hlog : Real.log s ≤ (s : ℝ)^940 := (Real.log_le_self hs0.le).trans (by
    simpa using (pow_le_pow_right₀ hs1 (show 1 ≤ 940 by decide)))
  have hpow : 10000 * (s : ℝ)^940 ≤ (s : ℝ)^967 := calc
    _ ≤ (s : ℝ)^940 * s := by rw [mul_comm]; gcongr
    _ = (s : ℝ)^941 := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hs1 (by decide)
  have hgap : (s : ℝ)^940 + 3000 * Real.log s ≤ (s : ℝ)^967 / 2 := by
    linarith only [hpow, hlog, (show 0 ≤ (s : ℝ)^940 by positivity)]
  have hhalf := mul_le_mul_of_nonneg_left (show Real.exp (-1) - 1 ≤ -(1/2 : ℝ) by
    linarith only [Real.exp_neg_one_lt_half]) (show 0 ≤ (B.card : ℝ)/(s : ℝ)^16 by positivity)
  calc
    prob P ≤ _ := prob_le_moment B L ((s : ℝ)^940 * k) (-1) P fun w hw ↦ by
      have ht : (hits B L w : ℝ) < (s : ℝ)^940 * k := by exact_mod_cast h w hw
      linarith only [ht]
    _ ≤ Real.exp (-(3000 * Real.log s) * (k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      simp only [hL, Fintype.card_fin, Nat.cast_pow, Nat.cast_one]
      have hmom : (B.card : ℝ) * (1 / (s : ℝ)^16 * (Real.exp (-1) - 1)) ≤ -((s : ℝ)^967 * k)/2 := calc
        _ = (B.card : ℝ)/(s : ℝ)^16 * (Real.exp (-1) - 1) := by ring
        _ ≤ _ := hhalf
        _ ≤ _ := by linarith only [hm']
      linarith only [hmom, mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg k)]
    _ = _ := exp_rate (by omega) k

/-- For induced subgraphs there are at most three distinguished labels.
The tilt costs `s^4` per trial, still leaving `s^12` in the denominator. -/
theorem density_tail {α : Type*} [DecidableEq α] [Fintype α] {s k : ℕ} (hs : 10000 ≤ s)
    (hk : 0 < k) (hN : k ≤ s^1001) (B : Finset α) (L : Finset (Fin (s^16)))
    (hL : L.card ≤ 3) (hm : B.card ≤ k^2) (P : (α → Fin (s^16)) → Prop)
    (h : ∀ w, P w → 1024 * (k : ℝ)^(2 - 1/128 : ℝ) < (hits B L w : ℝ)) :
    prob P ≤ rate s k := by
  classical
  let _ : NeZero (s^16) := ⟨pow_ne_zero 16 (by omega)⟩
  have hs' : 10000 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1 : 1 ≤ (s : ℝ) := by linarith
  have hs0 : 0 < (s : ℝ) := by linarith
  have hlog : 1 ≤ Real.log s := (Real.le_log_iff_exp_le hs0).mpr (by linarith only [hs', Real.exp_one_lt_three])
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let t := (k : ℝ)^(2 - 1/128 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hk0.le _
  have htk : (k : ℝ) ≤ t := by
    simpa [t] using Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 : ℝ) ≤ 2 - 1/128)
  have hsmall : (k : ℝ)^(1/128 : ℝ) ≤ (s : ℝ)^8 := calc
    _ ≤ ((s : ℝ)^1001)^(1/128 : ℝ) := Real.rpow_le_rpow hk0.le (by exact_mod_cast hN) (by norm_num)
    _ = (s : ℝ)^((1001 : ℝ)*(1/128)) := by rw [Real.rpow_mul hs0.le]; norm_cast
    _ ≤ _ := by simpa using Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num : (1001 : ℝ)*(1/128) ≤ 8)
  have hcard : (B.card : ℝ) ≤ t * (s : ℝ)^8 := calc
    _ ≤ (k : ℝ)^2 := by exact_mod_cast hm
    _ = t * (k : ℝ)^(1/128 : ℝ) := by dsimp [t]; rw [← Real.rpow_add hk0]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall ht
  have he : Real.exp (4 * Real.log s) = (s : ℝ)^4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hs0]
  have hc : (L.card : ℝ) ≤ 3 := by exact_mod_cast hL
  have hmom : (B.card : ℝ) * ((L.card : ℝ)/(s : ℝ)^16 * (Real.exp (4 * Real.log s) - 1)) ≤ 3 * t := calc
    _ = ((B.card : ℝ)*L.card*((s : ℝ)^4 - 1))/(s : ℝ)^16 := by rw [he]; ring
    _ ≤ ((B.card : ℝ)*L.card*(s : ℝ)^4)/(s : ℝ)^16 := by gcongr; linarith
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ (t*(s : ℝ)^8)*3*(s : ℝ)^4 := by gcongr
        _ = (3*t)*(s : ℝ)^12 := by ring
        _ ≤ (3*t)*(s : ℝ)^16 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 (by decide)) (by positivity)
  have hcost := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ 1096 * Real.log s by linarith only [hlog]) ht
  have hdom := mul_le_mul_of_nonneg_left htk (show 0 ≤ 3000 * Real.log s by linarith only [hlog])
  calc
    prob P ≤ _ := prob_le_moment B L (-(4 * Real.log s) * (1024*t)) (4 * Real.log s) P fun w hw ↦ by
      have hh : 1024 * t ≤ (hits B L w : ℝ) := (h w hw).le
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * Real.log s by linarith only [hlog])]
    _ ≤ Real.exp (-(3000 * Real.log s) * (k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      simp only [Fintype.card_fin, Nat.cast_pow]
      linarith only [hmom, hcost, hdom]
    _ = _ := exp_rate (by omega) k

/-- Summing the per-test budgets over sizes and choices of vertices costs less
than one, even for `s^3` different families of tests. -/
theorem rate_budget {s N z : ℕ} (hs : 10000 ≤ s) (hN : N ≤ s^1001) (hz : z ≤ s^3) :
    (z : ℝ) * (∑ k ∈ Finset.range N, (N.choose (k+1) : ℝ) * rate s (k+1)) < 1 := by
  have hs' : 10000 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1 : 1 < (s : ℝ) := by linarith
  have hpos : 0 < (s : ℝ) := by linarith
  have hN' : (N : ℝ) ≤ (s : ℝ)^1001 := by exact_mod_cast hN
  have hterm (k : ℕ) : (N.choose (k+1) : ℝ) * rate s (k+1) ≤ 1/(s : ℝ)^1999 := calc
    _ ≤ ((s : ℝ)^1001)^(k+1) * rate s (k+1) := by
      refine mul_le_mul_of_nonneg_right ?_ (by dsimp [rate]; positivity)
      exact (show (N.choose (k+1) : ℝ) ≤ (N : ℝ)^(k+1) by exact_mod_cast Nat.choose_le_pow N (k+1)).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg N) hN' _)
    _ = 1 / ((s : ℝ)^1999)^(k+1) := by
      unfold rate
      rw [show (s : ℝ)^3000 = (s : ℝ)^1001 * (s : ℝ)^1999 by ring, mul_pow]
      field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by
      simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ hs1.le : 1 ≤ (s : ℝ)^1999) (Nat.succ_le_succ (Nat.zero_le k)))
  calc
    _ ≤ (z : ℝ) * (∑ _k ∈ Finset.range N, 1/(s : ℝ)^1999) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (Nat.cast_nonneg _)
    _ = (z : ℝ) * N / (s : ℝ)^1999 := by simp [nsmul_eq_mul]; ring
    _ < 1 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      rw [one_mul]
      calc
        _ ≤ (s : ℝ)^3 * (s : ℝ)^1001 := mul_le_mul (by exact_mod_cast hz) hN' (Nat.cast_nonneg _) (by positivity)
        _ = (s : ℝ)^1004 := by ring
        _ < _ := pow_lt_pow_right₀ hs1 (by decide)

end
end EG184.Routing.PoolSampling
