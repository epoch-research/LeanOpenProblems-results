import Submission.EG184.Defs

/-!
# Numerical scales for region selection

The growth factor is fixed. An index affordable by the core size satisfies
`(100^i)^20 ≤ log n`, so the variable exponent in `scale` is small uniformly
in the chosen index. We bound even the 80000th power of its rounded scale by
`n`, hence its 40000th power by `sqrt n`.
-/

namespace EG184.Region

open Filter

def growthFactor : ℕ := 100 ^ 200

noncomputable def scale (L : ℝ) (i : ℕ) : ℝ := (L ^ 10) ^ (100 ^ i : ℕ)

theorem scale_zero (L : ℝ) : scale L 0 = L^10 := by simp [scale]

theorem scale_succ (L : ℝ) (i : ℕ) : scale L (i+1) = (scale L i)^100 := by
  simp only [scale, pow_succ 100 i, pow_mul]

theorem first_scale_le {L : ℝ} (hL : 1 ≤ L) (i : ℕ) : L^10 ≤ scale L i :=
  le_self_pow₀ (one_le_pow₀ hL) (pow_ne_zero _ (by decide : (100:ℕ) ≠ 0))

/-- The whole cost of earlier fast growth is at most `(log n)^10`. -/
theorem index_bound {L : ℝ} (hL : 0 ≤ L) {i : ℕ} (hg : (growthFactor:ℝ)^i ≤ L^10) :
    ((100:ℝ)^i)^20 ≤ L := by
  apply le_of_pow_le_pow_left₀ (n := 10) (by decide) hL
  calc
    _ = (100:ℝ)^((i*20)*10) := by simp only [pow_mul]
    _ = (100:ℝ)^(200*i) := by congr 1; omega
    _ = (growthFactor:ℝ)^i := by simp only [growthFactor, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
    _ ≤ L^10 := hg

/-- The only eventual analytic input: `log L = o(sqrt L)` for `L = log n → ∞`. -/
theorem eventually_log_slack : ∀ᶠ n : ℕ in atTop,
    1000000 ≤ Real.log n ∧ Real.log (Real.log n) ≤ Real.sqrt (Real.log n) / 1000000 := by
  have ht : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo := (isLittleO_log_rpow_atTop (r := (1/2:ℝ)) (by norm_num)).bound
    (c := (1/1000000:ℝ)) (by norm_num)
  filter_upwards [ht.eventually_ge_atTop 1000000, ht.eventually hlo] with n hL h
  refine ⟨hL, ?_⟩
  change ‖Real.log (Real.log n)‖ ≤ 1/1000000 * ‖(Real.log n)^((1:ℝ)/2)‖ at h
  change (1000000:ℝ) ≤ Real.log n at hL
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.log_nonneg (by linarith))] at h
  linarith only [h]

theorem ceil_scale_le_twice {Q : ℝ} (hQ : 1 ≤ Q) : (⌈Q⌉₊ : ℝ) ≤ 2*Q := by
  have := Nat.ceil_lt_add_one (show 0 ≤ Q by linarith)
  linarith

/-- Uniform power bound at every index allowed by the growth budget. -/
theorem ceil_scale_pow {n i j : ℕ} (hn : 0 < n) (hL : 1000000 ≤ Real.log n)
    (hlog : Real.log (Real.log n) ≤ Real.sqrt (Real.log n) / 1000000)
    (hg : (growthFactor:ℝ)^i ≤ (Real.log n)^10) (hj : j ≤ 80000) : ⌈scale (Real.log n) i⌉₊ ^ j ≤ n := by
  let L := Real.log n
  let t := (100:ℝ)^i
  let Q := scale L i
  have hL' : 1000000 ≤ L := hL
  have hL1 : 1 ≤ L := by linarith only [hL']
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 100)
  have ht : t ≤ Real.sqrt L := Real.le_sqrt_of_sq_le <|
    (pow_le_pow_right₀ ht1 (by decide : 2 ≤ 20)).trans (index_bound hL0 hg)
  have hQ : 1 ≤ Q := (one_le_pow₀ hL1).trans (first_scale_le hL1 i)
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hR0 : 0 < (⌈Q⌉₊:ℝ) := hQ0.trans_le (Nat.le_ceil Q)
  have hQlog : Real.log Q = t * (10 * Real.log L) := by
    simp only [Q, scale, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, t]
  have hsmall : t * Real.log L ≤ L / 1000000 := by
    calc
      _ ≤ Real.sqrt L * (Real.sqrt L / 1000000) :=
        mul_le_mul ht hlog (Real.log_nonneg hL1) (Real.sqrt_nonneg _)
      _ = L / 1000000 := by rw [← mul_div_assoc, ← sq, Real.sq_sqrt hL0]
  have hlogR := Real.log_le_log hR0 (ceil_scale_le_twice hQ)
  rw [Real.log_mul (by norm_num) hQ0.ne', hQlog] at hlogR
  have hpow : (⌈Q⌉₊ : ℝ)^j ≤ n := by
    apply (Real.log_le_log_iff (pow_pos hR0 _) (by exact_mod_cast hn)).mp
    rw [Real.log_pow]
    calc
      (j:ℝ) * Real.log ↑⌈Q⌉₊ ≤ 80000 * Real.log ↑⌈Q⌉₊ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hj) (Real.log_nonneg (hQ.trans (Nat.le_ceil Q)))
      _ ≤ L := by linarith only [hlogR, hsmall, Real.log_two_lt_d9, hL']
  apply (Nat.cast_le (α := ℝ)).mp
  rwa [Nat.cast_pow]

/-- The next threshold uses `Q^100`, sandwiched between the 80th and 120th
powers of the rounded current scale. -/
theorem ceil_thresholds {Q : ℝ} (hQ : 100 ≤ Q) :
    (⌈Q⌉₊ : ℝ)^80 ≤ Q^100 ∧ Q^100 ≤ (⌈Q⌉₊ : ℝ)^120 := by
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ1
  have hR := Nat.le_ceil Q
  constructor
  · have htwo : (2:ℝ)^80 ≤ Q^20 := by
      calc
        _ = ((2:ℝ)^4)^20 := (pow_mul ..)
        _ ≤ Q^20 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) _
    calc
      _ ≤ (2*Q)^80 := pow_le_pow_left₀ (by positivity) (ceil_scale_le_twice hQ1) _
      _ = (2:ℝ)^80 * Q^80 := mul_pow ..
      _ ≤ Q^20 * Q^80 := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = Q^100 := (pow_add ..).symm
  · exact (pow_le_pow_left₀ hQ0 hR 100).trans (pow_le_pow_right₀ (hQ1.trans hR) (by decide))

/-- Choose the integer ceiling of the hundredth root. The spare powers of `R`
pay for both the ceiling loss and the factor 1000. -/
theorem exists_k {n R : ℕ} (hR : 100 ≤ R) (hp : R^40000 ≤ n) :
    ∃ k : ℕ, 10000 ≤ k ∧ n ≤ k^100 ∧ 1000*k^99*R^122 ≤ n := by
  let a := (n:ℝ)^((100:ℝ)⁻¹)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha : a^100 = n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide : (100:ℕ) ≠ 0)
  have hR' : (100:ℝ) ≤ R := by exact_mod_cast hR
  have hR1 : (1:ℝ) ≤ R := by linarith
  have hRa : (R:ℝ)^400 ≤ a := by
    apply le_of_pow_le_pow_left₀ (n := 100) (by decide) ha0
    rw [← pow_mul, ha]
    have hp' := (Nat.cast_le (α := ℝ)).mpr hp
    rw [Nat.cast_pow] at hp'
    exact hp'
  have hR2 : (10000:ℝ) ≤ (R:ℝ)^2 := by
    calc _ = (100:ℝ)^2 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) hR' _
  have ha' : (10000:ℝ) ≤ a :=
    (hR2.trans (pow_le_pow_right₀ hR1 (by decide : 2 ≤ 400))).trans hRa
  have hk := Nat.le_ceil a
  have hk' := ceil_scale_le_twice (show 1 ≤ a by linarith)
  refine ⟨⌈a⌉₊, by exact_mod_cast ha'.trans hk, ?_, ?_⟩
  · have := pow_le_pow_left₀ ha0 hk 100
    rw [ha] at this
    exact_mod_cast this
  · have hcoeff : 1000*(2:ℝ)^99*(R:ℝ)^122 ≤ a := by
      calc
        _ ≤ (R:ℝ)^2 * (R:ℝ)^99 * (R:ℝ)^122 := by gcongr <;> linarith
        _ = (R:ℝ)^223 := by rw [← pow_add, ← pow_add]
        _ ≤ (R:ℝ)^400 := pow_le_pow_right₀ hR1 (by decide)
        _ ≤ a := hRa
    have hmain : 1000*(⌈a⌉₊:ℝ)^99*(R:ℝ)^122 ≤ n := by
      calc
        _ ≤ 1000*(2*a)^99*(R:ℝ)^122 := by gcongr
        _ = (1000*(2:ℝ)^99*(R:ℝ)^122)*a^99 := by
          rw [mul_pow, ← mul_assoc 1000, mul_right_comm (1000*(2:ℝ)^99) (a^99)]
        _ ≤ a * a^99 := mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = n := by rw [← pow_succ', ha]
    exact_mod_cast hmain

end EG184.Region
