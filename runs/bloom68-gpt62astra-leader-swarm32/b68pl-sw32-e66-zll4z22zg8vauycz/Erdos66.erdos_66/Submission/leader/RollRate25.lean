import Submission.RollCore
import Submission.Weights11

/-! # Bernoulli rates for keys in the rolling model

A key is sampled at the central-binomial intensity of the left endpoint of its upper
quotient cell, compensated by the inverse density of the field graph. -/

namespace Erdos66.Roll.Model
open Erdos66.ArchWeights Filter Finset

/-- Compensated intensity, clipped to the unit interval on all keys, including unoccupied keys. -/
noncomputable def rate (M : Model) (i : Key) : ℝ :=
  min 1 ((M.den i.t : ℝ) * weight (i.hi * M.U i.t))

variable (M : Model)

theorem rate_nonneg (i : Key) : 0 ≤ M.rate i :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _))

theorem rate_le_one (i : Key) : M.rate i ≤ 1 := min_le_left ..

theorem rate_valid (i : Key) : 0 ≤ M.rate i ∧ M.rate i ≤ 1 :=
  ⟨M.rate_nonneg i, M.rate_le_one i⟩

theorem rate_le_den_weight (i : Key) : M.rate i ≤ (M.den i.t:ℝ) * weight (i.hi * M.U i.t) :=
  min_le_right ..

theorem rate_eq_of_le_one {i : Key} (h : (M.den i.t:ℝ)*weight (i.hi * M.U i.t) ≤ 1) :
    M.rate i = (M.den i.t:ℝ)*weight (i.hi * M.U i.t) := min_eq_right h

/-- Half-open macrocell containing `a`, wholly above the start of the epoch if `a` is. -/
theorem rate_anchor_bounds {t a : ℕ} (ha : M.N t ≤ a) :
    M.N t ≤ a / M.U t * M.U t ∧ a / M.U t * M.U t ≤ a ∧ a < a / M.U t * M.U t + M.U t := by
  have hk : M.L t ≤ a / M.U t := by
    rw [← M.N_div_U t]; exact Nat.div_le_div_right ha
  constructor
  · rw [N, Nat.mul_comm (M.U t)]
    exact Nat.mul_le_mul_right _ hk
  refine ⟨Nat.div_mul_le_self .., ?_⟩
  have h := Nat.mod_add_div a (M.U t)
  rw [Nat.mul_comm (M.U t)] at h
  have := Nat.mod_lt a (M.U_pos t)
  omega

/-- Squared inverse density is at most the active radix ratio. -/
theorem den_sq_mul_L_le_U (t : ℕ) : M.den t ^ 2 * M.L t ≤ M.U t := by
  rw [← M.U_mul_prod_rad (M.left_le t)]
  change (∏ c ∈ Ico (M.left t) t, M.p c)^2 * M.L t ≤ M.L t * _
  rw [mul_comm _ (M.L t), ← prod_pow]
  exact Nat.mul_le_mul_left _ (prod_le_prod' (fun c _ ↦
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (M.p c) (M.b_pos c)) 2))

/-- Uniform on all upper cells in the epoch, without any schedule restrictions or unclipping. -/
theorem den_weight_key_mul_L_le {t a n : ℕ} (ha : M.N t ≤ a) (hn : a ≤ n) :
    ((M.den t:ℝ)* weight (a/M.U t * M.U t)) * M.L t ≤ Real.sqrt (Real.log (n+1:ℝ)) := by
  let z := a/M.U t * M.U t
  have hz : M.N t ≤ z := (M.rate_anchor_bounds ha).1
  have hzn : z ≤ n := (Nat.div_mul_le_self ..).trans hn
  have hsq : (M.den t * M.L t)^2 ≤ z := calc
    _ = (M.den t ^ 2 * M.L t) * M.L t := by ring
    _ ≤ M.U t * M.L t := Nat.mul_le_mul_right _ (M.den_sq_mul_L_le_U t)
    _ ≤ _ := hz
  have hsq' : ((M.den t : ℝ) * M.L t)^2 ≤ (z:ℝ) := by exact_mod_cast hsq
  have hs := Real.le_sqrt_of_sq_le (y := (z:ℝ)+1) (by linarith : ((M.den t:ℝ)*M.L t)^2 ≤ z+1)
  have hlog : Real.sqrt (Real.log (z+1:ℝ)) ≤ Real.sqrt (Real.log (n+1:ℝ)) := by
    apply Real.sqrt_le_sqrt; apply Real.log_le_log (by positivity); exact_mod_cast Nat.succ_le_succ hzn
  change ((M.den t:ℝ) * weight z) * M.L t ≤ _
  calc
    _ = ((M.den t:ℝ)*M.L t)*weight z := by ring
    _ ≤ Real.sqrt (z+1:ℝ)*(Real.sqrt (Real.log (z+1:ℝ)) / Real.sqrt (z+1:ℝ)) :=
      mul_le_mul hs (weight_upper z) (weight_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.log (z+1:ℝ)) := by field_simp
    _ ≤ _ := hlog

theorem rate_key_le_sqrtLog_div_L {t a n : ℕ} (ha : M.N t ≤ a) (hn : a ≤ n) :
    M.rate (M.key t a) ≤ Real.sqrt (Real.log (n+1:ℝ)) / M.L t := by
  apply (M.rate_le_den_weight _).trans
  rw [le_div_iff₀ (show (0:ℝ)<M.L t by exact_mod_cast M.L_pos t)]
  exact M.den_weight_key_mul_L_le ha hn

/-- Pointwise criterion for exact, unclipped cell rates. -/
theorem rate_key_eq_den_weight {t a : ℕ} (ha : M.N t ≤ a) (hb : a < M.N (t+1))
    (hcap : Real.log (M.N (t+1):ℝ) ≤ (M.L t:ℝ)^2) :
    M.rate (M.key t a) = (M.den t:ℝ)*weight (a/M.U t * M.U t) := by
  apply M.rate_eq_of_le_one
  have h := M.den_weight_key_mul_L_le ha (le_refl a)
  have hlog : Real.log (a+1:ℝ) ≤ Real.log (M.N (t+1):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hb)
  have hs := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hlog.trans hcap⟩
  have hL : (0:ℝ) < M.L t := by exact_mod_cast M.L_pos t
  apply le_of_mul_le_mul_right (a := (M.L t:ℝ)) _ hL
  simpa [key] using h.trans hs

private theorem rate_four_pow_le_U (t : ℕ) : 4^t ≤ M.U t := by
  induction t with
  | zero => exact M.seed_pos
  | succ t ih => rw [pow_succ, M.U_succ]; exact Nat.mul_le_mul ih (M.rad_four_le t)

/-- The simple log-step and half-active-width consequences of the schedule imply the
unclipping criterion uniformly for every endpoint in every sufficiently late epoch. -/
theorem eventually_rate_capacity
    (hstep : ∀ᶠ t in atTop, Real.log (M.U (t+1):ℝ) ≤ 2*Real.log (M.U t:ℝ))
    (hhalf : ∀ᶠ t in atTop, t ≤ 2*M.left t + 1) :
    ∀ᶠ t in atTop, Real.log (M.N (t+1):ℝ) ≤ (M.L t:ℝ)^2 := by
  obtain ⟨t0,ht0⟩ := eventually_atTop.mp hstep
  let C := max 1 (Real.log (M.U t0:ℝ))
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left ..)
  have hbound : ∀ t ≥ t0, Real.log (M.U t:ℝ) ≤ 2^t * C := by
    apply Nat.le_induction
    · have h1 : (1:ℝ) ≤ 2^t0 := one_le_pow₀ (by norm_num)
      exact (le_max_right ..).trans (le_mul_of_one_le_left hC h1)
    · intro t ht ih
      rw [pow_succ]; linarith [ht0 t ht, ih]
  have h2 : Tendsto (fun t:ℕ ↦ (2:ℝ)^t) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hhalf, eventually_ge_atTop t0, h2.eventually_ge_atTop (16*C)] with t hhalf h0 hbig
  have hLbase : 2^t ≤ 2*M.L t := calc
    _ ≤ (2:ℕ)^(2*M.left t +1) := Nat.pow_le_pow_right (by decide) hhalf
    _ = 2*4^(M.left t) := by rw [pow_succ, pow_mul, Nat.mul_comm]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ (M.rate_four_pow_le_U _)
  have hL : (2:ℝ)^t ≤ 2*M.L t := by exact_mod_cast hLbase
  have hlarge : 8*C ≤ (M.L t:ℝ) := by linarith
  have hLU : Real.log (M.L (t+1):ℝ) ≤ Real.log (M.U (t+1):ℝ) :=
    Real.log_le_log (by exact_mod_cast M.L_pos (t+1)) (by exact_mod_cast M.L_le_U (t+1))
  have hN : Real.log (M.N (t+1):ℝ) ≤ 2*Real.log (M.U (t+1):ℝ) := by
    unfold N; rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (M.U_pos _).ne') (by exact_mod_cast (M.L_pos _).ne')]; linarith
  calc
    Real.log (M.N (t+1):ℝ) ≤ 2*Real.log (M.U (t+1):ℝ) := hN
    _ ≤ (8*C)*(M.L t:ℝ) := by nlinarith [ht0 t h0, hbound t h0, mul_le_mul_of_nonneg_right hL hC]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (M.L t) (α := ℝ))]

theorem eventually_rate_key_eq
    (hstep : ∀ᶠ t in atTop, Real.log (M.U (t+1):ℝ) ≤ 2*Real.log (M.U t:ℝ))
    (hhalf : ∀ᶠ t in atTop, t ≤ 2*M.left t + 1) :
    ∀ᶠ t in atTop, ∀ a, M.N t ≤ a → a < M.N (t+1) →
      M.rate (M.key t a) = (M.den t:ℝ)*weight (a/M.U t * M.U t) :=
  (M.eventually_rate_capacity hstep hhalf).mono fun _ ht _ ha hb ↦ M.rate_key_eq_den_weight ha hb ht

end Erdos66.Roll.Model
