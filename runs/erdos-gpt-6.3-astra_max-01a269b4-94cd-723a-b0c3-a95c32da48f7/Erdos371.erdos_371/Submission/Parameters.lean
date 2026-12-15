import Submission.PadTrim

/-!
# Matching the cutoff and walk parameters

`2^k` is chosen between `v^24` and `2v^24`. This makes it large enough
to absorb the size of the sliding window and small enough for the residue
and prime-label estimates. The parameter `δ` can be arbitrarily small.
-/
noncomputable section
namespace ET.Pad
open Finset Real Filter

structure Ready (P Q : Finset ℕ) (u : ℕ → Finset ℕ → ℝ) (J k : ℕ) (B δ : ℝ) : Prop
    extends Trim P Q u J (2^k) B δ where
  prime : ∀ p ∈ P, Nat.Prime p
  mass_ge : 1 ≤ mass P
  label : ∀ p ∈ P, 2^k ≤ p
  k_pos : 0 < k
  B_pos : 0 < B
  window : ∀ j < J, 8 * 2^j ≤ 2^(2^k : ℕ)
  budget : 1000 * J * B ≤ δ * √(mass P)

lemma mass_shifts : Tendsto (fun v : ℝ ↦ mass (shifts v)) atTop atTop := by
  obtain ⟨C, -, h⟩ := mertens
  refine tendsto_atTop.mpr fun R ↦ ?_
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop (C+R)]
    with v hv hl
  have h1 : 2 ≤ exp (v^2) := by linarith only [add_one_le_exp (v^2), one_le_pow₀ (n := 2) hv]
  have hu := h (exp (v^2)) (exp (v^3)) h1 (exp_le_exp.mpr (pow_le_pow_right₀ hv (by decide)))
  rw [log_exp, log_exp, log_pow, log_pow, abs_le] at hu
  push_cast at hu
  unfold shifts
  linarith only [hu.1, hl]

lemma label_room : ∀ᶠ v : ℝ in atTop, 2*v^24 ≤ exp (v^2) := by
  have h := isLittleO_pow_exp_atTop (n := 24) |>.bound (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with v hv hv1
  have hvexp : exp v ≤ exp (v^2) := exp_le_exp.mpr (le_self_pow₀ hv1 (by decide))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ v^24),
    abs_of_pos (exp_pos _)] at hv
  linarith

lemma window_room {K : ℝ} (hK : 1 ≤ K) : ∀ᶠ v : ℝ in atTop,
    (slots v K : ℝ) + 3 ≤ v^24 ∧ (slots v K : ℝ) ≤ 6*K*v^12 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by decide : (12:ℕ) ≠ 0)).eventually_ge_atTop (4*K+5)] with v hv hl
  have hh : (slots v K : ℝ) < 4*K*v^12 + 2 := by
    rw [slots, Nat.cast_add_one]
    linarith only [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 4*K*v^12)]
  have h1 := one_le_pow₀ (n := 12) hv
  constructor
  · linarith only [hh, h1, mul_le_mul_of_nonneg_right hl (zero_le_one.trans h1)]
  · linarith only [hh, h1, mul_le_mul_of_nonneg_right hK (zero_le_one.trans h1)]

theorem parameters {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ v : ℝ in atTop,
    ∃ (Q : Finset ℕ) (u : ℕ → Finset ℕ → ℝ) (J k : ℕ) (B : ℝ), Ready (shifts v) Q u J k B δ := by
  obtain ⟨K,hK,htrim⟩ := trim_exists hδ
  filter_upwards [htrim, eventually_ge_atTop (100:ℝ), label_room, window_room hK,
    mass_shifts.eventually_ge_atTop 1,
    mass_shifts.eventually_ge_atTop ((6000*K^2/δ)^2)] with v ht hv hlabel hw hm hbig
  have hv1 : 1 ≤ v := by linarith
  have hv0 : 0 < v := by linarith
  obtain ⟨n,hn,hk⟩ := exists_nat_pow_near (one_le_pow₀ (n := 24) hv1) (by norm_num : (1:ℝ) < 2)
  have hhi : (((2:ℕ)^(n+1):ℕ):ℝ) ≤ 2*v^24 := by
    push_cast
    rw [pow_succ', mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]
    exact hn
  refine ⟨pool v, keep v K, slots v K, n+1, K/v^12, ht _ hhi, fun _ hp ↦ prime_of_mem hp, hm,
    ?_, Nat.succ_pos n, by positivity, ?_, ?_⟩
  · intro p hp
    have hpv := ((mem_primes (exp_pos _).le).mp hp).1.1
    exact Nat.cast_le.mp ((hhi.trans hlabel).trans hpv.le)
  · intro j hj
    have h : 3+j ≤ 2^(n+1) := by
      have hj' := Nat.cast_le (α := ℝ) |>.mpr hj.le
      have h' : (3:ℝ)+j ≤ 2^(n+1) := by linarith only [hw.1, hj', hk]
      exact_mod_cast h'
    convert! Nat.pow_le_pow_right (by decide : 0 < 2) h using 1
    rw [pow_add]; rfl
  · calc
      _ ≤ 1000*(6*K*v^12)*(K/v^12) := by have := hw.2; gcongr
      _ = 6000*K^2 := by field_simp; ring
      _ ≤ _ := (div_le_iff₀' hδ).mp (le_sqrt_of_sq_le hbig)

end ET.Pad
