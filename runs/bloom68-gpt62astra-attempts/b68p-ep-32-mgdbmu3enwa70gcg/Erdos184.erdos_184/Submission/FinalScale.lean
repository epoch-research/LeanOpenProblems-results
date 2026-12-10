import Submission.LocalDefs
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! A common integer scale for the degree, edge-count, and cut estimates. -/

open Filter

namespace Weighted184

/-- For all sufficiently large orders, the floor of the hundredth root absorbs
both logarithmic losses and the fixed coefficient in the edge-count bound. -/
theorem final_scale (C : ℕ) : ∃ B : ℕ, ∀ b : ℕ, B ≤ b → ∃ k : ℕ,
    16 ≤ k ∧ k^100 ≤ b ∧ b ≤ 2*k^100 ∧
    (∀ d : ℕ, (b:ℝ) ≤ (d:ℝ)*Real.log ((b:ℝ)+2)^(2:ℝ) → k^99 ≤ d) ∧
    (∀ m : ℕ, (m:ℝ) ≤ (C:ℝ)*(b:ℝ)^((1:ℝ)+1/20) → m ≤ k^110) ∧
    32 * k^80 * Nat.log 2 b ≤ k^88 := by
  have hlog : ∀ᶠ n : ℕ in atTop, (101 * Real.log n)^2 ≤ (n : ℝ) := by
    have h := ((isLittleO_log_rpow_rpow_atTop 2 (s := 1) zero_lt_one).const_mul_left
      ((101 : ℝ)^2)).eventuallyLE
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
    simpa only [Real.rpow_one, Real.rpow_two, ← mul_pow, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlog
  refine ⟨(3200 + N + C)^100, ?_⟩
  intro b hb
  let k := Nat.nthRoot 100 b
  have hk : 3200 + N + C ≤ k := (Nat.le_nthRoot_iff (by decide)).mpr hb
  have hkpos : 0 < k := by omega
  have hlo : k^100 ≤ b := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hsucc : b ≤ (k+1)^100 := (Nat.lt_pow_nthRoot_add_one (by decide) b).le
  -- For k ≥ 200, the ratio of successive roots is at most 201/200.
  have hhi : b ≤ 2*k^100 := by
    apply Nat.le_of_mul_le_mul_left (c := 200^100) _ (by decide)
    calc
      200^100 * b ≤ (200 * (k+1))^100 := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hsucc
      _ ≤ (201*k)^100 := Nat.pow_le_pow_left (by omega) _
      _ = 201^100 * k^100 := mul_pow ..
      _ ≤ (2*200^100) * k^100 := Nat.mul_le_mul_right _ (by decide)
      _ = 200^100 * (2*k^100) := by rw [mul_comm 2 (200^100), mul_assoc]
  have hb2 : (b:ℝ) + 2 ≤ (k:ℝ)^101 := by
    exact_mod_cast (calc
      b + 2 ≤ 4*k^100 := by have := Nat.one_le_pow 100 k hkpos; omega
      _ ≤ k*k^100 := Nat.mul_le_mul_right _ (by omega)
      _ = k^101 := (pow_succ' ..).symm)
  refine ⟨k, by omega, hlo, hhi, ?_, ?_, ?_⟩
  · intro d hd
    have hl : Real.log ((b:ℝ)+2) ≤ 101 * Real.log k := calc
      _ ≤ Real.log ((k:ℝ)^101) :=
        Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg b) (by norm_num)) hb2
      _ = _ := by simp only [Real.log_pow, Nat.cast_ofNat]
    have hl2 : Real.log ((b:ℝ)+2)^(2:ℝ) ≤ k := calc
      _ = Real.log ((b:ℝ)+2)^2 := Real.rpow_two _
      _ ≤ (101 * Real.log k)^2 := pow_le_pow_left₀ (logarg_pos b).le hl 2
      _ ≤ _ := hN k (by omega)
    have hdk : (k:ℝ)^99 * k ≤ (d:ℝ)*k := calc
      _ = (k:ℝ)^100 := (pow_succ ..).symm
      _ ≤ b := by exact_mod_cast hlo
      _ ≤ (d:ℝ)*Real.log ((b:ℝ)+2)^(2:ℝ) := hd
      _ ≤ _ := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg d)
    exact_mod_cast (mul_le_mul_iff_left₀ (show 0 < (k:ℝ) by exact_mod_cast hkpos)).mp hdk
  · intro m hm
    have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from hkpos)
    have hpow : (b:ℝ)^((1:ℝ)+1/20) ≤ (k:ℝ)^109 := calc
      _ ≤ ((k:ℝ)^101)^((1:ℝ)+1/20) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith only [hb2]) (by norm_num)
      _ = (k:ℝ)^((101:ℝ)*((1:ℝ)+1/20)) := (Real.rpow_natCast_mul (Nat.cast_nonneg k) 101 _).symm
      _ ≤ (k:ℝ)^(109:ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
      _ = _ := Real.rpow_ofNat _ _
    have hC : (C:ℝ) ≤ k := by exact_mod_cast (show C ≤ k by omega)
    exact_mod_cast (calc
      (m:ℝ) ≤ (C:ℝ)*(b:ℝ)^((1:ℝ)+1/20) := hm
      _ ≤ (k:ℝ)*(k:ℝ)^109 := mul_le_mul hC hpow (Real.rpow_nonneg (Nat.cast_nonneg b) _) (Nat.cast_nonneg k)
      _ = (k:ℝ)^110 := (pow_succ' ..).symm)
  · have hb' : b ≤ 2^(k*100) := calc
      b ≤ (k+1)^100 := hsucc
      _ ≤ (2^k)^100 := Nat.pow_le_pow_left k.lt_two_pow_self _
      _ = _ := (pow_mul ..).symm
    have hl : Nat.log 2 b ≤ k*100 := (Nat.log_mono_right hb').trans_eq (Nat.log_pow (by decide) _)
    calc
      32 * k^80 * Nat.log 2 b ≤ 32 * k^80 * (k*100) := Nat.mul_le_mul_left _ hl
      _ = 3200*k^81 := by ring
      _ ≤ k*k^81 := Nat.mul_le_mul_right _ (by omega)
      _ = k^82 := (pow_succ' ..).symm
      _ ≤ k^88 := Nat.pow_le_pow_right hkpos (by decide)

end Weighted184
