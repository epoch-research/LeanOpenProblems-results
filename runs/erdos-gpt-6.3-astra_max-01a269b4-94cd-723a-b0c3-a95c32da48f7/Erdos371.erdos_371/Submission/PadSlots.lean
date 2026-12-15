import Submission.PadBands

/-! The range and conditional mass of the dyadic slots for retained divisors. -/
noncomputable section
namespace ET.SL
open Finset Real Pad

lemma keep_bounds {v K : ℝ} {x : ℕ} {S : Finset ℕ} (hu : keep v K x S ≠ 0) :
    size S ≤ K*v^12 ∧ crowd (pool v) x S ≤ K/v^12 := by
  unfold keep at hu
  split at hu
  · rename_i h
    exact ⟨h.1, h.2.1⟩
  · exact (hu rfl).elim

/-- A slot is an interval of length `log 2` on the logarithmic scale. -/
lemma slot_log {p : ℕ} {S : Finset ℕ} (hp : 0 < p) (hS : Safe S) :
    (slot p S : ℝ) * log 2 ≤ log p + size S ∧
    log p + size S < ((slot p S : ℝ) + 1) * log 2 := by
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hS₀ : 0 < (period S : ℝ) := Nat.cast_pos.mpr hS.pos
  rw [size, ← log_mul hp₀.ne' hS₀.ne', ← log_pow, ← Nat.cast_add_one, ← log_pow]
  constructor
  · apply log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.mul_pos hp hS.pos).ne'
  · apply log_lt_log (mul_pos hp₀ hS₀)
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p * period S)

lemma close_of_slot_eq {p : ℕ} {S T : Finset ℕ} (hp : 0 < p) (hS : Safe S) (hT : Safe T)
    (he : slot p S = slot p T) : close (size S - size T) = 1 := by
  have hs := slot_log hp hS
  rw [he] at hs
  have ht := slot_log hp hT
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold close
  apply if_pos
  rw [abs_le]
  constructor <;> linarith only [hs.1, hs.2, ht.1, ht.2, h₂]

end ET.SL

namespace ET.Pad
open Finset Real

theorem keep_slots {v K : ℝ} (hv : 100 ≤ v) (hK : 1 ≤ K) (p : ℕ) (hp : p ∈ shifts v)
    (x : ℕ) (S : Finset ℕ) (hS : S ∈ (pool v).powerset) (hu : keep v K x S ≠ 0) :
    slot p S < slots v K := by
  have hp₀ := (prime_of_mem hp).pos
  have hp' : log p ≤ K * v^12 := by
    calc
      _ ≤ v^3 := (log_le_iff_le_exp (Nat.cast_pos.mpr hp₀)).mpr
        ((mem_primes (exp_pos _).le).mp hp).1.2
      _ ≤ v^12 := pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 12)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hK
  have hlog := (SL.slot_log hp₀ ((pool_safe hv).sub (mem_powerset.mp hS))).1
  have h₂ : 1/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb : (slot p S : ℝ) ≤ 4 * K * v^12 := by
    linarith only [hp', (SL.keep_bounds hu).1, hlog,
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (slot p S))]
  exact Nat.lt_succ_of_le (Nat.cast_le.mp (hb.trans (Nat.le_ceil _)))

theorem keep_thin {v K : ℝ} (hv : 100 ≤ v) (hK : 1 ≤ K) (p : ℕ) (hp : p ∈ shifts v)
    (x j : ℕ) :
    (∑ S ∈ (pool v).powerset with slot p S = j, post (pool v) x S * keep v K x S) ≤ K/v^12 := by
  by_cases h : ∀ S ∈ (pool v).powerset, slot p S = j → keep v K x S = 0
  · have hpos : 0 ≤ K/v^12 := div_nonneg (zero_le_one.trans hK) (by positivity)
    refine (sum_eq_zero fun S hS ↦ ?_).le.trans hpos
    rw [h S (mem_filter.mp hS).1 (mem_filter.mp hS).2, mul_zero]
  -- A single retained representative controls all the mass in its slot.
  push Not at h
  obtain ⟨S, hS, hs, hu⟩ := h
  refine le_trans ?_ (SL.keep_bounds hu).2
  rw [sum_filter, crowd]
  refine sum_le_sum fun T hT ↦ ?_
  by_cases ht : slot p T = j
  · have hc := SL.close_of_slot_eq (prime_of_mem hp).pos
      ((pool_safe hv).sub (mem_powerset.mp hS)) ((pool_safe hv).sub (mem_powerset.mp hT))
      (hs.trans ht.symm)
    rw [if_pos ht, hc]
    exact mul_le_mul_of_nonneg_left (by unfold keep; split <;> simp) (post_nonneg ..)
  rw [if_neg ht]
  exact mul_nonneg (post_nonneg ..) (by unfold close; split <;> simp)

end ET.Pad
