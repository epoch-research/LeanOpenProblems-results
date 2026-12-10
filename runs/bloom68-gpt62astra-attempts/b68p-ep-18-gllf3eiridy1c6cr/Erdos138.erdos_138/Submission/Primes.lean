import Submission.Cofinal
import Mathlib.NumberTheory.Chebyshev

/-! # Distinct prime labels in a square interval -/

namespace VDW

open Filter Finset

/-- Chebyshev's lower bound at `t²` eventually pays both for `t` labels and
for the deletion of every natural number below `t`. -/
private theorem square_prime_count : ∀ᶠ t : ℕ in atTop, 2 * t ≤ (t^2).primesLE.card := by
  have hc : 0 < Real.log 2 / 8 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.bound hc)
  filter_upwards [eventually_ge_atTop 2, hlog] with t ht htlog
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hs : (2 : ℝ) ≤ (t : ℝ)^2 := by
    exact_mod_cast ht.trans (Nat.le_pow (by decide : 0 < 2))
  have hlogt : Real.log t ≤ (Real.log 2 / 8) * t := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht₁)] using htlog
  have hlogsucc : Real.log ((t : ℝ)^2 + 1) ≤ 2 * Real.log ((t : ℝ)^2) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    nlinarith [sq_nonneg ((t : ℝ)^2 - 2)]
  rw [Nat.primesLE_card_eq_primeCounting]
  have hpi := Chebyshev.pi_ge (t^2)
  push_cast at hpi
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  refine le_trans ?_ hpi
  rw [le_div_iff₀ (Real.log_pos (by linarith : 1 < (t : ℝ)^2))]
  suffices (2 * (t : ℝ) + 2) * Real.log ((t : ℝ)^2) ≤ (t : ℝ)^2 * Real.log 2 by linarith
  simp only [Real.log_pow, Nat.cast_ofNat]
  calc
    _ ≤ (4 * (t : ℝ)) * (2 * (Real.log 2 / 8 * t)) := by gcongr; linarith
    _ = _ := by ring

private def primeBand (t : ℕ) : Finset ℕ := (t^2).primesLE \ range t

private theorem mem_primeBand {t p : ℕ} :
    p ∈ primeBand t ↔ p.Prime ∧ t ≤ p ∧ p ≤ t^2 := by
  rw [primeBand, Finset.mem_sdiff, Nat.mem_primesLE, mem_range, not_lt]
  tauto

private theorem primeBand_large : ∀ᶠ t : ℕ in atTop, t ≤ (primeBand t).card := by
  filter_upwards [square_prime_count] with t ht
  have h : (t^2).primesLE.card ≤ (primeBand t).card + t := by
    simpa only [primeBand, card_range] using
      card_le_card_sdiff_add_card (s := (t^2).primesLE) (t := range t)
  omega

/-- Eventually each label type of size at most `Wd n` embeds into the primes
from `2^(n^32)` to its square. -/
theorem label_primes : PrimeGoal := by
  unfold PrimeGoal
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℕ)^(n^32)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp
      (tendsto_pow_atTop (by decide : 32 ≠ 0))
  filter_upwards [eventually_ge_atTop 1, hlim.eventually primeBand_large] with n hn hcard
  intro Z _ hZ
  let t : ℕ := 2^(n^32)
  have hsize : Wd n ≤ t := Nat.pow_le_pow_right (by decide)
    (pow_le_pow_right₀ hn (by decide : 21 ≤ 32))
  have hcardZ : Fintype.card Z ≤ Fintype.card (primeBand t) := by
    simpa only [Fintype.card_coe] using (hZ.trans hsize).trans hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcardZ
  refine ⟨fun z ↦ (e z : ℕ), Subtype.val_injective.comp e.injective, ?_⟩
  intro z
  obtain ⟨hp, hlo, hhi⟩ := mem_primeBand.mp (e z).property
  exact ⟨hp, hlo, by simpa only [t, ← pow_mul, Nat.mul_comm (n^32) 2] using hhi⟩

end VDW
