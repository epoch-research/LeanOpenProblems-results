import Submission.Proof.TrueRow21
import Submission.Proof.MertensLo10

/-! # The lower sieve volume for natural cutoffs -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Box21
open Finset Filter

/-- Apply the lower Mertens sandwich on `(4,w]` and restore the primes at most `4`. -/
theorem VolumeFrom10 : LowerVolume := by
  obtain ⟨C, _, hC⟩ := Mertens10.volume_sandwich
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hv : 0 < vol 4 := Finset.prod_pos fun p hp ↦
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp))
  refine ⟨Real.exp (-C / Real.log 4) * Real.log 4 * vol 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with w hw
  have h := (le_div_iff₀ h4).mp (hC (A := 4) (B := w) le_rfl (by exact_mod_cast hw)).1
  have hband : w.primesLE \ (4 : ℕ).primesLE = Mertens10.primeBand 4 w := by
    ext p
    by_cases hp : p.Prime <;> simp [Mertens10.primeBand, Nat.mem_primesLE, hp, and_comm]
  have hjoin := Finset.prod_sdiff (f := fun p : ℕ ↦ 1 - (p : ℝ)⁻¹) (Nat.primesLE_mono hw)
  rw [hband] at hjoin
  change (∏ p ∈ Mertens10.primeBand 4 w, (1 - (p : ℝ)⁻¹)) * vol 4 = vol w at hjoin
  calc
    _ ≤ ((∏ p ∈ Mertens10.primeBand 4 w, (1 - (p : ℝ)⁻¹)) * Real.log w) * vol 4 :=
      mul_le_mul_of_nonneg_right h hv.le
    _ = Real.log w * vol w := by rw [← hjoin]; ring

end Erdos970.Box21
