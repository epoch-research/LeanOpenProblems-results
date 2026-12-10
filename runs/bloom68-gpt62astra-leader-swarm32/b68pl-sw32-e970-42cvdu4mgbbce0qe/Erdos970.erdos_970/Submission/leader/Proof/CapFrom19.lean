import Submission.Proof.TrueRow21
import Submission.Proof.TinyRows19

/-! # The physical signed sieve-row cap from TinyRows19 -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Box21
open Finset TinyRows19

/-- Absolute cap for the physical common-class row, with no upper bound on `X/q`. -/
theorem CapFrom19 : DyadicCap 4096 := by
  intro k W X q A hq hav hlo hW
  have hcut : 2 ^ (k/256) ≤ W :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self k 256)).trans hW
  have hcop : ∀ p ∈ W.primesLE, (q:ℤ).natAbs.Coprime p := fun p hp ↦
    ((Nat.prime_of_mem_primesLE hp).coprime_iff_not_dvd.mpr (hav p hp)).symm
  have hrow : (sifted A X W).filter (fun x ↦ (q:ℤ) ∣ x) = apRow A 0 X q W (fun _ ↦ 0) := by
    ext x
    simp [sifted, apRow, Int.modEq_zero_iff_dvd, and_assoc, and_left_comm, and_comm]
  obtain ⟨a, H, hround, hc⟩ := apRow_param A 0 X q W (fun _ ↦ 0) hq
  obtain ⟨c, hslots⟩ := affineSlots_eq W 0 q (fun _ ↦ 0) hcop
  rw [delta, hrow, hc, hslots a H, mul_div_right_comm]
  exact row_error_of_cutoffs k W H W a c _ hlo (by linarith [(abs_le.mp hround).2]) hcut hcut

end Erdos970.Box21
