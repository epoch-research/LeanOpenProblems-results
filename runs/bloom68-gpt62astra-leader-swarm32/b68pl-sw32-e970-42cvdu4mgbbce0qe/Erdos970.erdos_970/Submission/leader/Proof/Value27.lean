import Submission.Proof.Hyper27

/-! # Logarithmic upper bound for the ordered harmonic value. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Hyper27
open Finset Real

theorem value_log (f : AF) (K : ℝ) (hK : 1 ≤ K) (hf : ∀ n, |f n| ≤ 1)
    (hs : ∀ n, |S f n| ≤ K) : |value f| ≤ 3 + log K := by
  let N := ⌊K⌋₊
  have hN : 0<N := Nat.floor_pos.mpr hK
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNK : (N:ℝ) ≤ K := Nat.floor_le (zero_le_one.trans hK)
  have hK0 := zero_le_one.trans hK
  have he := value_error f hK0 hs N
  have htail : 2*K/((N:ℝ)+1) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [Nat.lt_floor_add_one K])
  have hV : |V f N| ≤ harm N - 1 := by
    dsimp [V, harm]; rw [add_sub_cancel_left]
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro i hi; rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i)]
    simpa only [one_div] using div_le_div_of_nonneg_right (hf i) (Nat.cast_nonneg (α:=ℝ) i)
  have hh := harm_upper N
  have hl := Real.log_le_log hN0 hNK
  have ht := abs_add_le (value f-V f N) (V f N)
  rw [sub_add_cancel] at ht
  linarith only [ht, he, htail, hV, hh, hl]

end Erdos970.Hyper27
