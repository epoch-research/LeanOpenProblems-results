import Submission.EG.ReservoirBudget

/-! # Numerical room for spare arms

Take the integral port threshold `ceil(n^.52)`. Even the total number of
arms *incident* to a vertex (including up to six as a source) fits below
`n^.53`. The forbidden choices at one step fit strictly below `n^.56`.
-/
namespace EG.Arms
open Filter Real Reservoir
noncomputable section

abbrev portCap (n : ℕ) := (n : ℝ) ^ (53/100 : ℝ)

/-- Plug the stronger port bound directly into a `Reservoir.Good` load bound. -/
theorem portCap_le_loadCap (n : ℕ) : portCap n ≤ loadCap n := by
  cases n with
  | zero => norm_num [portCap, loadCap, zero_rpow]
  | succ n => exact rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 n) (by norm_num)

structure Capacity (n : ℕ) where
  cap : ℕ
  pos : 0 < cap
  small : (cap : ℝ) + 6 ≤ portCap n
  room : ((6*n / cap + cap + 6 : ℕ) : ℝ) < neighbors n

/-- Graph-independent, local-order cutoff. -/
theorem eventually_capacity : ∀ᶠ n : ℕ in atTop, Nonempty (Capacity n) := by
  have hr := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp : (0 : ℝ) < 1/100 := by norm_num
  filter_upwards [hr.eventually ((tendsto_rpow_atTop hp).eventually_ge_atTop 100)] with n hn
  let z := (n : ℝ)^(1/100 : ℝ)
  change 100 ≤ z at hn
  have h1 : 1 ≤ z := by linarith
  have pos (i : ℕ) : 0 < z^i := pow_pos (by linarith) _
  have one (i : ℕ) := one_le_pow₀ h1 (n := i)
  have mono {i j : ℕ} (hij : i ≤ j) : z^i ≤ z^j := pow_le_pow_right₀ h1 hij
  have pw (i : ℕ) : z^i = (n : ℝ)^(1/100*(i : ℝ) : ℝ) := (rpow_mul_natCast (Nat.cast_nonneg n) _ _).symm
  have nZ : (n : ℝ) = z^100 := by rw [pw]; norm_num
  have pZ : portCap n = z^53 := by rw [pw]; unfold portCap; norm_num
  have dZ : neighbors n = z^56 := by rw [pw]; unfold neighbors; norm_num
  let K := ⌈z^52⌉₊
  have lo : z^52 ≤ (K : ℝ) := Nat.le_ceil _
  have hi : (K : ℝ) ≤ 2*z^52 := by linarith only [Nat.ceil_lt_add_one (pos 52).le, one 52]
  have hK : (0 : ℝ) < K := (pos 52).trans_le lo
  have hfull : ((6*n / K : ℕ) : ℝ) ≤ 6*z^48 := calc
    _ ≤ ((6*n : ℕ) : ℝ) / K := Nat.cast_div_le
    _ ≤ _ := by
      apply (div_le_iff₀ hK).mpr
      push_cast; rw [nZ, show 100 = 48+52 by decide, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left lo (by positivity)
  have absorb : 100*z^52 ≤ z^53 := calc
    _ ≤ z*z^52 := mul_le_mul_of_nonneg_right hn (pos 52).le
    _ = _ := (mul_comm _ _).trans (pow_succ z 52).symm
  refine ⟨⟨K, Nat.cast_pos.mp hK, ?_, ?_⟩⟩
  · rw [pZ]; linarith only [absorb, hi, one 52]
  · rw [dZ]; push_cast
    linarith only [hfull, hi, mono (show 48 ≤ 52 by decide), one 52, absorb, mono (show 53 ≤ 56 by decide)]

end
end EG.Arms
