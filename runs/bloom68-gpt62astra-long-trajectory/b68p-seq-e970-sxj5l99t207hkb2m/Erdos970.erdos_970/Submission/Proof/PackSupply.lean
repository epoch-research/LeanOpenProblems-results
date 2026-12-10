import Submission.Proof.BufferConclusion

/-! # Uniform supply at a constant fraction of the square-root cutoff

For a prime pool ending at `exp (log m / 2 - D)`, all losses from the
scheduled buffer are near rows. Their cost is at most `8 * (H - D) + nearError`
secondary units. The surviving `8 * D` term pays
both fixed errors once `D` is large. No cover is assumed.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Filter Real
noncomputable section

/-- Subtract the near rows from the actual buffered lower bound. This
also applies to a subpool of the fixed prefix, as there are no far rows. -/
theorem fixed_cut_supply {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ m : ℕ in atTop, ∀ P : Finset ℕ, P ⊆ Tail.primePrefix (log m) D → ∀ a : ℤ,
      (8 * D - rootLoss Schedule.j - Tail.nearError) * secondaryUnit m ≤
        ((liv P 1 a m).card : ℝ) := by
  have hlog : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [actual_buffer_lower, hlog.eventually_ge_atTop 64,
    (Schedule.tendsto_H.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop D,
    tendsto_natCast_atTop_atTop.eventually (Schedule.eventually_H_sq_le zero_lt_one)]
    with m hlower hL hDH hsq P hP a
  have hsize : Schedule.H m ^ 2 ≤ log m := by simpa only [one_mul, Schedule.L] using hsq
  have hfar : Tail.farPrimes P (log m) D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpP, hgt⟩ := mem_filter.mp hp
    exact (Tail.mem_prefix_iff.mp (hP hpP)).2.not_gt hgt
  have hsplit := Tail.split_loss (P := P) (fun _ hp => (Tail.mem_prefix_iff.mp (hP hp)).1)
    (log m) (Schedule.H m) D a m
  dsimp only at hsplit
  rw [hfar, sum_empty, add_zero] at hsplit
  have hnear := Tail.near_tail hL hsize hD hDH a
  have hbase := hlower a 0
  change _ ≤ ((liv (Tail.primePrefix (log m) (Schedule.H m)) 1 a m).card : ℝ) at hbase
  linarith only [hbase, rootIncome_nonneg m a 0, hsplit, hnear]

/-- Explicit coefficient at `d = ⌈exp D⌉₊`. Rounding the divisor up
can only lower the prime cutoff; the factor `1/4` comes from `log (x^2)`. -/
theorem pack_supply_param {D : ℝ} (hD : 1 ≤ D) : ∀ᶠ x : ℕ in atTop, ∀ a : ℤ,
    ((8 * D - rootLoss Schedule.j - Tail.nearError) / 4) * (x : ℝ) ^ 2 / (log x) ^ 2 ≤
      ((liv (Nat.primesLE (x / ⌈exp D⌉₊)) 1 a (x ^ 2)).card : ℝ) := by
  filter_upwards [(tendsto_pow_atTop (α := ℕ) (by decide : 2 ≠ 0)).eventually (fixed_cut_supply hD),
    eventually_gt_atTop (1 : ℕ)] with x h hx a
  have hx' : 1 < (x : ℝ) := Nat.one_lt_cast.mpr hx
  have hcut : Tail.cut (log (↑(x ^ 2) : ℝ)) D = (x : ℝ) / exp D := by
    rw [Tail.cut, Nat.cast_pow, log_pow, Nat.cast_ofNat, show 2 * log (x : ℝ) / 2 = log x by ring,
      exp_sub, exp_log (zero_lt_one.trans hx')]
  have hsub : Nat.primesLE (x / ⌈exp D⌉₊) ⊆ Tail.primePrefix (log (↑(x ^ 2) : ℝ)) D := by
    apply Nat.primesLE_mono (Nat.le_floor ?_)
    rw [hcut]
    exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left x.cast_nonneg (exp_pos D) (Nat.le_ceil _))
  calc
    _ = (8 * D - rootLoss Schedule.j - Tail.nearError) * secondaryUnit (↑(x ^ 2) : ℝ) := by
      simp only [secondaryUnit, Nat.cast_pow, log_pow, Nat.cast_ofNat]
      field_simp [(log_pos hx').ne']
      ring
    _ ≤ _ := h _ hsub a

/-- Uniformly in the integer shift, the constant-cutoff prefix has a
positive supply of order `x^2 / (log x)^2`. -/
theorem pack_supply : ∃ d : ℕ, 0 < d ∧ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℕ in atTop, ∀ a : ℤ, c * (x : ℝ) ^ 2 / (log (x : ℝ)) ^ 2 ≤
      ((liv (Nat.primesLE (x / d)) 1 a (x ^ 2)).card : ℝ) := by
  let D := max 1 ((rootLoss Schedule.j + Tail.nearError + 1) / 8)
  have hD : 1 ≤ D := le_max_left ..
  refine ⟨⌈exp D⌉₊, Nat.ceil_pos.mpr (exp_pos D), _, ?_, pack_supply_param hD⟩
  linarith only [show (rootLoss Schedule.j + Tail.nearError + 1) / 8 ≤ D from le_max_right ..]

end
end Erdos970.Research.Brun.Edge.Buffer
