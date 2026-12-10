import FormalConjecturesUtil
/-! # Consequence of the cardinality estimate for the extremal function -/

open Filter

namespace Erdos126

/-- Any uniform polynomial bound on cardinality in terms of the number of factors suffices. -/
theorem tendsto_of_card_poly {g : Finset ℕ → ℕ} {C d : ℕ}
    (hcard : ∀ A, A.card ≤ C * (g A + 1) ^ d)
    (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest {m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ g A} (f n)) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  have hbound (n : ℕ) : n ≤ C * (f n + 1) ^ d := by
    by_contra! h
    have hmem : f n + 1 ∈ {m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ g A} := by
      intro A hA
      by_contra! h'
      have hg : g A + 1 ≤ f n + 1 := by omega
      have := (hcard A).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hg d))
      omega
    have := (hf n).2 hmem
    omega
  refine tendsto_atTop.mpr fun b => ?_
  let M := |b| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let D := ((C : ℝ) + 1) * M ^ d
  have hD : 0 < D := by dsimp [D]; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (d : ℝ) zero_lt_one).def (inv_pos.mpr hD)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, hlog.eventually_ge_atTop 1]
    with n hs hl
  have hl' : 0 < Real.log n := by change 1 ≤ Real.log n at hl; linarith
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, abs_pow, abs_of_pos hl',
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at hs
  have hfinal : D * Real.log n ^ d ≤ (n : ℝ) := by
    rw [mul_comm D]
    exact (le_div_iff₀ hD).mp (by simpa only [div_eq_inv_mul] using hs)
  by_contra! h
  have hbad := (div_lt_iff₀ hl').mp h
  have hfm : (f n : ℝ) + 1 ≤ M * Real.log n := by
    dsimp [M]
    rw [add_mul, one_mul]
    have hle := mul_le_mul_of_nonneg_right (le_abs_self b) hl'.le
    change 1 ≤ Real.log n at hl
    linarith
  have hb : (n : ℝ) ≤ (C : ℝ) * ((f n : ℝ) + 1) ^ d := by exact_mod_cast hbound n
  have hfm' : ((f n : ℝ) + 1) ^ d ≤ (M * Real.log n) ^ d := by gcongr
  have hpow : 0 < M ^ d * Real.log n ^ d := by positivity
  have ht : (C : ℝ) * (M * Real.log n) ^ d < D * Real.log n ^ d := by
    dsimp [D]
    rw [mul_pow]
    linarith only [hpow]
  exact (not_lt_of_ge hfinal) (hb.trans_lt <| (mul_le_mul_of_nonneg_left hfm' (Nat.cast_nonneg C)).trans_lt ht)

end Erdos126
