import FormalConjecturesUtil

/-!
# Identifying the exponent and coefficient of a power law

After division by `n^(3/2)`, an exponent below `3/2` would give limit zero,
contradicting the peaks at `25 * 4^j`. An exponent above `3/2` would give
divergence to `+∞`, contradicting the rough bound. Only once a finite limit
is known do we use the sharp real limsup to identify it.
-/

namespace Trident
open Filter Asymptotics
open scoped Topology

variable {f : ℕ → ℝ} {c α : ℝ}
  (hc : 0 < c)
  (hpow : f ~[atTop] fun n ↦ c * (n : ℝ) ^ α)
  (hrough : ∃ M : ℝ, ∀ n : ℕ, f n ≤ M * (n : ℝ) ^ (3 / 2 : ℝ))
  (hpeak : ∀ j : ℕ, 0 < j → 5 * (1 - (1 / 2 : ℝ) ^ j) ≤
    2 * f (25 * 4 ^ j) / ((25 * 4 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ))
  (hsharp : limsup (fun n : ℕ ↦ 2 * f n / (n : ℝ) ^ (3 / 2 : ℝ)) atTop ≤ 5)

include hpow in
private theorem normalized_equivalent :
    (fun n : ℕ ↦ 2 * f n / (n : ℝ) ^ (3 / 2 : ℝ)) ~[atTop]
      fun n ↦ 2 * c * (n : ℝ) ^ (α - 3 / 2) := by
  have htwo := IsEquivalent.refl (l := atTop) (u := fun _ : ℕ ↦ (2 : ℝ))
  have hden := IsEquivalent.refl (l := atTop) (u := fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ))
  refine ((htwo.mul hpow).div hden).congr_right ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change 2 * (c * (n : ℝ) ^ α) / (n : ℝ) ^ (3 / 2 : ℝ) = _
  rw [Real.rpow_sub (Nat.cast_pos.mpr hn)]
  ring

include hpeak in
private theorem five_le_of_limit {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ 2 * f n / (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 L)) : 5 ≤ L := by
  have hseq : Tendsto (fun j : ℕ ↦ (25 : ℕ) * 4 ^ j) atTop atTop :=
    Tendsto.const_mul_atTop' (by decide) (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hlow : Tendsto (fun j : ℕ ↦ 5 * (1 - (1 / 2 : ℝ) ^ j)) atTop (𝓝 5) := by
    simpa using (hg.const_sub 1).const_mul 5
  exact le_of_tendsto_of_tendsto hlow (hL.comp hseq) ((eventually_gt_atTop 0).mono hpeak)

include hc hpow hrough hpeak in
/-- The peaks and the rough upper bound force the exponent, even without a sharp limsup. -/
theorem power_lock_exponent : α = 3 / 2 := by
  have he := normalized_equivalent hpow
  rcases lt_trichotomy α (3 / 2) with h | h | h
  · have hz : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 3 / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
    have hbad := five_le_of_limit hpeak (he.symm.tendsto_nhds (hz.const_mul (2 * c)))
    norm_num at hbad
  · exact h
  · obtain ⟨M, hM⟩ := hrough
    have htop := he.symm.tendsto_atTop (Tendsto.const_mul_atTop (mul_pos two_pos hc)
      ((tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop))
    obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop (0 : ℕ)).and (htop.eventually_gt_atTop (2 * M))).exists
    apply (hlt.not_ge ?_).elim
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).mpr
    linarith only [hM n]

include hc hpow hrough hpeak hsharp

/-- Both power-law parameters are uniquely determined, and the normalized sequence converges. -/
theorem power_lock_exact : α = 3 / 2 ∧ c = 5 / 2 ∧
    Tendsto (fun n : ℕ ↦ 2 * f n / (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 5) := by
  have hα := power_lock_exponent hc hpow hrough hpeak
  have he := normalized_equivalent hpow
  simp only [hα, sub_self, Real.rpow_zero, mul_one] at he
  have hlim := he.tendsto_const
  have hval : 2 * c = 5 := le_antisymm (hlim.limsup_eq.ge.trans hsharp) (five_le_of_limit hpeak hlim)
  exact ⟨hα, by linarith only [hval], hval ▸ hlim⟩

/-- A positive power-law asymptotic, the rough bound, the peak subsequence and the sharp
limsup force the full normalized limit to be five. -/
theorem power_lock : Tendsto (fun n : ℕ ↦ 2 * f n / (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 5) :=
  (power_lock_exact hc hpow hrough hpeak hsharp).2.2

end Trident
