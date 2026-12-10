import Submission.BadMass

/-! # The rare estimate uniformly on a block of representative targets -/
noncomputable section
namespace Erdos66.Assembly.Design
open Filter Topology NearMean Schedule
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

/-- Halving a mature target crosses at most one stage boundary. -/
lemma eventually_half_block : ∀ᶠ n : ℕ in atTop,
    W.S.occ 32 (n/2) ≤ W.S.occ 32 n ∧ W.S.occ 32 n ≤ W.S.occ 32 (n/2)+1 := by
  filter_upwards [eventually_tail_cut W.S (lag := 32) (by decide)] with n h
  refine ⟨W.S.occ_mono 32 (Nat.div_le_self ..),?_⟩
  have hu := (W.S.occ_eq_iff'.mp (rfl : W.S.occ 32 (n/2) = _)).2
  change 2 * W.S.B (W.S.occ 32 n + 32 - 1) ≤ n at h
  by_contra! he
  have := W.S.B_strict.monotone (show W.S.occ 32 (n/2)+32+1 ≤ W.S.occ 32 n+32-1 by omega)
  omega

/-- `log n` is uniformly at most twice the block log, with the *whole*
34-stage lookahead allowed for the target. -/
lemma eventually_rare_log_le : ∀ᶠ j in atTop, ∀ n : ℕ, n ≤ W.S.B (j+34) → Real.log n ≤ 2*W.S.L j := by
  filter_upwards [W.S.W.divergent.eventually_ge_atTop (32*34)] with j ht n hn
  rcases n.eq_zero_or_pos with rfl|hn'
  · simp only [Nat.cast_zero,Real.log_zero]; linarith [W.S.L_pos j]
  have hk : (32*34:ℝ) ≤ W.S.k j := by exact_mod_cast ht
  have hk' : 0 < (W.S.k j:ℝ) := by exact_mod_cast W.S.W.positive j
  have hhalf : 16*(34:ℝ)/(W.S.k j:ℝ) ≤ 1/2 := (div_le_iff₀ hk').2 (by linarith only [hk])
  have h := (W.S.lag_gap_upper j 34 n (by decide) (by change 32*34 ≤ W.S.k j at ht; omega) hn' hn).trans
    (mul_le_mul_of_nonneg_right hhalf (Real.log_natCast_nonneg n))
  rw [Real.log_div (by exact_mod_cast hn'.ne') (by exact_mod_cast (W.S.B_pos _).ne')] at h
  change Real.log n - W.S.L j ≤ _ at h; linarith only [h]

variable (hE : ∀ k, pay rareNeed k ≤ E k) (hr : ∀ k, pay rareNeed k ≤ r k)
include hE hr in
/-- Representative-ready estimate. `D` can vary with the representative. The
stage controlling its window width can be as late as `j+34`. -/
theorem scaled_rareMass_small (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop, ∀ n : ℕ,
    j ≤ W.S.occ 32 n → n ≤ W.S.B (j+34) → ∀ D : ℕ, D ≤ 32*4^(W.S.W.m (j+34)+4) →
      Real.exp ((2*D+1:ℕ):ℝ)*W.rareMass n ≤ η*W.S.L j := by
  have hk := (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop.comp W.S.W.divergent)).const_div_atTop 2
  have hD := (W.S.tendsto_occ 32).eventually W.eventually_degree_covered
  filter_upwards [W.eventually_above_rareBlock ((W.scaled_rareMass_le hE hr).and hD),
    W.eventually_rare_log_le,hk.eventually_lt_const hη] with j h hl he n hj hn D hd
  let J := W.S.occ 32 n
  obtain ⟨hb,hc⟩ := h n hj
  have ht : (W.S.k j:ℝ)+1 ≤ (W.S.k J:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (W.S.W.mono hj)
  calc _ ≤ Real.log n/((W.S.k J:ℝ)+1) := hb D (hd.trans (hc _ (Nat.add_le_add_right hj 34)))
       _ ≤ 2*W.S.L j/((W.S.k j:ℝ)+1) := by gcongr; exact hl n hn
       _ = 2/((W.S.k j:ℝ)+1)*W.S.L j := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right he.le (W.S.L_pos _).le

include hE hr in
/-- One cutoff simultaneously for all representatives of a half-target block,
in the literal `exp(colors)-1` normalization. -/
theorem rareMass_half_block_small (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop, ∀ n : ℕ,
    W.S.occ 32 (n/2)=j → ∀ D : ℕ, D ≤ 32*4^(W.S.W.m (j+34)+4) →
      (Real.exp ((2*D+1:ℕ):ℝ)-1)*W.rareMass n ≤ η*W.S.L j := by
  filter_upwards [W.scaled_rareMass_small hE hr η hη,W.eventually_above_rareBlock W.eventually_half_block]
    with j h hhalf n e D hd
  have hj : j ≤ W.S.occ 32 n := e ▸ W.S.occ_mono 32 (Nat.div_le_self ..)
  have hJ := (hhalf n hj).2; rw [e] at hJ
  have hu := (W.S.occ_eq_iff'.mp (rfl : W.S.occ 32 n = _)).2
  have hn := hu.le.trans (W.S.B_strict.monotone (show W.S.occ 32 n+32+1 ≤ j+34 by omega))
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (W.rareMass_nonneg n)).trans (h n hj hn D hd)

end Erdos66.Assembly.Design
