import Submission.ABBAData

/-! # A shell with sufficiently few exceptional residues for the seed count -/

namespace Erdos66.ABBA

open Filter

private theorem eventually_geom_lt_one {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * q ^ n < 1 :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).const_mul A).eventually_lt_const (by simp)

/-- For a fixed exponential decay rate on the cube, a single exponent works for every
fixed prefactor `M` (the threshold in `P` can depend on `M`). -/
theorem seed_exponent_numeric (B : ℕ) (hB : 2 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ M : ℕ, ∀ᶠ P : ℕ in atTop,
      let L := Nat.log B P + 1
      ∀ C : ℕ, (C : ℝ) ≤ 2 * (B : ℝ) ^ L * Real.exp (-ε * L) →
        M ^ t * P * C ^ t < P ^ t := by
  let q := Real.exp (-ε)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)
  -- Choose t before M so that P's contribution of up to B^L is absorbed by q^(tL).
  obtain ⟨t, ht, hdec⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (eventually_geom_lt_one hq hq₁ (B : ℝ))).exists
  refine ⟨t, ht, fun M => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_geom_lt_one
    (mul_nonneg (Nat.cast_nonneg B) (pow_nonneg hq t)) hdec (((M : ℝ) * 2 * B) ^ t))
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (B ^ N)] with P hP hPN
  intro L C hC
  have hL : N ≤ L := (Nat.le_log_of_pow_le hB hPN).trans (Nat.le_succ _)
  have hP₀ : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hcover : (P : ℝ) ≤ (B : ℝ) ^ L := by exact_mod_cast (Nat.lt_pow_succ_log_self hB P).le
  have hslack : (B : ℝ) ^ L ≤ (B : ℝ) * P := by
    exact_mod_cast (calc
      B ^ L = B * B ^ Nat.log B P := pow_succ' B _
      _ ≤ B * P := Nat.mul_le_mul_left B (Nat.pow_log_le_self B (by omega)))
  have hC' : (C : ℝ) ≤ 2 * ((B : ℝ) * P) * q ^ L := calc
    _ ≤ 2 * (B : ℝ) ^ L * q ^ L := by
      simpa only [q, mul_comm (-ε) (L : ℝ), Real.exp_nat_mul] using hC
    _ ≤ _ := by gcongr
  have hfinal : (M : ℝ) ^ t * P * (C : ℝ) ^ t < (P : ℝ) ^ t := calc
    _ ≤ (M : ℝ) ^ t * (B : ℝ) ^ L * (2 * ((B : ℝ) * P) * q ^ L) ^ t := by gcongr
    _ = (((M : ℝ) * 2 * B) ^ t * ((B : ℝ) * q ^ t) ^ L) * (P : ℝ) ^ t := by
      simp only [mul_pow, pow_right_comm q L t]
      ring
    _ < _ := by simpa only [one_mul] using mul_lt_mul_of_pos_right (hN L hL) (pow_pos hP₀ t)
  exact_mod_cast hfinal

/-- At the canonical radix length, some shell has few enough exceptional residues for
the seed-count inequality. The exponent depends only on the base. -/
theorem exists_seed_exponent (B : ℕ) (hB : 2 ≤ B) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ M : ℕ, ∀ᶠ P : ℕ in atTop, ∀ [NeZero P],
      let L := Nat.log B P + 1
      ∀ hp : P ≤ B ^ L, ∃ μ : ℝ,
        let bad := Finset.univ.filter fun z : ZMod P =>
          (L : ℝ) / B < |radius (word B L P hB hp z) - μ|
        M ^ t * P * bad.card ^ t < P ^ t := by
  obtain ⟨ε, hε, hcube⟩ := shell_count B hB
  obtain ⟨t, ht, hnum⟩ := seed_exponent_numeric B hB ε hε
  refine ⟨t, ht, fun M => ?_⟩
  filter_upwards [hnum M] with P hP
  intro inst L hp
  obtain ⟨μ, hμ⟩ := hcube L
  refine ⟨μ, hP _ (le_trans ?_ hμ)⟩
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn (word B L P hB hp) ?_ (word_injective hB hp).injOn
  intro z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩

end Erdos66.ABBA
