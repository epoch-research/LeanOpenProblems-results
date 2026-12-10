import Submission.Proof.BrunDefs

/-! # Uniform Brun block bounds

Chebyshev's prime-counting estimate bounds the sum of prime reciprocals on each
of the dyads making up a block. This gives an absolute bound on the ratio of the
augmented product to the sieving volume, independently of the block index.
-/

namespace Erdos970.Research.Brun

open Finset

private theorem primeCounting_mul_log_le {T : ℕ} (hT : 1 < (T : ℝ)) :
    (T.primeCounting : ℝ) * Real.log T ≤ 6 * T := by
  have hfour : Real.log 4 ≤ 2 := by
    rw [Real.log_four_eq]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsqrt : 0 < Real.log (Real.sqrt T) := by
    rw [Real.log_sqrt (Nat.cast_nonneg T)]
    exact div_pos (Real.log_pos hT) (by norm_num)
  have h := mul_le_mul_of_nonneg_right (Chebyshev.pi_le_log4_mul_div hT) hsqrt.le
  rw [Nat.floor_natCast, add_mul, div_mul_cancel₀ _ hsqrt.ne'] at h
  have hhalf : (T.primeCounting : ℝ) * Real.log (Real.sqrt T) ≤ 3 * T := calc
    _ ≤ _ := h
    _ ≤ 2 * T + Real.sqrt T * Real.sqrt T :=
      add_le_add (mul_le_mul_of_nonneg_right hfour (Nat.cast_nonneg T))
        (mul_le_mul_of_nonneg_left (Real.log_le_self (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg T)]; ring
  rw [Real.log_sqrt (Nat.cast_nonneg T)] at hhalf
  linarith only [hhalf]

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

/-- The reciprocal mass of a single dyad above `2 ^ u`. -/
private theorem dyad_sum_inv_le {P : Finset ℕ} {u t : ℕ} (hu : 0 < u) (hut : u ≤ t)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 ^ t < p ∧ p ≤ 2 ^ (t + 1)) :
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 24 / (u : ℝ) := by
  let T : ℕ := 2 ^ (t + 1)
  have hcard : P.card ≤ T.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card fun p hp => Nat.mem_primesLE.mpr ⟨(hP p hp).2.2, (hP p hp).1⟩
  have hT : (T : ℝ) = (2 : ℝ) ^ (t + 1) := by simp [T]
  have hcount := primeCounting_mul_log_le (T := T) (by
    rw [hT]; exact one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero t))
  rw [hT, Real.log_pow, Nat.cast_add_one, pow_succ] at hcount
  have hx : 0 < (2 : ℝ) ^ t := by positivity
  have hlog : 0 < ((t : ℝ) + 1) * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have hutR : (u : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hut
  calc
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ _p ∈ P, ((2 : ℝ) ^ t)⁻¹ := sum_le_sum fun p hp =>
      inv_anti₀ hx (by exact_mod_cast (hP p hp).2.1.le)
    _ = (P.card : ℝ) / (2 : ℝ) ^ t := by rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ (T.primeCounting : ℝ) / (2 : ℝ) ^ t :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) hx.le
    _ ≤ 12 / (((t : ℝ) + 1) * Real.log 2) := (div_le_div_iff₀ hx hlog).mpr (by
      linarith only [hcount])
    _ ≤ 24 / (u : ℝ) := (div_le_div_iff₀ hlog huR).mpr (by
      linarith only [hutR, mul_le_mul_of_nonneg_left half_le_log_two (by positivity : 0 ≤ (t : ℝ) + 1)])

/-- Accumulate `n` consecutive dyads, splitting off the top dyad at each step. -/
private theorem band_sum_inv_le {u : ℕ} (hu : 0 < u) (n : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 2 ^ u < p ∧ p ≤ 2 ^ (u + n)) :
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ (n : ℝ) * (24 / u) := by
  induction n generalizing P with
  | zero =>
    have h : P = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (not_lt_of_ge (hP p hp).2.2) (hP p hp).2.1
    simp [h]
  | succ n ih =>
    let t := u + n
    have hprev := ih (P := P.filter (· ≤ 2 ^ t)) (by
      intro p hp
      obtain ⟨hp, hpt⟩ := mem_filter.mp hp
      exact ⟨(hP p hp).1, (hP p hp).2.1, hpt⟩)
    have hlast := dyad_sum_inv_le (P := P.filter (fun p => ¬ p ≤ 2 ^ t)) hu (Nat.le_add_right u n) (by
      intro p hp
      obtain ⟨hp, hpt⟩ := mem_filter.mp hp
      exact ⟨(hP p hp).1, lt_of_not_ge hpt, (hP p hp).2.2⟩)
    rw [← sum_filter_add_sum_filter_not P (fun p => p ≤ 2 ^ t)]
    calc
      _ ≤ (n : ℝ) * (24 / u) + 24 / u := add_le_add hprev hlast
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

/-- Every Brun block has reciprocal prime mass at most `32`. -/
theorem block_sum_inv_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (j : ℕ) :
    (∑ p ∈ block s j, (p : ℝ)⁻¹) ≤ 32 := by
  cases j with
  | zero =>
    have hsub : block s 0 ⊆ ({2} : Finset ℕ) := by
      intro p hp
      obtain ⟨hps, hhi, _⟩ := mem_filter.mp hp
      exact mem_singleton.mpr (le_antisymm hhi (hs p hps).two_le)
    calc
      _ ≤ ∑ p ∈ ({2} : Finset ℕ), (p : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
      _ ≤ _ := by norm_num
  | succ j =>
    let u : ℕ := 2 ^ j
    have hu : 0 < u := pow_pos (by decide : 0 < 2) j
    have h := band_sum_inv_le hu u (P := block s (j + 1)) (by
      intro p hp
      obtain ⟨hps, hhi, hlo⟩ := mem_filter.mp hp
      refine ⟨hs p hps, ?_, ?_⟩
      · simpa [scale, u] using hlo
      · simpa [scale, u, pow_succ, Nat.mul_two] using hhi)
    calc
      _ ≤ (u : ℝ) * (24 / u) := h
      _ = 24 := mul_div_cancel₀ _ (by exact_mod_cast hu.ne')
      _ ≤ _ := by norm_num

private theorem vol_factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

/-- For `x = 1/p ≤ 1/2` one has `(1 + 2*x) * (1 - x) ≥ 1`. -/
private theorem vol_inv_le_aug {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : (vol P)⁻¹ ≤ aug P := by
  unfold vol aug
  rw [← prod_inv_distrib]
  refine prod_le_prod (fun p hp => (inv_pos.mpr (vol_factor_pos (hP p hp))).le) ?_
  intro p hp
  apply (inv_le_iff_one_le_mul₀ (vol_factor_pos (hP p hp))).mpr
  have hh : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast (hP p hp).two_le)
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (p : ℝ)⁻¹)]

private theorem exp_128_le : Real.exp 128 ≤ (2 : ℝ) ^ 256 := calc
  _ ≤ Real.exp ((256 : ℕ) * Real.log 2) := Real.exp_le_exp.mpr (by
    rw [Nat.cast_ofNat]; linarith only [half_le_log_two])
  _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- The augmented mass costs at most a constant multiple of the volume on any single block. -/
theorem block_aug_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (j : ℕ) :
    aug (block s j) ≤ (2:ℝ)^256 * vol (block s j) := by
  let P := block s j
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := hs p (mem_filter.mp hp).1
  have haug : aug P ≤ Real.exp 64 := calc
    _ ≤ Real.exp (∑ p ∈ P, 2 * (p : ℝ)⁻¹) := Real.prod_one_add_le_exp_sum P (fun p => by positivity)
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [← mul_sum]; linarith only [block_sum_inv_le hs j])
  have hvol : 0 < vol P := prod_pos fun p hp => vol_factor_pos (hP p hp)
  apply (div_le_iff₀ hvol).mp
  calc
    aug P / vol P = aug P * (vol P)⁻¹ := div_eq_mul_inv ..
    _ ≤ Real.exp 64 * Real.exp 64 :=
      mul_le_mul haug ((vol_inv_le_aug hP).trans haug) (inv_nonneg.mpr hvol.le) (Real.exp_pos _).le
    _ = Real.exp 128 := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := exp_128_le

end Erdos970.Research.Brun
