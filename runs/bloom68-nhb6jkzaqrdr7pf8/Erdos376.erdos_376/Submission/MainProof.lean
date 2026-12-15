import Submission.BoxCascade

namespace Erdos376

open Nat

/-- For `Q > 0`, `z : ℕ`, and `w < Q`, `(Q : ℤ) ∣ ((z : ℤ) - (w : ℤ))` iff `z % Q = w`. -/
theorem int_dvd_sub_iff_mod_eq {Q z w : ℕ} (hw : w < Q) :
    ((Q : ℤ) ∣ ((z : ℤ) - (w : ℤ))) ↔ z % Q = w := by
  constructor
  · intro hdvd
    have hmod : (z : ℤ) % (Q : ℤ) = (w : ℤ) % (Q : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    have hcast : ((z % Q : ℕ) : ℤ) = ((w % Q : ℕ) : ℤ) := by
      simpa [Int.natCast_emod] using hmod
    have heq : z % Q = w % Q := Int.ofNat.inj hcast
    rwa [Nat.mod_eq_of_lt hw] at heq
  · intro hmod
    rw [← hmod]
    have h := Nat.div_add_mod z Q
    refine ⟨(z / Q : ℕ), ?_⟩
    push_cast
    linarith

open Classical in
/-- Cosine orthogonality indicator for `z % Q = w` when `w < Q`. -/
theorem sum_range_cos_sub_eq_ite_mod {Q : ℕ} (hQ : 0 < Q) (z : ℕ) {w : ℕ} (hw : w < Q) :
    (1 / (Q : ℝ)) * (∑ a ∈ Finset.range Q,
      Real.cos (2 * Real.pi * (a : ℝ) * (((z : ℤ) - (w : ℤ) : ℤ) : ℝ) / (Q : ℝ))) =
    if z % Q = w then 1 else 0 := by
  have hcos := sum_range_cos_add_eq_if_dvd hQ 0 ((z : ℤ) - (w : ℤ))
  simp only [zero_add, Real.cos_zero, mul_one] at hcos
  rw [hcos]
  simp only [int_dvd_sub_iff_mod_eq hw]
  have hQ_ne : (Q : ℝ) ≠ 0 := by positivity
  split_ifs
  · exact one_div_mul_cancel hQ_ne
  · ring

/-- Antisymmetry of `sin (c * (r1 - r2))` summed over `Finset.range M × Finset.range M`. -/
theorem sum_range_sin_sub_eq_zero (M : ℕ) (c : ℝ) :
    (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      Real.sin (c * ((r1 : ℝ) - (r2 : ℝ)))) = 0 := by
  have hswap :
      (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
        Real.sin (c * ((r1 : ℝ) - (r2 : ℝ)))) =
      -(∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
        Real.sin (c * ((r1 : ℝ) - (r2 : ℝ)))) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r2 _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r1 _
    have hneg : c * ((r1 : ℝ) - (r2 : ℝ)) = -(c * ((r2 : ℝ) - (r1 : ℝ))) := by ring
    rw [hneg, Real.sin_neg]
  linarith

/-- Double-sum cosine shift identity yielding `fejerKernel M ξ * cos p`. -/
theorem sum_range_cos_add_sub_eq_fejerKernel (M : ℕ) (p ξ : ℝ) :
    (1 / ((M : ℝ) ^ 2)) * (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      Real.cos (p + 2 * Real.pi * ξ * ((r1 : ℝ) - (r2 : ℝ)))) =
    fejerKernel M ξ * Real.cos p := by
  simp_rw [Real.cos_add, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_range_sin_sub_eq_zero M (2 * Real.pi * ξ), mul_zero, sub_zero]
  unfold fejerKernel
  ring

open Classical in
/-- Decomposition of the block-digit indicator `(z / b^l0) % b^(l1 - l0) ∈ S` into residue classes mod `b^l1`. -/
theorem ite_div_mod_mem_eq_sum_ite_mod {b : ℕ} (hb : 0 < b) {l0 l1 : ℕ} (hl : l0 ≤ l1)
    (S : Finset ℕ) (z : ℕ) :
    (if (z / b ^ l0) % b ^ (l1 - l0) ∈ S then (1 : ℝ) else 0) =
      ∑ v ∈ S, ∑ r2 ∈ Finset.range (b ^ l0),
        if z % b ^ l1 = v * b ^ l0 + r2 then (1 : ℝ) else 0 := by
  have hbl0 : 0 < b ^ l0 := pow_pos hb l0
  have hpow : b ^ l1 = b ^ l0 * b ^ (l1 - l0) := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  have hmod_decomp : z % b ^ l1 = ((z / b ^ l0) % b ^ (l1 - l0)) * b ^ l0 + z % b ^ l0 := by
    have h1 := Nat.div_add_mod (z % b ^ l1) (b ^ l0)
    have h2 : (z % b ^ l1) / b ^ l0 = (z / b ^ l0) % b ^ (l1 - l0) := by
      rw [hpow, Nat.mod_mul_right_div_self]
    have h3 : (z % b ^ l1) % b ^ l0 = z % b ^ l0 :=
      Nat.mod_mod_of_dvd z ⟨b ^ (l1 - l0), hpow⟩
    rw [h2, h3] at h1
    linarith
  have hinner : ∀ v ∈ S,
      (∑ r2 ∈ Finset.range (b ^ l0),
        if z % b ^ l1 = v * b ^ l0 + r2 then (1 : ℝ) else 0) =
      if (z / b ^ l0) % b ^ (l1 - l0) = v then 1 else 0 := by
    intro v _
    have hcongr : ∀ r2 ∈ Finset.range (b ^ l0),
        (if z % b ^ l1 = v * b ^ l0 + r2 then (1 : ℝ) else 0) =
        if (z / b ^ l0) % b ^ (l1 - l0) = v ∧ z % b ^ l0 = r2 then 1 else 0 := by
      intro r2 hr2
      rw [Finset.mem_range] at hr2
      have hrz : z % b ^ l0 < b ^ l0 := Nat.mod_lt z hbl0
      have hiff : z % b ^ l1 = v * b ^ l0 + r2 ↔
          (z / b ^ l0) % b ^ (l1 - l0) = v ∧ z % b ^ l0 = r2 := by
        rw [hmod_decomp]
        constructor
        · intro heq
          have hmod_r : (z % b ^ l0 + (z / b ^ l0 % b ^ (l1 - l0)) * b ^ l0) % b ^ l0 =
              (r2 + v * b ^ l0) % b ^ l0 := by
            congr 1
            omega
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrz,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2] at hmod_r
          have hmul : (z / b ^ l0 % b ^ (l1 - l0)) * b ^ l0 = v * b ^ l0 := by omega
          exact ⟨Nat.eq_of_mul_eq_mul_right hbl0 hmul, hmod_r⟩
        · rintro ⟨h1, h2⟩
          rw [h1, h2]
      simp only [hiff]
    rw [Finset.sum_congr rfl hcongr]
    by_cases hv : (z / b ^ l0) % b ^ (l1 - l0) = v
    · simp only [hv, true_and, Finset.sum_ite_eq, Finset.mem_range, Nat.mod_lt z hbl0, if_true]
    · simp only [hv, false_and, if_false, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]

/-- Exact finite Fourier-Fejér expansion of `fejerLocalFactor b l0 l1 x`. -/
theorem fejerLocalFactor_eq_sum_fejerKernel_cos {b : ℕ} (hb : 0 < b) {l0 l1 : ℕ} (hl : l0 ≤ l1)
    (x : ℕ) :
    fejerLocalFactor b l0 l1 x =
      (1 / (((b + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0)) *
        ∑ v ∈ LowDigitsSet b (l1 - l0), ∑ a ∈ Finset.range (b ^ l1),
          fejerKernel (b ^ l0) ((a : ℝ) / (b : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (a : ℝ) * (((x : ℤ) - (v * b ^ l0 : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l1) := by
  classical
  have hbl0 : 0 < b ^ l0 := pow_pos hb l0
  have hbl1 : 0 < b ^ l1 := pow_pos hb l1
  have hpow : b ^ l1 = b ^ (l1 - l0) * b ^ l0 := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  unfold fejerLocalFactor
  have h1 : ∀ r1 ∈ Finset.range (b ^ l0),
      (if ((x + r1) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then (1 : ℝ) else 0) =
      ∑ v ∈ LowDigitsSet b (l1 - l0), ∑ r2 ∈ Finset.range (b ^ l0),
        (1 / ((b ^ l1 : ℕ) : ℝ)) * ∑ a ∈ Finset.range (b ^ l1),
          Real.cos (2 * Real.pi * (a : ℝ) *
            ((((x + r1 : ℕ) : ℤ) - ((v * b ^ l0 + r2 : ℕ) : ℤ) : ℤ) : ℝ) / ((b ^ l1 : ℕ) : ℝ)) := by
    intro r1 _
    rw [ite_div_mod_mem_eq_sum_ite_mod hb hl]
    apply Finset.sum_congr rfl
    intro v hv
    rw [mem_lowDigitsSet] at hv
    apply Finset.sum_congr rfl
    intro r2 hr2
    rw [Finset.mem_range] at hr2
    have hw_lt : v * b ^ l0 + r2 < b ^ l1 := by
      rw [hpow]
      have : (v + 1) * b ^ l0 ≤ b ^ (l1 - l0) * b ^ l0 :=
        Nat.mul_le_mul_right (b ^ l0) hv.1
      nlinarith
    exact (sum_range_cos_sub_eq_ite_mod hbl1 (x + r1) hw_lt).symm
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.range (b ^ l0)) (t := Finset.range (b ^ l1))]
  apply Finset.sum_congr rfl
  intro a _
  have hcos_eq : ∀ r1 r2 : ℕ,
      2 * Real.pi * (a : ℝ) *
        ((((x + r1 : ℕ) : ℤ) - ((v * b ^ l0 + r2 : ℕ) : ℤ) : ℤ) : ℝ) / ((b ^ l1 : ℕ) : ℝ) =
      (2 * Real.pi * (a : ℝ) * (((x : ℤ) - (v * b ^ l0 : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l1) +
        2 * Real.pi * ((a : ℝ) / (b : ℝ) ^ l1) * ((r1 : ℝ) - (r2 : ℝ)) := by
    intro r1 r2
    push_cast
    ring
  simp_rw [hcos_eq]
  have hfk := sum_range_cos_add_sub_eq_fejerKernel (b ^ l0)
    (2 * Real.pi * (a : ℝ) * (((x : ℤ) - (v * b ^ l0 : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l1)
    ((a : ℝ) / (b : ℝ) ^ l1)
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  have hpow_real : (b : ℝ) ^ l1 = (b : ℝ) ^ l0 * (b : ℝ) ^ (l1 - l0) := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  simp_rw [← Finset.mul_sum]
  push_cast at hfk ⊢
  rw [div_pow]
  have hcoeff :
      1 / (b : ℝ) ^ l0 * ((b : ℝ) ^ (l1 - l0) / (((b + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0)) *
        (1 / (b : ℝ) ^ l1) =
      (1 / (((b + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0)) * (1 / ((b : ℝ) ^ l0) ^ 2) := by
    rw [hpow_real]
    field_simp [hb_ne]
  rw [Finset.sum_comm (s := Finset.range (b ^ l0)) (t := Finset.range (b ^ l0))]
  calc 1 / (b : ℝ) ^ l0 * ((b : ℝ) ^ (l1 - l0) / (((b + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0)) *
        (1 / (b : ℝ) ^ l1 * ∑ x_1 ∈ Finset.range (b ^ l0), ∑ x_2 ∈ Finset.range (b ^ l0),
          Real.cos (2 * Real.pi * (a : ℝ) * ((x : ℝ) - (v : ℝ) * (b : ℝ) ^ l0) / (b : ℝ) ^ l1 +
            2 * Real.pi * ((a : ℝ) / (b : ℝ) ^ l1) * ((x_1 : ℝ) - (x_2 : ℝ))))
      = (1 / (((b + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0)) *
          ((1 / ((b : ℝ) ^ l0) ^ 2) * ∑ x_1 ∈ Finset.range (b ^ l0), ∑ x_2 ∈ Finset.range (b ^ l0),
            Real.cos (2 * Real.pi * (a : ℝ) * ((x : ℝ) - (v : ℝ) * (b : ℝ) ^ l0) / (b : ℝ) ^ l1 +
              2 * Real.pi * ((a : ℝ) / (b : ℝ) ^ l1) * ((x_1 : ℝ) - (x_2 : ℝ)))) := by
        rw [← mul_assoc, hcoeff, mul_assoc]
    _ = 1 / (((b + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
          (fejerKernel (b ^ l0) ((a : ℝ) / (b : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((x : ℝ) - (v : ℝ) * (b : ℝ) ^ l0) / (b : ℝ) ^ l1)) := by
        rw [hfk]

/-- Block decomposition of a sum over `Finset.range (Q1 * Q2)`. -/
theorem sum_range_mul (Q1 Q2 : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ Finset.range (Q1 * Q2), f a) =
      ∑ p ∈ Finset.range Q1, ∑ r ∈ Finset.range Q2, f (p * Q2 + r) := by
  induction Q1 with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Exact total Fejér weight identity across `b^l1` modes:
`∑ a ∈ range (b^l1), fejerKernel (b^l0) (a / b^l1) = b^(l1 - l0)`. -/
theorem sum_range_fejerKernel_pow_eq {b : ℕ} (hb : 0 < b) {l0 l1 : ℕ} (hl : l0 ≤ l1) :
    (∑ a ∈ Finset.range (b ^ l1), fejerKernel (b ^ l0) ((a : ℝ) / (b : ℝ) ^ l1)) =
      (b : ℝ) ^ (l1 - l0) := by
  have hbl0 : 0 < b ^ l0 := pow_pos hb l0
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  have hpow : b ^ l1 = b ^ l0 * b ^ (l1 - l0) := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  have hpow_real : (b : ℝ) ^ l1 = (b : ℝ) ^ l0 * (b : ℝ) ^ (l1 - l0) := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  rw [hpow, sum_range_mul (b ^ l0) (b ^ (l1 - l0)), Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range (b ^ (l1 - l0)),
      (∑ p ∈ Finset.range (b ^ l0),
        fejerKernel (b ^ l0) (((p * b ^ (l1 - l0) + r : ℕ) : ℝ) / (b : ℝ) ^ l1)) = 1 := by
    intro r _
    have hrew : ∀ p : ℕ,
        ((p * b ^ (l1 - l0) + r : ℕ) : ℝ) / (b : ℝ) ^ l1 =
          (((r : ℝ) / (b : ℝ) ^ (l1 - l0)) + (p : ℝ)) / ((b ^ l0 : ℕ) : ℝ) := by
      intro p
      rw [hpow_real]
      push_cast
      field_simp [hb_ne]
      ring
    simp_rw [hrew]
    exact sum_range_fejerKernel_shift_eq_one hbl0 ((r : ℝ) / (b : ℝ) ^ (l1 - l0))
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, Nat.cast_pow]

/-- Exact non-zero mode expansion of `fejerLocalFactor b l0 l1 x - 1`. -/
theorem fejerLocalFactor_sub_one_eq {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b)
    {l0 l1 : ℕ} (hl : l0 ≤ l1) (x : ℕ) :
    fejerLocalFactor b l0 l1 x - 1 =
      (1 / (((b + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0)) *
        ∑ v ∈ LowDigitsSet b (l1 - l0), ∑ a ∈ (Finset.range (b ^ l1)).erase 0,
          fejerKernel (b ^ l0) ((a : ℝ) / (b : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (a : ℝ) * (((x : ℤ) - (v * b ^ l0 : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l1) := by
  have hb : 0 < b := by omega
  have hbl0 : 0 < b ^ l0 := pow_pos hb l0
  have hbl1 : 0 < b ^ l1 := pow_pos hb l1
  have h0_mem : 0 ∈ Finset.range (b ^ l1) := Finset.mem_range.mpr hbl1
  rw [fejerLocalFactor_eq_sum_fejerKernel_cos hb hl x]
  have hsplit : ∀ v ∈ LowDigitsSet b (l1 - l0),
      (∑ a ∈ Finset.range (b ^ l1),
        fejerKernel (b ^ l0) ((a : ℝ) / (b : ℝ) ^ l1) *
          Real.cos (2 * Real.pi * (a : ℝ) * (((x : ℤ) - (v * b ^ l0 : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l1)) =
      1 + ∑ a ∈ (Finset.range (b ^ l1)).erase 0,
        fejerKernel (b ^ l0) ((a : ℝ) / (b : ℝ) ^ l1) *
          Real.cos (2 * Real.pi * (a : ℝ) * (((x : ℤ) - (v * b ^ l0 : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l1) := by
    intro v _
    rw [← Finset.add_sum_erase _ _ h0_mem]
    simp [fejerKernel_zero hbl0]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
      card_lowDigitsSet hb3 hbodd (l1 - l0), nsmul_eq_mul, mul_one, Nat.cast_pow, mul_add]
  have hr_pos : (0 : ℝ) < (((b + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) := by
    have : 0 < (b + 1) / 2 := by omega
    positivity
  rw [one_div_mul_cancel (ne_of_gt hr_pos)]
  ring

/-- Sum of `fejerKernel (b^l0) (a / b^l1)` over non-zero modes `a ∈ (range (b^l1)).erase 0`. -/
theorem sum_erase_zero_fejerKernel_pow_eq {b : ℕ} (hb : 0 < b) {l0 l1 : ℕ} (hl : l0 ≤ l1) :
    (∑ a ∈ (Finset.range (b ^ l1)).erase 0, fejerKernel (b ^ l0) ((a : ℝ) / (b : ℝ) ^ l1)) =
      (b : ℝ) ^ (l1 - l0) - 1 := by
  have hbl0 : 0 < b ^ l0 := pow_pos hb l0
  have hbl1 : 0 < b ^ l1 := pow_pos hb l1
  have h0_mem : 0 ∈ Finset.range (b ^ l1) := Finset.mem_range.mpr hbl1
  have hsum := sum_range_fejerKernel_pow_eq hb hl
  rw [← Finset.add_sum_erase _ _ h0_mem] at hsum
  simp only [Nat.cast_zero, zero_div, fejerKernel_zero hbl0] at hsum
  linarith

/-- Base-3 cosine sum bound for a single non-zero mode `a5 / 5^l1 + a7 / 7^m1` when `5^l1 * 7^m1 ≤ 3^w`. -/
theorem abs_sum_lowDigitsSet_three_cos_moduli_le {l1 m1 w N a5 a7 : ℕ}
    (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (ha5 : a5 < 5 ^ l1) (ha7 : a7 < 7 ^ m1)
    (hne : a5 ≠ 0 ∨ a7 ≠ 0) (p : ℝ) :
    |∑ u ∈ LowDigitsSet 3 (N * w),
      Real.cos (2 * Real.pi * (p + (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1 + (a7 : ℝ) / (7 : ℝ) ^ m1)))| ≤
      (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  classical
  set ξ := (a5 : ℝ) / (5 : ℝ) ^ l1 + (a7 : ℝ) / (7 : ℝ) ^ m1
  have h1 := abs_sum_lowDigitsSet_three_cos_le (N * w) ξ p
  let P : ℕ → Prop := fun i =>
    ∀ j, 0 + i * w ≤ j → j < 0 + i * w + w → ∃ c : ℤ, |(3 : ℝ) ^ j * ξ - (c : ℝ)| < 1 / 6
  have hnotP : ∀ i, ¬ P i := by
    intro i hpi
    exact not_clean_window_of_coprime_moduli hscale ha5 ha7 hne (fun j hj1 hj2 => hpi j (by omega) (by omega))
  have hbad : N ≤ ((Finset.range N).filter (fun i => ¬ P i)).card := by
    have hfilter : (Finset.range N).filter (fun i => ¬ P i) = Finset.range N := by
      ext i
      simp [hnotP i]
    rw [hfilter, Finset.card_range]
  have hprod := prod_range_abs_cos_le_pow_of_bad_windows (j0 := 0) (N := N) (b := w) (M := N)
    (ξ := ξ) hbad
  rw [zero_add] at hprod
  calc |∑ u ∈ LowDigitsSet 3 (N * w), Real.cos (2 * Real.pi * (p + (u : ℝ) * ξ))|
      ≤ (2 : ℝ) ^ (N * w) * ∏ j ∈ Finset.range (N * w), |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)| := h1
    _ ≤ (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_left hprod (by positivity)

/-- 1D Fejér equidistribution bound for `fejerLocalFactor 5 l0 l1` over `LowDigitsSet 3 (N * w)`. -/
theorem abs_sum_fejerLocalFactor_five_sub_one_le {l0 l1 w N : ℕ}
    (hl : l0 ≤ l1) (hscale : 5 ^ l1 ≤ 3 ^ w) (n0 : ℕ) :
    |∑ u ∈ LowDigitsSet 3 (N * w), (fejerLocalFactor 5 l0 l1 (n0 + u) - 1)| ≤
      ((5 : ℝ) ^ (l1 - l0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  have h5_3 : (3 : ℕ) ≤ 5 := by decide
  have h5_odd : Odd 5 := by decide
  have h5_pos : (0 : ℕ) < 5 := by decide
  have hrew : ∀ u : ℕ, fejerLocalFactor 5 l0 l1 (n0 + u) - 1 =
      (1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0)) *
        ∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ (Finset.range (5 ^ l1)).erase 0,
          fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) :=
    fun u => fejerLocalFactor_sub_one_eq h5_3 h5_odd hl (n0 + u)
  simp_rw [hrew, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := LowDigitsSet 3 (N * w))]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hterm : ∀ v ∈ LowDigitsSet 5 (l1 - l0),
      |∑ a ∈ (Finset.range (5 ^ l1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
          Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1)| ≤
      ((5 : ℝ) ^ (l1 - l0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
    intro v _
    calc |∑ a ∈ (Finset.range (5 ^ l1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
          fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1)|
        ≤ ∑ a ∈ (Finset.range (5 ^ l1)).erase 0,
            |∑ u ∈ LowDigitsSet 3 (N * w),
              fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
                Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ (Finset.range (5 ^ l1)).erase 0,
            fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.mem_erase, Finset.mem_range] at ha
          rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (fejerKernel_nonneg _ _)]
          apply mul_le_mul_of_nonneg_left _ (fejerKernel_nonneg _ _)
          have hcos_arg : ∀ u : ℕ,
              2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1 =
              2 * Real.pi * (((a : ℝ) * (((n0 : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) +
                (u : ℝ) * ((a : ℝ) / (5 : ℝ) ^ l1 + (0 : ℕ) / (7 : ℝ) ^ 0)) := by
            intro u
            push_cast
            ring
          simp_rw [hcos_arg]
          exact abs_sum_lowDigitsSet_three_cos_moduli_le (m1 := 0) (a7 := 0)
            (by simpa using hscale) ha.2 (by decide) (Or.inl ha.1) _
      _ = ((5 : ℝ) ^ (l1 - l0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          have hfk := sum_erase_zero_fejerKernel_pow_eq h5_pos hl
          push_cast at hfk
          rw [← Finset.sum_mul, hfk]
  have hsum_v :
      |∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ (Finset.range (5 ^ l1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
          Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1)| ≤
      (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) * (((5 : ℝ) ^ (l1 - l0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, card_lowDigitsSet h5_3 h5_odd (l1 - l0), nsmul_eq_mul, Nat.cast_pow]
  have hr_pos : (0 : ℝ) < (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) := by positivity
  calc 1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
        |∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ (Finset.range (5 ^ l1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
          fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1)|
      ≤ 1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
          ((((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
            (((5 : ℝ) ^ (l1 - l0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N))) :=
        mul_le_mul_of_nonneg_left hsum_v (by positivity)
    _ = ((5 : ℝ) ^ (l1 - l0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hr_pos), one_mul, mul_assoc]

/-- 1D Fejér equidistribution bound for `fejerLocalFactor 7 m0 m1` over `LowDigitsSet 3 (N * w)`. -/
theorem abs_sum_fejerLocalFactor_seven_sub_one_le {m0 m1 w N : ℕ}
    (hm : m0 ≤ m1) (hscale : 7 ^ m1 ≤ 3 ^ w) (n0 : ℕ) :
    |∑ u ∈ LowDigitsSet 3 (N * w), (fejerLocalFactor 7 m0 m1 (n0 + u) - 1)| ≤
      ((7 : ℝ) ^ (m1 - m0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  have h7_3 : (3 : ℕ) ≤ 7 := by decide
  have h7_odd : Odd 7 := by decide
  have h7_pos : (0 : ℕ) < 7 := by decide
  have hrew : ∀ u : ℕ, fejerLocalFactor 7 m0 m1 (n0 + u) - 1 =
      (1 / (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0)) *
        ∑ v ∈ LowDigitsSet 7 (m1 - m0), ∑ a ∈ (Finset.range (7 ^ m1)).erase 0,
          fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1) :=
    fun u => fejerLocalFactor_sub_one_eq h7_3 h7_odd hm (n0 + u)
  simp_rw [hrew, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := LowDigitsSet 3 (N * w))]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hterm : ∀ v ∈ LowDigitsSet 7 (m1 - m0),
      |∑ a ∈ (Finset.range (7 ^ m1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
          Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1)| ≤
      ((7 : ℝ) ^ (m1 - m0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
    intro v _
    calc |∑ a ∈ (Finset.range (7 ^ m1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
          fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1)|
        ≤ ∑ a ∈ (Finset.range (7 ^ m1)).erase 0,
            |∑ u ∈ LowDigitsSet 3 (N * w),
              fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
                Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ (Finset.range (7 ^ m1)).erase 0,
            fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.mem_erase, Finset.mem_range] at ha
          rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (fejerKernel_nonneg _ _)]
          apply mul_le_mul_of_nonneg_left _ (fejerKernel_nonneg _ _)
          have hcos_arg : ∀ u : ℕ,
              2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1 =
              2 * Real.pi * (((a : ℝ) * (((n0 : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1) +
                (u : ℝ) * ((0 : ℕ) / (5 : ℝ) ^ 0 + (a : ℝ) / (7 : ℝ) ^ m1)) := by
            intro u
            push_cast
            ring
          simp_rw [hcos_arg]
          exact abs_sum_lowDigitsSet_three_cos_moduli_le (l1 := 0) (a5 := 0)
            (by simpa using hscale) (by decide) ha.2 (Or.inr ha.1) _
      _ = ((7 : ℝ) ^ (m1 - m0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          have hfk := sum_erase_zero_fejerKernel_pow_eq h7_pos hm
          push_cast at hfk
          rw [← Finset.sum_mul, hfk]
  have hsum_v :
      |∑ v ∈ LowDigitsSet 7 (m1 - m0), ∑ a ∈ (Finset.range (7 ^ m1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
          Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1)| ≤
      (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) * (((7 : ℝ) ^ (m1 - m0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, card_lowDigitsSet h7_3 h7_odd (m1 - m0), nsmul_eq_mul, Nat.cast_pow]
  have hr_pos : (0 : ℝ) < (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) := by positivity
  calc 1 / (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) *
        |∑ v ∈ LowDigitsSet 7 (m1 - m0), ∑ a ∈ (Finset.range (7 ^ m1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
          fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1)|
      ≤ 1 / (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) *
          ((((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) *
            (((7 : ℝ) ^ (m1 - m0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N))) :=
        mul_le_mul_of_nonneg_left hsum_v (by positivity)
    _ = ((7 : ℝ) ^ (m1 - m0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hr_pos), one_mul, mul_assoc]

/-- Pointwise decoupling inequality for single-digit Fejér local factors:
since `fejerLocalFactor 5 l (l + 1) x ≤ 5 / 3` and `fejerLocalFactor 7 m (m + 1) x ≤ 7 / 4`,
their product is at least `1 / 2 + (7 / 4) * (F5 - 1) + (5 / 3) * (F7 - 1)`. -/
theorem fejerLocalFactor_five_mul_seven_succ_ge (l m x : ℕ) :
    (1 / 2 : ℝ) + (7 / 4 : ℝ) * (fejerLocalFactor 5 l (l + 1) x - 1) +
      (5 / 3 : ℝ) * (fejerLocalFactor 7 m (m + 1) x - 1) ≤
    fejerLocalFactor 5 l (l + 1) x * fejerLocalFactor 7 m (m + 1) x := by
  have h5 := fejerLocalFactor_le (b := 5) (by decide) l (l + 1) x
  have h7 := fejerLocalFactor_le (b := 7) (by decide) m (m + 1) x
  have hsub5 : l + 1 - l = 1 := by omega
  have hsub7 : m + 1 - m = 1 := by omega
  rw [hsub5, pow_one] at h5
  rw [hsub7, pow_one] at h7
  norm_num at h5 h7
  nlinarith

/-- Decoupled 2D Fejér equidistribution lower bound over `LowDigitsSet 3 (N * w)`. -/
theorem sum_fejerLocalFactor_five_mul_seven_succ_ge {l m w N : ℕ}
    (hscale5 : 5 ^ (l + 1) ≤ 3 ^ w) (hscale7 : 7 ^ (m + 1) ≤ 3 ^ w) (n0 : ℕ) :
    ((1 / 2 : ℝ) - 17 * (7 / 8 : ℝ) ^ N) * (2 : ℝ) ^ (N * w) ≤
      ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerLocalFactor 5 l (l + 1) (n0 + u) * fejerLocalFactor 7 m (m + 1) (n0 + u) := by
  have h3_3 : (3 : ℕ) ≤ 3 := by decide
  have h3_odd : Odd 3 := by decide
  have h5 := abs_sum_fejerLocalFactor_five_sub_one_le (Nat.le_succ l) hscale5 n0 (N := N)
  have h7 := abs_sum_fejerLocalFactor_seven_sub_one_le (Nat.le_succ m) hscale7 n0 (N := N)
  have hsub5 : l + 1 - l = 1 := by omega
  have hsub7 : m + 1 - m = 1 := by omega
  rw [hsub5, pow_one] at h5
  rw [hsub7, pow_one] at h7
  have h5_ge : -(((5 : ℝ) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) ≤
      ∑ u ∈ LowDigitsSet 3 (N * w), (fejerLocalFactor 5 l (l + 1) (n0 + u) - 1) :=
    (abs_le.mp h5).1
  have h7_ge : -(((7 : ℝ) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) ≤
      ∑ u ∈ LowDigitsSet 3 (N * w), (fejerLocalFactor 7 m (m + 1) (n0 + u) - 1) :=
    (abs_le.mp h7).1
  have hsum_ge :
      ∑ u ∈ LowDigitsSet 3 (N * w),
        ((1 / 2 : ℝ) + (7 / 4 : ℝ) * (fejerLocalFactor 5 l (l + 1) (n0 + u) - 1) +
          (5 / 3 : ℝ) * (fejerLocalFactor 7 m (m + 1) (n0 + u) - 1)) ≤
      ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerLocalFactor 5 l (l + 1) (n0 + u) * fejerLocalFactor 7 m (m + 1) (n0 + u) :=
    Finset.sum_le_sum fun u _ => fejerLocalFactor_five_mul_seven_succ_ge l m (n0 + u)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      card_lowDigitsSet h3_3 h3_odd (N * w), nsmul_eq_mul, Nat.cast_pow,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum_ge
  have h32 : (((3 + 1) / 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h32] at hsum_ge
  linarith

/-- Exact pointwise factorization of `fejerDensity b l n` at scale `l + 1` with `Smax = b ^ l - 1`. -/
theorem fejerDensity_eq_cylDensity_succ_mul_localFactor {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b)
    (l n : ℕ) :
    fejerDensity b l n =
      cylDensity b (l + 1) (n + (b ^ l - 1)) * fejerLocalFactor b l (l + 1) n := by
  have hpos : 0 < b ^ l := pow_pos (by omega) l
  have hS : 2 * (b ^ l - 1) + b ^ l ≤ b ^ (l + 1) := by
    rw [pow_succ']
    calc 2 * (b ^ l - 1) + b ^ l ≤ 3 * b ^ l := by omega
      _ ≤ b * b ^ l := Nat.mul_le_mul_right (b ^ l) hb3
  have hs : 0 + b ^ l ≤ (b ^ l - 1) + 1 := by omega
  simpa using fejerDensity_split_shift_local hb3 hbodd (Nat.le_succ l) hS n hs

/-- Pointwise decoupled lower bound for `fejerDensity 5 l n * fejerDensity 7 m n`. -/
theorem fejerDensity_five_mul_seven_ge_cylDensity (l m n : ℕ) :
    (cylDensity 5 (l + 1) (n + (5 ^ l - 1)) * cylDensity 7 (m + 1) (n + (7 ^ m - 1))) *
      ((1 / 2 : ℝ) + (7 / 4 : ℝ) * (fejerLocalFactor 5 l (l + 1) n - 1) +
        (5 / 3 : ℝ) * (fejerLocalFactor 7 m (m + 1) n - 1)) ≤
    fejerDensity 5 l n * fejerDensity 7 m n := by
  have h5 := fejerDensity_eq_cylDensity_succ_mul_localFactor (b := 5) (by decide) (by decide) l n
  have h7 := fejerDensity_eq_cylDensity_succ_mul_localFactor (b := 7) (by decide) (by decide) m n
  rw [h5, h7]
  have hW : 0 ≤ cylDensity 5 (l + 1) (n + (5 ^ l - 1)) * cylDensity 7 (m + 1) (n + (7 ^ m - 1)) :=
    mul_nonneg (cylDensity_nonneg _ _ _) (cylDensity_nonneg _ _ _)
  have hdec := fejerLocalFactor_five_mul_seven_succ_ge l m n
  have hmul := mul_le_mul_of_nonneg_left hdec hW
  linarith

/-- Product of two cosines with coprime moduli frequencies over `LowDigitsSet 3 (N * w)`. -/
theorem abs_sum_lowDigitsSet_three_cos_mul_cos_moduli_le {l1 m1 w N a5 a7 : ℕ}
    (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (ha5 : a5 < 5 ^ l1) (ha7 : a7 < 7 ^ m1)
    (ha7_ne : a7 ≠ 0) (p5 p7 : ℝ) :
    |∑ u ∈ LowDigitsSet 3 (N * w),
      Real.cos (2 * Real.pi * (p5 + (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1))) *
        Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1)))| ≤
      (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  have h7m_pos : (0 : ℝ) < (7 : ℝ) ^ m1 := by positivity
  have hprod_cos : ∀ u : ℕ,
      Real.cos (2 * Real.pi * (p5 + (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1))) *
        Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1))) =
      (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((p5 + p7) +
        (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1 + (a7 : ℝ) / (7 : ℝ) ^ m1))) +
      (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((p5 - p7) +
        (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1 + ((7 ^ m1 - a7 : ℕ) : ℝ) / (7 : ℝ) ^ m1))) := by
    intro u
    have h1 := Real.cos_add (2 * Real.pi * (p5 + (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1)))
      (2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1)))
    have h2 := Real.cos_sub (2 * Real.pi * (p5 + (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1)))
      (2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1)))
    have hadd_arg :
        2 * Real.pi * (p5 + (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1)) +
          2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1)) =
        2 * Real.pi * ((p5 + p7) +
          (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1 + (a7 : ℝ) / (7 : ℝ) ^ m1)) := by ring
    have hsub_arg :
        2 * Real.pi * (p5 + (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1)) -
          2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1)) =
        2 * Real.pi * ((p5 - p7) +
          (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1 + ((7 ^ m1 - a7 : ℕ) : ℝ) / (7 : ℝ) ^ m1)) -
          (u : ℤ) * (2 * Real.pi) := by
      rw [Nat.cast_sub (le_of_lt ha7), Nat.cast_pow, Nat.cast_ofNat]
      push_cast
      field_simp
      ring
    rw [hadd_arg] at h1
    rw [hsub_arg, Real.cos_sub_int_mul_two_pi] at h2
    linarith
  simp_rw [hprod_cos, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb1 := abs_sum_lowDigitsSet_three_cos_moduli_le (N := N) hscale ha5 ha7 (Or.inr ha7_ne) (p5 + p7)
  have ha7' : 7 ^ m1 - a7 < 7 ^ m1 := Nat.sub_lt (by omega) (by omega)
  have ha7'_ne : 7 ^ m1 - a7 ≠ 0 := by omega
  have hb2 := abs_sum_lowDigitsSet_three_cos_moduli_le (N := N) hscale ha5 ha7' (Or.inr ha7'_ne) (p5 - p7)
  have htri := abs_add_le
    ((1 / 2 : ℝ) * ∑ u ∈ LowDigitsSet 3 (N * w),
      Real.cos (2 * Real.pi * ((p5 + p7) + (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1 + (a7 : ℝ) / (7 : ℝ) ^ m1))))
    ((1 / 2 : ℝ) * ∑ u ∈ LowDigitsSet 3 (N * w),
      Real.cos (2 * Real.pi * ((p5 - p7) + (u : ℝ) * ((a5 : ℝ) / (5 : ℝ) ^ l1 + ((7 ^ m1 - a7 : ℕ) : ℝ) / (7 : ℝ) ^ m1))))
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
  linarith

/-- Bound on `fejerLocalFactor 5 l0 l1 (n0 + u)` twisted by a non-zero base-7 cosine mode. -/
theorem abs_sum_fejerLocalFactor_five_mul_cos_seven_le {l0 l1 m1 w N a7 : ℕ}
    (hl : l0 ≤ l1) (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (ha7 : a7 < 7 ^ m1)
    (ha7_ne : a7 ≠ 0) (n0 : ℕ) (p7 : ℝ) :
    |∑ u ∈ LowDigitsSet 3 (N * w),
      fejerLocalFactor 5 l0 l1 (n0 + u) *
        Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1)))| ≤
      (5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  have h5_3 : (3 : ℕ) ≤ 5 := by decide
  have h5_odd : Odd 5 := by decide
  have h5_pos : (0 : ℕ) < 5 := by decide
  have hrew : ∀ u : ℕ, fejerLocalFactor 5 l0 l1 (n0 + u) *
        Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1))) =
      (1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0)) *
        ∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ Finset.range (5 ^ l1),
          fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
            (Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) *
              Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1)))) := by
    intro u
    rw [fejerLocalFactor_eq_sum_fejerKernel_cos h5_pos hl (n0 + u), mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [hrew, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := LowDigitsSet 3 (N * w))]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hterm : ∀ v ∈ LowDigitsSet 5 (l1 - l0),
      |∑ a ∈ Finset.range (5 ^ l1), ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
          (Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1))))| ≤
      (5 : ℝ) ^ (l1 - l0) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
    intro v _
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ a ∈ Finset.range (5 ^ l1),
          |∑ u ∈ LowDigitsSet 3 (N * w),
            fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
              (Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) *
                Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1))))|
        ≤ ∑ a ∈ Finset.range (5 ^ l1),
            fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.mem_range] at ha
          rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (fejerKernel_nonneg _ _)]
          apply mul_le_mul_of_nonneg_left _ (fejerKernel_nonneg _ _)
          have hcos_arg : ∀ u : ℕ,
              2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1 =
              2 * Real.pi * (((a : ℝ) * (((n0 : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) +
                (u : ℝ) * ((a : ℝ) / (5 : ℝ) ^ l1)) := by
            intro u
            push_cast
            ring
          simp_rw [hcos_arg]
          exact abs_sum_lowDigitsSet_three_cos_mul_cos_moduli_le (N := N) hscale ha ha7 ha7_ne _ p7
      _ = (5 : ℝ) ^ (l1 - l0) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          have hfk := sum_range_fejerKernel_pow_eq h5_pos hl
          push_cast at hfk
          rw [← Finset.sum_mul, hfk]
  have hsum_v :
      |∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ Finset.range (5 ^ l1), ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
          (Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1))))| ≤
      (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) * ((5 : ℝ) ^ (l1 - l0) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, card_lowDigitsSet h5_3 h5_odd (l1 - l0), nsmul_eq_mul, Nat.cast_pow]
  have hr_pos : (0 : ℝ) < (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) := by positivity
  calc 1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
        |∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ Finset.range (5 ^ l1), ∑ u ∈ LowDigitsSet 3 (N * w),
          fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
            (Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) *
              Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((a7 : ℝ) / (7 : ℝ) ^ m1))))|
      ≤ 1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
          ((((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
            ((5 : ℝ) ^ (l1 - l0) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N))) :=
        mul_le_mul_of_nonneg_left hsum_v (by positivity)
    _ = (5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hr_pos), one_mul, mul_assoc]

/-- Bound on `fejerLocalFactor 5 l0 l1 * (fejerLocalFactor 7 m0 m1 - 1)` over `LowDigitsSet 3 (N * w)`. -/
theorem abs_sum_fejerLocalFactor_five_mul_seven_sub_one_aux {l0 l1 m0 m1 w N : ℕ}
    (hl : l0 ≤ l1) (hm : m0 ≤ m1) (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (n0 : ℕ) :
    |∑ u ∈ LowDigitsSet 3 (N * w),
      fejerLocalFactor 5 l0 l1 (n0 + u) * (fejerLocalFactor 7 m0 m1 (n0 + u) - 1)| ≤
      (5 : ℝ) ^ (l1 - l0) * ((7 : ℝ) ^ (m1 - m0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  have h7_3 : (3 : ℕ) ≤ 7 := by decide
  have h7_odd : Odd 7 := by decide
  have h7_pos : (0 : ℕ) < 7 := by decide
  have hrew : ∀ u : ℕ, fejerLocalFactor 5 l0 l1 (n0 + u) * (fejerLocalFactor 7 m0 m1 (n0 + u) - 1) =
      (1 / (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0)) *
        ∑ v ∈ LowDigitsSet 7 (m1 - m0), ∑ a ∈ (Finset.range (7 ^ m1)).erase 0,
          fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
            (fejerLocalFactor 5 l0 l1 (n0 + u) *
              Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1)) := by
    intro u
    rw [fejerLocalFactor_sub_one_eq h7_3 h7_odd hm (n0 + u), ← mul_assoc,
        mul_comm (fejerLocalFactor 5 l0 l1 (n0 + u)), mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [hrew, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := LowDigitsSet 3 (N * w))]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hterm : ∀ v ∈ LowDigitsSet 7 (m1 - m0),
      |∑ a ∈ (Finset.range (7 ^ m1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
          (fejerLocalFactor 5 l0 l1 (n0 + u) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1))| ≤
      ((7 : ℝ) ^ (m1 - m0) - 1) * ((5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
    intro v _
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ a ∈ (Finset.range (7 ^ m1)).erase 0,
          |∑ u ∈ LowDigitsSet 3 (N * w),
            fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
              (fejerLocalFactor 5 l0 l1 (n0 + u) *
                Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1))|
        ≤ ∑ a ∈ (Finset.range (7 ^ m1)).erase 0,
            fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
              ((5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.mem_erase, Finset.mem_range] at ha
          rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (fejerKernel_nonneg _ _)]
          apply mul_le_mul_of_nonneg_left _ (fejerKernel_nonneg _ _)
          have hcos_arg : ∀ u : ℕ,
              2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1 =
              2 * Real.pi * (((a : ℝ) * (((n0 : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1) +
                (u : ℝ) * ((a : ℝ) / (7 : ℝ) ^ m1)) := by
            intro u
            push_cast
            ring
          simp_rw [hcos_arg]
          exact abs_sum_fejerLocalFactor_five_mul_cos_seven_le (N := N) hl hscale ha.2 ha.1 n0 _
      _ = ((7 : ℝ) ^ (m1 - m0) - 1) * ((5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          have hfk := sum_erase_zero_fejerKernel_pow_eq h7_pos hm
          push_cast at hfk
          rw [← Finset.sum_mul, hfk]
  have hsum_v :
      |∑ v ∈ LowDigitsSet 7 (m1 - m0), ∑ a ∈ (Finset.range (7 ^ m1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
          (fejerLocalFactor 5 l0 l1 (n0 + u) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1))| ≤
      (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) *
        (((7 : ℝ) ^ (m1 - m0) - 1) * ((5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, card_lowDigitsSet h7_3 h7_odd (m1 - m0), nsmul_eq_mul, Nat.cast_pow]
  have hr_pos : (0 : ℝ) < (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) := by positivity
  calc 1 / (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) *
        |∑ v ∈ LowDigitsSet 7 (m1 - m0), ∑ a ∈ (Finset.range (7 ^ m1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
          fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
            (fejerLocalFactor 5 l0 l1 (n0 + u) *
              Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1))|
      ≤ 1 / (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) *
          ((((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) *
            (((7 : ℝ) ^ (m1 - m0) - 1) * ((5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N))) :=
        mul_le_mul_of_nonneg_left hsum_v (by positivity)
    _ = (5 : ℝ) ^ (l1 - l0) * ((7 : ℝ) ^ (m1 - m0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hr_pos), one_mul]
        ring

/-- **Joint 2D Fejér Equidistribution Theorem**:
Whenever `5^l1 * 7^m1 ≤ 3^w`, the joint product `fejerLocalFactor 5 l0 l1 (n0 + u) * fejerLocalFactor 7 m0 m1 (n0 + u)`
equidistributes to `1` across `u ∈ LowDigitsSet 3 (N * w)` with error at most `(5^(l1-l0)*7^(m1-m0) - 1) * 2^(N*w) * (7/8)^N`. -/
theorem abs_sum_fejerLocalFactor_five_mul_seven_sub_one_le {l0 l1 m0 m1 w N : ℕ}
    (hl : l0 ≤ l1) (hm : m0 ≤ m1) (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (n0 : ℕ) :
    |∑ u ∈ LowDigitsSet 3 (N * w),
      (fejerLocalFactor 5 l0 l1 (n0 + u) * fejerLocalFactor 7 m0 m1 (n0 + u) - 1)| ≤
      ((5 : ℝ) ^ (l1 - l0) * (7 : ℝ) ^ (m1 - m0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  have hsplit : ∀ u : ℕ,
      fejerLocalFactor 5 l0 l1 (n0 + u) * fejerLocalFactor 7 m0 m1 (n0 + u) - 1 =
      fejerLocalFactor 5 l0 l1 (n0 + u) * (fejerLocalFactor 7 m0 m1 (n0 + u) - 1) +
        (fejerLocalFactor 5 l0 l1 (n0 + u) - 1) := fun u => by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hscale5 : 5 ^ l1 ≤ 3 ^ w := by
    have h7_pos : 0 < 7 ^ m1 := pow_pos (by decide) m1
    exact le_trans (Nat.le_mul_of_pos_right _ h7_pos) hscale
  have h1 := abs_sum_fejerLocalFactor_five_mul_seven_sub_one_aux (N := N) hl hm hscale n0
  have h2 := abs_sum_fejerLocalFactor_five_sub_one_le (N := N) hl hscale5 n0
  have htri := abs_add_le
    (∑ u ∈ LowDigitsSet 3 (N * w), fejerLocalFactor 5 l0 l1 (n0 + u) * (fejerLocalFactor 7 m0 m1 (n0 + u) - 1))
    (∑ u ∈ LowDigitsSet 3 (N * w), (fejerLocalFactor 5 l0 l1 (n0 + u) - 1))
  linarith

/-- Joint physical-space Lipschitz bound for the product `fejerLocalFactor 5 l0 l1 * fejerLocalFactor 7 m0 m1`. -/
theorem abs_fejerLocalFactor_five_mul_seven_add_sub_le (l0 l1 m0 m1 x u0 : ℕ) :
    |fejerLocalFactor 5 l0 l1 (x + u0) * fejerLocalFactor 7 m0 m1 (x + u0) -
      fejerLocalFactor 5 l0 l1 x * fejerLocalFactor 7 m0 m1 x| ≤
      ((5 / 3 : ℝ) ^ (l1 - l0) * (7 / 4 : ℝ) ^ (m1 - m0)) *
        ((u0 : ℝ) / (5 : ℝ) ^ l0 + (u0 : ℝ) / (7 : ℝ) ^ m0) := by
  have h5_le := fejerLocalFactor_le (b := 5) (by decide) l0 l1 (x + u0)
  have h7_le := fejerLocalFactor_le (b := 7) (by decide) m0 m1 x
  have h5_lip := abs_fejerLocalFactor_add_sub_le 5 l0 l1 x u0
  have h7_lip := abs_fejerLocalFactor_add_sub_le 7 m0 m1 x u0
  have hr5 : (((5 : ℕ) : ℝ) / (((5 + 1) / 2 : ℕ) : ℝ)) = 5 / 3 := by norm_num
  have hr7 : (((7 : ℕ) : ℝ) / (((7 + 1) / 2 : ℕ) : ℝ)) = 7 / 4 := by norm_num
  rw [hr5] at h5_le h5_lip
  rw [hr7] at h7_le h7_lip
  have h5_nonneg := fejerLocalFactor_nonneg 5 l0 l1 (x + u0)
  have h7_nonneg := fejerLocalFactor_nonneg 7 m0 m1 x
  have hsplit :
      fejerLocalFactor 5 l0 l1 (x + u0) * fejerLocalFactor 7 m0 m1 (x + u0) -
        fejerLocalFactor 5 l0 l1 x * fejerLocalFactor 7 m0 m1 x =
      fejerLocalFactor 5 l0 l1 (x + u0) * (fejerLocalFactor 7 m0 m1 (x + u0) - fejerLocalFactor 7 m0 m1 x) +
        (fejerLocalFactor 5 l0 l1 (x + u0) - fejerLocalFactor 5 l0 l1 x) * fejerLocalFactor 7 m0 m1 x := by ring
  rw [hsplit]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h5_nonneg, abs_of_nonneg h7_nonneg]
  have hm1 := mul_le_mul h5_le h7_lip (abs_nonneg _) (by positivity)
  have hm2 := mul_le_mul h5_lip h7_le h7_nonneg (by positivity)
  linarith

/-- Shifted base-3 cosine sum bound for `u1 * 3^k0` over `LowDigitsSet 3 (N * w)` when `5^l1 * 7^m1 ≤ 3^w`. -/
theorem abs_sum_lowDigitsSet_three_cos_moduli_shift_le {k0 l1 m1 w N a5 a7 : ℕ}
    (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (ha5 : a5 < 5 ^ l1) (ha7 : a7 < 7 ^ m1)
    (hne : a5 ≠ 0 ∨ a7 ≠ 0) (p : ℝ) :
    |∑ u ∈ LowDigitsSet 3 (N * w),
      Real.cos (2 * Real.pi * (p + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1 + (a7 : ℝ) / (7 : ℝ) ^ m1))))| ≤
      (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  classical
  set ξ0 := (a5 : ℝ) / (5 : ℝ) ^ l1 + (a7 : ℝ) / (7 : ℝ) ^ m1
  set ξ := (3 : ℝ) ^ k0 * ξ0
  have h1 := abs_sum_lowDigitsSet_three_cos_le (N * w) ξ p
  let P : ℕ → Prop := fun i =>
    ∀ j, 0 + i * w ≤ j → j < 0 + i * w + w → ∃ c : ℤ, |(3 : ℝ) ^ j * ξ - (c : ℝ)| < 1 / 6
  have hnotP : ∀ i, ¬ P i := by
    intro i hpi
    refine not_clean_window_of_coprime_moduli (j0 := k0 + i * w) hscale ha5 ha7 hne ?_
    intro j hj1 hj2
    obtain ⟨c, hc⟩ := hpi (j - k0) (by omega) (by omega)
    refine ⟨c, ?_⟩
    have hpow : (3 : ℝ) ^ j * ξ0 = (3 : ℝ) ^ (j - k0) * ξ := by
      dsimp [ξ]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    exact hc
  have hbad : N ≤ ((Finset.range N).filter (fun i => ¬ P i)).card := by
    have hfilter : (Finset.range N).filter (fun i => ¬ P i) = Finset.range N := by
      ext i
      simp [hnotP i]
    rw [hfilter, Finset.card_range]
  have hprod := prod_range_abs_cos_le_pow_of_bad_windows (j0 := 0) (N := N) (b := w) (M := N)
    (ξ := ξ) hbad
  rw [zero_add] at hprod
  calc |∑ u ∈ LowDigitsSet 3 (N * w), Real.cos (2 * Real.pi * (p + (u : ℝ) * ξ))|
      ≤ (2 : ℝ) ^ (N * w) * ∏ j ∈ Finset.range (N * w), |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)| := h1
    _ ≤ (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_left hprod (by positivity)

/-- Shifted product of two cosines with coprime moduli frequencies over `LowDigitsSet 3 (N * w)`. -/
theorem abs_sum_lowDigitsSet_three_cos_mul_cos_moduli_shift_le {k0 l1 m1 w N a5 a7 : ℕ}
    (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (ha5 : a5 < 5 ^ l1) (ha7 : a7 < 7 ^ m1)
    (ha7_ne : a7 ≠ 0) (p5 p7 : ℝ) :
    |∑ u ∈ LowDigitsSet 3 (N * w),
      Real.cos (2 * Real.pi * (p5 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1)))) *
        Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1))))| ≤
      (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  have h7m_pos : (0 : ℝ) < (7 : ℝ) ^ m1 := by positivity
  have hprod_cos : ∀ u : ℕ,
      Real.cos (2 * Real.pi * (p5 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1)))) *
        Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1)))) =
      (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((p5 + p7) +
        (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1 + (a7 : ℝ) / (7 : ℝ) ^ m1)))) +
      (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((p5 - p7) +
        (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1 + ((7 ^ m1 - a7 : ℕ) : ℝ) / (7 : ℝ) ^ m1)))) := by
    intro u
    have h1 := Real.cos_add (2 * Real.pi * (p5 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1))))
      (2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1))))
    have h2 := Real.cos_sub (2 * Real.pi * (p5 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1))))
      (2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1))))
    have hadd_arg :
        2 * Real.pi * (p5 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1))) +
          2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1))) =
        2 * Real.pi * ((p5 + p7) +
          (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1 + (a7 : ℝ) / (7 : ℝ) ^ m1))) := by ring
    have hsub_arg :
        2 * Real.pi * (p5 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1))) -
          2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1))) =
        2 * Real.pi * ((p5 - p7) +
          (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1 + ((7 ^ m1 - a7 : ℕ) : ℝ) / (7 : ℝ) ^ m1))) -
          ((u * 3 ^ k0 : ℕ) : ℤ) * (2 * Real.pi) := by
      rw [Nat.cast_sub (le_of_lt ha7), Nat.cast_pow, Nat.cast_ofNat]
      push_cast
      field_simp
      ring
    rw [hadd_arg] at h1
    rw [hsub_arg, Real.cos_sub_int_mul_two_pi] at h2
    linarith
  simp_rw [hprod_cos, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb1 := abs_sum_lowDigitsSet_three_cos_moduli_shift_le (k0 := k0) (N := N) hscale ha5 ha7 (Or.inr ha7_ne) (p5 + p7)
  have ha7' : 7 ^ m1 - a7 < 7 ^ m1 := Nat.sub_lt (by omega) (by omega)
  have ha7'_ne : 7 ^ m1 - a7 ≠ 0 := by omega
  have hb2 := abs_sum_lowDigitsSet_three_cos_moduli_shift_le (k0 := k0) (N := N) hscale ha5 ha7' (Or.inr ha7'_ne) (p5 - p7)
  have htri := abs_add_le
    ((1 / 2 : ℝ) * ∑ u ∈ LowDigitsSet 3 (N * w),
      Real.cos (2 * Real.pi * ((p5 + p7) + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1 + (a7 : ℝ) / (7 : ℝ) ^ m1)))))
    ((1 / 2 : ℝ) * ∑ u ∈ LowDigitsSet 3 (N * w),
      Real.cos (2 * Real.pi * ((p5 - p7) + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a5 : ℝ) / (5 : ℝ) ^ l1 + ((7 ^ m1 - a7 : ℕ) : ℝ) / (7 : ℝ) ^ m1)))))
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
  linarith

/-- Shifted 1D Fejér equidistribution bound for `fejerLocalFactor 5 l0 l1 (n0 + u * 3^k0)`. -/
theorem abs_sum_fejerLocalFactor_five_shift_sub_one_le {k0 l0 l1 w N : ℕ}
    (hl : l0 ≤ l1) (hscale : 5 ^ l1 ≤ 3 ^ w) (n0 : ℕ) :
    |∑ u ∈ LowDigitsSet 3 (N * w), (fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) - 1)| ≤
      ((5 : ℝ) ^ (l1 - l0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  have h5_3 : (3 : ℕ) ≤ 5 := by decide
  have h5_odd : Odd 5 := by decide
  have h5_pos : (0 : ℕ) < 5 := by decide
  have hrew : ∀ u : ℕ, fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) - 1 =
      (1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0)) *
        ∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ (Finset.range (5 ^ l1)).erase 0,
          fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) :=
    fun u => fejerLocalFactor_sub_one_eq h5_3 h5_odd hl (n0 + u * 3 ^ k0)
  simp_rw [hrew, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := LowDigitsSet 3 (N * w))]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hterm : ∀ v ∈ LowDigitsSet 5 (l1 - l0),
      |∑ a ∈ (Finset.range (5 ^ l1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
          Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1)| ≤
      ((5 : ℝ) ^ (l1 - l0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
    intro v _
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ a ∈ (Finset.range (5 ^ l1)).erase 0,
          |∑ u ∈ LowDigitsSet 3 (N * w),
            fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
              Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1)|
        ≤ ∑ a ∈ (Finset.range (5 ^ l1)).erase 0,
            fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.mem_erase, Finset.mem_range] at ha
          rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (fejerKernel_nonneg _ _)]
          apply mul_le_mul_of_nonneg_left _ (fejerKernel_nonneg _ _)
          have hcos_arg : ∀ u : ℕ,
              2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1 =
              2 * Real.pi * (((a : ℝ) * (((n0 : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) +
                (u : ℝ) * ((3 : ℝ) ^ k0 * ((a : ℝ) / (5 : ℝ) ^ l1 + (0 : ℕ) / (7 : ℝ) ^ 0))) := by
            intro u
            push_cast
            ring
          simp_rw [hcos_arg]
          exact abs_sum_lowDigitsSet_three_cos_moduli_shift_le (k0 := k0) (m1 := 0) (a7 := 0) (N := N)
            (by simpa using hscale) ha.2 (by decide) (Or.inl ha.1) _
      _ = ((5 : ℝ) ^ (l1 - l0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          have hfk := sum_erase_zero_fejerKernel_pow_eq h5_pos hl
          push_cast at hfk
          rw [← Finset.sum_mul, hfk]
  have hsum_v :
      |∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ (Finset.range (5 ^ l1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
          Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1)| ≤
      (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) * (((5 : ℝ) ^ (l1 - l0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, card_lowDigitsSet h5_3 h5_odd (l1 - l0), nsmul_eq_mul, Nat.cast_pow]
  have hr_pos : (0 : ℝ) < (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) := by positivity
  calc 1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
        |∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ (Finset.range (5 ^ l1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
          fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1)|
      ≤ 1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
          ((((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
            (((5 : ℝ) ^ (l1 - l0) - 1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N))) :=
        mul_le_mul_of_nonneg_left hsum_v (by positivity)
    _ = ((5 : ℝ) ^ (l1 - l0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hr_pos), one_mul, mul_assoc]

/-- Shifted bound on `fejerLocalFactor 5 l0 l1 (n0 + u * 3^k0)` twisted by a non-zero base-7 cosine mode. -/
theorem abs_sum_fejerLocalFactor_five_mul_cos_seven_shift_le {k0 l0 l1 m1 w N a7 : ℕ}
    (hl : l0 ≤ l1) (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (ha7 : a7 < 7 ^ m1)
    (ha7_ne : a7 ≠ 0) (n0 : ℕ) (p7 : ℝ) :
    |∑ u ∈ LowDigitsSet 3 (N * w),
      fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) *
        Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1))))| ≤
      (5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  have h5_3 : (3 : ℕ) ≤ 5 := by decide
  have h5_odd : Odd 5 := by decide
  have h5_pos : (0 : ℕ) < 5 := by decide
  have hrew : ∀ u : ℕ, fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) *
        Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1)))) =
      (1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0)) *
        ∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ Finset.range (5 ^ l1),
          fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
            (Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) *
              Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1))))) := by
    intro u
    rw [fejerLocalFactor_eq_sum_fejerKernel_cos h5_pos hl (n0 + u * 3 ^ k0), mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring_nf
  simp_rw [hrew, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := LowDigitsSet 3 (N * w))]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hterm : ∀ v ∈ LowDigitsSet 5 (l1 - l0),
      |∑ a ∈ Finset.range (5 ^ l1), ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
          (Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1)))))| ≤
      (5 : ℝ) ^ (l1 - l0) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
    intro v _
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ a ∈ Finset.range (5 ^ l1),
          |∑ u ∈ LowDigitsSet 3 (N * w),
            fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
              (Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) *
                Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1)))))|
        ≤ ∑ a ∈ Finset.range (5 ^ l1),
            fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.mem_range] at ha
          rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (fejerKernel_nonneg _ _)]
          apply mul_le_mul_of_nonneg_left _ (fejerKernel_nonneg _ _)
          have hcos_arg : ∀ u : ℕ,
              2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1 =
              2 * Real.pi * (((a : ℝ) * (((n0 : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) +
                (u : ℝ) * ((3 : ℝ) ^ k0 * ((a : ℝ) / (5 : ℝ) ^ l1))) := by
            intro u
            push_cast
            ring
          simp_rw [hcos_arg]
          exact abs_sum_lowDigitsSet_three_cos_mul_cos_moduli_shift_le (k0 := k0) (N := N) hscale ha ha7 ha7_ne _ p7
      _ = (5 : ℝ) ^ (l1 - l0) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          have hfk := sum_range_fejerKernel_pow_eq h5_pos hl
          push_cast at hfk
          rw [← Finset.sum_mul, hfk]
  have hsum_v :
      |∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ Finset.range (5 ^ l1), ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
          (Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) *
            Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1)))))| ≤
      (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) * ((5 : ℝ) ^ (l1 - l0) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, card_lowDigitsSet h5_3 h5_odd (l1 - l0), nsmul_eq_mul, Nat.cast_pow]
  have hr_pos : (0 : ℝ) < (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) := by positivity
  calc 1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
        |∑ v ∈ LowDigitsSet 5 (l1 - l0), ∑ a ∈ Finset.range (5 ^ l1), ∑ u ∈ LowDigitsSet 3 (N * w),
          fejerKernel (5 ^ l0) ((a : ℝ) / (5 : ℝ) ^ l1) *
            (Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 5 ^ l0 : ℤ) : ℤ) : ℝ) / (5 : ℝ) ^ l1) *
              Real.cos (2 * Real.pi * (p7 + (u : ℝ) * ((3 : ℝ) ^ k0 * ((a7 : ℝ) / (7 : ℝ) ^ m1)))))|
      ≤ 1 / (((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
          ((((5 + 1) / 2 : ℕ) : ℝ) ^ (l1 - l0) *
            ((5 : ℝ) ^ (l1 - l0) * ((2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N))) :=
        mul_le_mul_of_nonneg_left hsum_v (by positivity)
    _ = (5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hr_pos), one_mul, mul_assoc]

/-- Shifted bound on `fejerLocalFactor 5 l0 l1 * (fejerLocalFactor 7 m0 m1 - 1)` for `n0 + u * 3^k0`. -/
theorem abs_sum_fejerLocalFactor_five_mul_seven_shift_sub_one_aux {k0 l0 l1 m0 m1 w N : ℕ}
    (hl : l0 ≤ l1) (hm : m0 ≤ m1) (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (n0 : ℕ) :
    |∑ u ∈ LowDigitsSet 3 (N * w),
      fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) * (fejerLocalFactor 7 m0 m1 (n0 + u * 3 ^ k0) - 1)| ≤
      (5 : ℝ) ^ (l1 - l0) * ((7 : ℝ) ^ (m1 - m0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  have h7_3 : (3 : ℕ) ≤ 7 := by decide
  have h7_odd : Odd 7 := by decide
  have h7_pos : (0 : ℕ) < 7 := by decide
  have hrew : ∀ u : ℕ, fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) * (fejerLocalFactor 7 m0 m1 (n0 + u * 3 ^ k0) - 1) =
      (1 / (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0)) *
        ∑ v ∈ LowDigitsSet 7 (m1 - m0), ∑ a ∈ (Finset.range (7 ^ m1)).erase 0,
          fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
            (fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) *
              Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1)) := by
    intro u
    rw [fejerLocalFactor_sub_one_eq h7_3 h7_odd hm (n0 + u * 3 ^ k0), ← mul_assoc,
        mul_comm (fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0)), mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring_nf
  simp_rw [hrew, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := LowDigitsSet 3 (N * w))]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hterm : ∀ v ∈ LowDigitsSet 7 (m1 - m0),
      |∑ a ∈ (Finset.range (7 ^ m1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
          (fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1))| ≤
      ((7 : ℝ) ^ (m1 - m0) - 1) * ((5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
    intro v _
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ a ∈ (Finset.range (7 ^ m1)).erase 0,
          |∑ u ∈ LowDigitsSet 3 (N * w),
            fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
              (fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) *
                Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1))|
        ≤ ∑ a ∈ (Finset.range (7 ^ m1)).erase 0,
            fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
              ((5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.mem_erase, Finset.mem_range] at ha
          rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (fejerKernel_nonneg _ _)]
          apply mul_le_mul_of_nonneg_left _ (fejerKernel_nonneg _ _)
          have hcos_arg : ∀ u : ℕ,
              2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1 =
              2 * Real.pi * (((a : ℝ) * (((n0 : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1) +
                (u : ℝ) * ((3 : ℝ) ^ k0 * ((a : ℝ) / (7 : ℝ) ^ m1))) := by
            intro u
            push_cast
            ring
          simp_rw [hcos_arg]
          exact abs_sum_fejerLocalFactor_five_mul_cos_seven_shift_le (k0 := k0) (N := N) hl hscale ha.2 ha.1 n0 _
      _ = ((7 : ℝ) ^ (m1 - m0) - 1) * ((5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N) := by
          have hfk := sum_erase_zero_fejerKernel_pow_eq h7_pos hm
          push_cast at hfk
          rw [← Finset.sum_mul, hfk]
  have hsum_v :
      |∑ v ∈ LowDigitsSet 7 (m1 - m0), ∑ a ∈ (Finset.range (7 ^ m1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
        fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
          (fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) *
            Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1))| ≤
      (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) *
        (((7 : ℝ) ^ (m1 - m0) - 1) * ((5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, card_lowDigitsSet h7_3 h7_odd (m1 - m0), nsmul_eq_mul, Nat.cast_pow]
  have hr_pos : (0 : ℝ) < (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) := by positivity
  calc 1 / (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) *
        |∑ v ∈ LowDigitsSet 7 (m1 - m0), ∑ a ∈ (Finset.range (7 ^ m1)).erase 0, ∑ u ∈ LowDigitsSet 3 (N * w),
          fejerKernel (7 ^ m0) ((a : ℝ) / (7 : ℝ) ^ m1) *
            (fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) *
              Real.cos (2 * Real.pi * (a : ℝ) * ((((n0 + u * 3 ^ k0 : ℕ) : ℤ) - (v * 7 ^ m0 : ℤ) : ℤ) : ℝ) / (7 : ℝ) ^ m1))|
      ≤ 1 / (((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) *
          ((((7 + 1) / 2 : ℕ) : ℝ) ^ (m1 - m0) *
            (((7 : ℝ) ^ (m1 - m0) - 1) * ((5 : ℝ) ^ (l1 - l0) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N))) :=
        mul_le_mul_of_nonneg_left hsum_v (by positivity)
    _ = (5 : ℝ) ^ (l1 - l0) * ((7 : ℝ) ^ (m1 - m0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hr_pos), one_mul]
        ring

/-- **Shifted Joint 2D Fejér Equidistribution Theorem**:
Whenever `5^l1 * 7^m1 ≤ 3^w`, `fejerLocalFactor 5 l0 l1 (n0 + u * 3^k0) * fejerLocalFactor 7 m0 m1 (n0 + u * 3^k0)`
equidistributes to `1` across `u ∈ LowDigitsSet 3 (N * w)`. -/
theorem abs_sum_fejerLocalFactor_five_mul_seven_shift_sub_one_le {k0 l0 l1 m0 m1 w N : ℕ}
    (hl : l0 ≤ l1) (hm : m0 ≤ m1) (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (n0 : ℕ) :
    |∑ u ∈ LowDigitsSet 3 (N * w),
      (fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) * fejerLocalFactor 7 m0 m1 (n0 + u * 3 ^ k0) - 1)| ≤
      ((5 : ℝ) ^ (l1 - l0) * (7 : ℝ) ^ (m1 - m0) - 1) * (2 : ℝ) ^ (N * w) * (7 / 8 : ℝ) ^ N := by
  have hsplit : ∀ u : ℕ,
      fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) * fejerLocalFactor 7 m0 m1 (n0 + u * 3 ^ k0) - 1 =
      fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) * (fejerLocalFactor 7 m0 m1 (n0 + u * 3 ^ k0) - 1) +
        (fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) - 1) := fun u => by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hscale5 : 5 ^ l1 ≤ 3 ^ w := by
    have h7_pos : 0 < 7 ^ m1 := pow_pos (by decide) m1
    exact le_trans (Nat.le_mul_of_pos_right _ h7_pos) hscale
  have h1 := abs_sum_fejerLocalFactor_five_mul_seven_shift_sub_one_aux (k0 := k0) (N := N) hl hm hscale n0
  have h2 := abs_sum_fejerLocalFactor_five_shift_sub_one_le (k0 := k0) (N := N) hl hscale5 n0
  have htri := abs_add_le
    (∑ u ∈ LowDigitsSet 3 (N * w), fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) * (fejerLocalFactor 7 m0 m1 (n0 + u * 3 ^ k0) - 1))
    (∑ u ∈ LowDigitsSet 3 (N * w), (fejerLocalFactor 5 l0 l1 (n0 + u * 3 ^ k0) - 1))
  linarith

/-- **Two-Scale Block Equidistribution Theorem**:
Combining physical-space Lipschitz continuity on `LowDigitsSet 3 k0` with Fourier-Fejér
equidistribution on `LowDigitsSet 3 (N * w)` yields equidistribution over `LowDigitsSet 3 (k0 + N * w)`. -/
theorem abs_sum_fejerLocalFactor_five_mul_seven_two_scale_sub_one_le {k0 l0 l1 m0 m1 w N : ℕ}
    (hl : l0 ≤ l1) (hm : m0 ≤ m1) (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (n0 : ℕ) :
    |∑ z ∈ LowDigitsSet 3 (k0 + N * w),
      (fejerLocalFactor 5 l0 l1 (n0 + z) * fejerLocalFactor 7 m0 m1 (n0 + z) - 1)| ≤
      (2 : ℝ) ^ (k0 + N * w) *
        (((5 / 3 : ℝ) ^ (l1 - l0) * (7 / 4 : ℝ) ^ (m1 - m0)) *
          ((3 : ℝ) ^ k0 / (5 : ℝ) ^ l0 + (3 : ℝ) ^ k0 / (7 : ℝ) ^ m0) +
          ((5 : ℝ) ^ (l1 - l0) * (7 : ℝ) ^ (m1 - m0) - 1) * (7 / 8 : ℝ) ^ N) := by
  have h3_3 : (3 : ℕ) ≤ 3 := by decide
  have h3_odd : Odd 3 := by decide
  have h32 : (((3 + 1) / 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [sum_lowDigitsSet_three_add k0 (N * w), Finset.sum_comm]
  have hsplit : ∀ u0 ∈ LowDigitsSet 3 k0, ∀ u1 ∈ LowDigitsSet 3 (N * w),
      fejerLocalFactor 5 l0 l1 (n0 + (u1 * 3 ^ k0 + u0)) *
        fejerLocalFactor 7 m0 m1 (n0 + (u1 * 3 ^ k0 + u0)) - 1 =
      (fejerLocalFactor 5 l0 l1 (n0 + u1 * 3 ^ k0 + u0) *
        fejerLocalFactor 7 m0 m1 (n0 + u1 * 3 ^ k0 + u0) -
       fejerLocalFactor 5 l0 l1 (n0 + u1 * 3 ^ k0) *
        fejerLocalFactor 7 m0 m1 (n0 + u1 * 3 ^ k0)) +
      (fejerLocalFactor 5 l0 l1 (n0 + u1 * 3 ^ k0) *
        fejerLocalFactor 7 m0 m1 (n0 + u1 * 3 ^ k0) - 1) := by
    intro u0 _ u1 _
    have hadd : n0 + (u1 * 3 ^ k0 + u0) = n0 + u1 * 3 ^ k0 + u0 := by omega
    rw [hadd]
    ring
  have hterm : ∀ u0 ∈ LowDigitsSet 3 k0,
      |∑ u1 ∈ LowDigitsSet 3 (N * w),
        (fejerLocalFactor 5 l0 l1 (n0 + (u1 * 3 ^ k0 + u0)) *
          fejerLocalFactor 7 m0 m1 (n0 + (u1 * 3 ^ k0 + u0)) - 1)| ≤
      (2 : ℝ) ^ (N * w) *
        (((5 / 3 : ℝ) ^ (l1 - l0) * (7 / 4 : ℝ) ^ (m1 - m0)) *
          ((3 : ℝ) ^ k0 / (5 : ℝ) ^ l0 + (3 : ℝ) ^ k0 / (7 : ℝ) ^ m0) +
          ((5 : ℝ) ^ (l1 - l0) * (7 : ℝ) ^ (m1 - m0) - 1) * (7 / 8 : ℝ) ^ N) := by
    intro u0 hu0
    have hu0_lt : (u0 : ℝ) ≤ (3 : ℝ) ^ k0 := by
      rw [mem_lowDigitsSet] at hu0
      exact_mod_cast le_of_lt hu0.1
    rw [Finset.sum_congr rfl (hsplit u0 hu0), Finset.sum_add_distrib]
    have hlip_sum :
        |∑ u1 ∈ LowDigitsSet 3 (N * w),
          (fejerLocalFactor 5 l0 l1 (n0 + u1 * 3 ^ k0 + u0) *
            fejerLocalFactor 7 m0 m1 (n0 + u1 * 3 ^ k0 + u0) -
           fejerLocalFactor 5 l0 l1 (n0 + u1 * 3 ^ k0) *
            fejerLocalFactor 7 m0 m1 (n0 + u1 * 3 ^ k0))| ≤
        (2 : ℝ) ^ (N * w) *
          (((5 / 3 : ℝ) ^ (l1 - l0) * (7 / 4 : ℝ) ^ (m1 - m0)) *
            ((3 : ℝ) ^ k0 / (5 : ℝ) ^ l0 + (3 : ℝ) ^ k0 / (7 : ℝ) ^ m0)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ u1 ∈ LowDigitsSet 3 (N * w),
            |fejerLocalFactor 5 l0 l1 (n0 + u1 * 3 ^ k0 + u0) *
              fejerLocalFactor 7 m0 m1 (n0 + u1 * 3 ^ k0 + u0) -
             fejerLocalFactor 5 l0 l1 (n0 + u1 * 3 ^ k0) *
              fejerLocalFactor 7 m0 m1 (n0 + u1 * 3 ^ k0)|
          ≤ ∑ _u1 ∈ LowDigitsSet 3 (N * w),
              ((5 / 3 : ℝ) ^ (l1 - l0) * (7 / 4 : ℝ) ^ (m1 - m0)) *
                ((3 : ℝ) ^ k0 / (5 : ℝ) ^ l0 + (3 : ℝ) ^ k0 / (7 : ℝ) ^ m0) := by
            apply Finset.sum_le_sum
            intro u1 _
            refine le_trans (abs_fejerLocalFactor_five_mul_seven_add_sub_le l0 l1 m0 m1 (n0 + u1 * 3 ^ k0) u0) ?_
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact add_le_add (div_le_div_of_nonneg_right hu0_lt (by positivity))
              (div_le_div_of_nonneg_right hu0_lt (by positivity))
        _ = (2 : ℝ) ^ (N * w) *
              (((5 / 3 : ℝ) ^ (l1 - l0) * (7 / 4 : ℝ) ^ (m1 - m0)) *
                ((3 : ℝ) ^ k0 / (5 : ℝ) ^ l0 + (3 : ℝ) ^ k0 / (7 : ℝ) ^ m0)) := by
            rw [Finset.sum_const, card_lowDigitsSet h3_3 h3_odd (N * w), nsmul_eq_mul, Nat.cast_pow, h32]
    have hfour := abs_sum_fejerLocalFactor_five_mul_seven_shift_sub_one_le (k0 := k0) (N := N) hl hm hscale n0
    have htri := abs_add_le
      (∑ u1 ∈ LowDigitsSet 3 (N * w),
        (fejerLocalFactor 5 l0 l1 (n0 + u1 * 3 ^ k0 + u0) *
          fejerLocalFactor 7 m0 m1 (n0 + u1 * 3 ^ k0 + u0) -
         fejerLocalFactor 5 l0 l1 (n0 + u1 * 3 ^ k0) *
          fejerLocalFactor 7 m0 m1 (n0 + u1 * 3 ^ k0)))
      (∑ u1 ∈ LowDigitsSet 3 (N * w),
        (fejerLocalFactor 5 l0 l1 (n0 + u1 * 3 ^ k0) *
          fejerLocalFactor 7 m0 m1 (n0 + u1 * 3 ^ k0) - 1))
    linarith
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, card_lowDigitsSet h3_3 h3_odd k0, nsmul_eq_mul, Nat.cast_pow, h32, pow_add]
  linarith

/-- Lower bound corollary of `abs_sum_fejerLocalFactor_five_mul_seven_two_scale_sub_one_le`. -/
theorem sum_fejerLocalFactor_five_mul_seven_two_scale_ge {k0 l0 l1 m0 m1 w N : ℕ}
    (hl : l0 ≤ l1) (hm : m0 ≤ m1) (hscale : 5 ^ l1 * 7 ^ m1 ≤ 3 ^ w) (n0 : ℕ) :
    (2 : ℝ) ^ (k0 + N * w) *
      (1 - (((5 / 3 : ℝ) ^ (l1 - l0) * (7 / 4 : ℝ) ^ (m1 - m0)) *
        ((3 : ℝ) ^ k0 / (5 : ℝ) ^ l0 + (3 : ℝ) ^ k0 / (7 : ℝ) ^ m0) +
        ((5 : ℝ) ^ (l1 - l0) * (7 : ℝ) ^ (m1 - m0) - 1) * (7 / 8 : ℝ) ^ N)) ≤
      ∑ z ∈ LowDigitsSet 3 (k0 + N * w),
        fejerLocalFactor 5 l0 l1 (n0 + z) * fejerLocalFactor 7 m0 m1 (n0 + z) := by
  have h3_3 : (3 : ℕ) ≤ 3 := by decide
  have h3_odd : Odd 3 := by decide
  have h32 : (((3 + 1) / 2 : ℕ) : ℝ) = 2 := by norm_num
  have habs := (abs_le.mp (abs_sum_fejerLocalFactor_five_mul_seven_two_scale_sub_one_le
    (k0 := k0) (N := N) hl hm hscale n0)).1
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_lowDigitsSet h3_3 h3_odd (k0 + N * w),
      nsmul_eq_mul, mul_one, Nat.cast_pow, h32] at habs
  linarith

open Classical in
/-- Exact two-step factorization of `fejerDensity b l0 x` across `l0 < l1 ≤ l2` via `Smax = b ^ l0 - 1`. -/
theorem fejerDensity_split_two_step {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b)
    {l0 l1 l2 : ℕ} (hl01 : l0 < l1) (hl12 : l1 ≤ l2) (x : ℕ) :
    fejerDensity b l0 x =
      cylDensity b l2 (x + (b ^ l0 - 1)) *
        ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l2 - l1) *
        (if ((x + (b ^ l0 - 1)) / b ^ l1) % b ^ (l2 - l1) ∈ LowDigitsSet b (l2 - l1) then 1 else 0) *
        fejerLocalFactor b l0 l1 x := by
  have hS : 2 * (b ^ l0 - 1) + b ^ l0 ≤ b ^ l1 := by
    calc 2 * (b ^ l0 - 1) + b ^ l0 ≤ 3 * b ^ l0 := by omega
      _ ≤ b * b ^ l0 := Nat.mul_le_mul_right (b ^ l0) hb3
      _ = b ^ (l0 + 1) := (pow_succ' b l0).symm
      _ ≤ b ^ l1 := Nat.pow_le_pow_right (by omega) hl01
  have hs : 0 + b ^ l0 ≤ (b ^ l0 - 1) + 1 := by
    have : 0 < b ^ l0 := pow_pos (by omega) l0
    omega
  have h1 := fejerDensity_split_shift_local hb3 hbodd (le_of_lt hl01) hS x hs
  rw [add_zero] at h1
  rw [h1, cylDensity_split (by omega) hl12 (x + (b ^ l0 - 1))]

/-- Half-cylinder carry-free division invariance: if `2 * Smax + b^l0 ≤ b^l1`, `s ≤ Smax`, and
`((n + s) / b^l0) % b^(l1 - l0) ∈ LowDigitsSet b (l1 - l0)`, then `(n + s) / b^l1 = (n + Smax) / b^l1`. -/
theorem div_eq_of_mem_lowDigitsSet_shift {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b)
    {l0 l1 : ℕ} (hl : l0 ≤ l1) {Smax : ℕ} (hS : 2 * Smax + b ^ l0 ≤ b ^ l1)
    (n : ℕ) {s : ℕ} (hs : s ≤ Smax)
    (hmem : ((n + s) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0)) :
    (n + s) / b ^ l1 = (n + Smax) / b ^ l1 := by
  by_contra hdiv
  rw [mem_lowDigitsSet] at hmem
  have hhalf := lowDigits_le_half_pow hb3 hbodd (l1 - l0) _ hmem.1 hmem.2
  have hle_div : (n + s) / b ^ l1 < (n + Smax) / b ^ l1 := by
    have : (n + s) / b ^ l1 ≤ (n + Smax) / b ^ l1 := Nat.div_le_div_right (by omega)
    omega
  have hmul : ((n + s) / b ^ l1 + 1) * b ^ l1 ≤ n + Smax :=
    (Nat.le_div_iff_mul_le (pow_pos (by omega) l1)).mp hle_div
  have hmod_ge : b ^ l1 + s ≤ (n + s) % b ^ l1 + Smax := by
    have := Nat.div_add_mod (n + s) (b ^ l1)
    nlinarith
  have hpow : b ^ l1 = b ^ l0 * b ^ (l1 - l0) := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  have hq : ((n + s) / b ^ l0) % b ^ (l1 - l0) = ((n + s) % b ^ l1) / b ^ l0 := by
    rw [hpow, Nat.mod_mul_right_div_self]
  have hrem : (n + s) % b ^ l1 < b ^ l0 * (((n + s) / b ^ l0) % b ^ (l1 - l0) + 1) := by
    rw [hq]
    have hpos0 : 0 < b ^ l0 := pow_pos (by omega) l0
    have := Nat.div_add_mod ((n + s) % b ^ l1) (b ^ l0)
    have := Nat.mod_lt ((n + s) % b ^ l1) hpos0
    linarith
  have hhalf0 : b ^ l0 * (2 * (((n + s) / b ^ l0) % b ^ (l1 - l0)) + 1) ≤ b ^ l1 := by
    rw [hpow]
    exact Nat.mul_le_mul_left (b ^ l0) hhalf
  nlinarith

/-- Block decomposition of `mem_lowDigitsSet` for `z % b^(k1 + k2)`. -/
theorem mod_mem_lowDigitsSet_add_iff {b : ℕ} (hb2 : 2 ≤ b) (k1 k2 z : ℕ) :
    z % b ^ (k1 + k2) ∈ LowDigitsSet b (k1 + k2) ↔
      z % b ^ k1 ∈ LowDigitsSet b k1 ∧ (z / b ^ k1) % b ^ k2 ∈ LowDigitsSet b k2 := by
  have hb0 : 0 < b := by omega
  have h1 : 0 < b ^ k1 := pow_pos hb0 k1
  have h2 : 0 < b ^ k2 := pow_pos hb0 k2
  have h12 : 0 < b ^ (k1 + k2) := pow_pos hb0 (k1 + k2)
  rw [mem_lowDigitsSet, mem_lowDigitsSet, mem_lowDigitsSet]
  simp only [Nat.mod_lt _ h1, Nat.mod_lt _ h2, Nat.mod_lt _ h12, true_and]
  have hdvd : b ^ k1 ∣ b ^ (k1 + k2) := ⟨b ^ k2, pow_add b k1 k2⟩
  have hdiv : z % b ^ (k1 + k2) / b ^ k1 = (z / b ^ k1) % b ^ k2 := by
    rw [pow_add, Nat.mod_mul_right_div_self]
  rw [lowDigits_mod_and_div_iff hb2 k1 (z % b ^ (k1 + k2)), Nat.mod_mod_of_dvd z hdvd, hdiv]

open Classical in
/-- Exact carry-free factorization of `fejerLocalFactor b l0 l2 (n + s)` across `l0 ≤ l1 ≤ l2`. -/
theorem fejerLocalFactor_split_shift {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b)
    {l0 l1 l2 : ℕ} (hl01 : l0 ≤ l1) (hl12 : l1 ≤ l2)
    {Smax : ℕ} (hS : 2 * Smax + b ^ l0 ≤ b ^ l1)
    (n : ℕ) {s : ℕ} (hs : s + b ^ l0 ≤ Smax + 1) :
    fejerLocalFactor b l0 l2 (n + s) =
      ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l2 - l1) *
        (if ((n + Smax) / b ^ l1) % b ^ (l2 - l1) ∈ LowDigitsSet b (l2 - l1) then 1 else 0) *
        fejerLocalFactor b l0 l1 (n + s) := by
  unfold fejerLocalFactor
  have hsub : l2 - l0 = (l1 - l0) + (l2 - l1) := by omega
  have hcongr : ∀ r ∈ Finset.range (b ^ l0),
      (if ((n + s + r) / b ^ l0) % b ^ (l2 - l0) ∈ LowDigitsSet b (l2 - l0) then (1 : ℝ) else 0) =
      (if ((n + Smax) / b ^ l1) % b ^ (l2 - l1) ∈ LowDigitsSet b (l2 - l1) then (1 : ℝ) else 0) *
        (if ((n + s + r) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then (1 : ℝ) else 0) := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [hsub, mod_mem_lowDigitsSet_add_iff (by omega) (l1 - l0) (l2 - l1)]
    have hdiv_eq : (n + s + r) / b ^ l0 / b ^ (l1 - l0) = (n + s + r) / b ^ l1 := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hl01]
    rw [hdiv_eq]
    by_cases hmem1 : ((n + s + r) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0)
    · have hsr : s + r ≤ Smax := by omega
      have hadd : n + s + r = n + (s + r) := by omega
      have hdiv := div_eq_of_mem_lowDigitsSet_shift hb3 hbodd hl01 hS n hsr (by rwa [← hadd])
      rw [← hadd] at hdiv
      simp [hmem1, hdiv]
    · simp [hmem1]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hsub, pow_add]
  ring

end Erdos376
