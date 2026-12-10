import Submission.E713.Mild
import Submission.E713.Lower

/-! # Consequences of a power law for the extremal number of `J`

The mild upper bounds detect the exponent from above. On the ternary orders the
lower bound, normalized by `n^(3/2)`, detects both the exponent from below and
the leading coefficient.
-/

namespace E713
open Asymptotics Filter SimpleGraph
open scoped Topology

private noncomputable def scaled (a : ℝ) (n : ℕ) : ℝ :=
  (extremalNumber n J : ℝ) / (n : ℝ) ^ a

private lemma scaled_limit {α c : ℝ}
    (he : IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n J : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ) ^ α)) : Tendsto (scaled α) atTop (𝓝 c) := by
  apply (he.div (IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ) ^ α))).symm.tendsto_nhds
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (mul_div_cancel_right₀ c (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne').symm

private lemma power_ratio_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a / (n : ℝ) ^ b) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub (Nat.cast_pos.mpr hn)]

private lemma exponent_le {α c : ℝ} (hc : 0 < c) (h : Tendsto (scaled α) atTop (𝓝 c)) :
    α ≤ 3 / 2 := by
  by_contra! hlt
  obtain ⟨b, hb, hba⟩ := exists_between hlt
  obtain ⟨C, _, hC⟩ := mild (b - 3 / 2) (sub_pos.mpr hb)
  rw [show 3 / 2 + (b - 3 / 2) = b by ring] at hC
  have hzero := (power_ratio_zero hba).const_mul C
  rw [mul_zero] at hzero
  apply hc.not_ge (le_of_tendsto_of_tendsto' h hzero ?_)
  intro n
  dsimp [scaled]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hC n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private def ternaryOrder (k : ℕ) : ℕ := 3 ^ (2 * k + 1)

private lemma ternaryOrder_atTop : Tendsto ternaryOrder atTop atTop := by
  apply StrictMono.tendsto_atTop
  intro i j hij
  exact Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega : 2 * i + 1 < 2 * j + 1)

private lemma three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num), Real.rpow_one]

/-- Dividing the ternary lower bound by `N^(3/2)` costs only `1/√N` in the coefficient. -/
private lemma ternary_scaled (k : ℕ) :
    Real.sqrt 3 - 1 / Real.sqrt (ternaryOrder k) ≤ 2 * scaled (3 / 2) (ternaryOrder k) := by
  let q : ℕ := 3 ^ (k + 1)
  have hq : 1 ≤ q := pow_pos (by decide : 0 < (3 : ℕ)) _
  have hN : 0 < (ternaryOrder k : ℝ) := by dsimp [ternaryOrder]; positivity
  have hs := Real.sqrt_pos.mpr hN
  have hsq : q ^ 2 = 3 * ternaryOrder k := by
    dsimp [q, ternaryOrder]
    rw [← pow_mul, mul_comm 3 _, ← pow_succ]
    congr 1
    omega
  have hsq' : (q : ℝ) ^ 2 = 3 * (ternaryOrder k : ℝ) := by exact_mod_cast hsq
  have hroot : (q : ℝ) = Real.sqrt 3 * Real.sqrt (ternaryOrder k) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), ← hsq', Real.sqrt_sq (Nat.cast_nonneg q)]
  have hnat : ternaryOrder k * (q - 1) ≤ 2 * extremalNumber (ternaryOrder k) J := lower k
  have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
  simp only [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one, Nat.cast_ofNat] at hreal
  rw [scaled, three_halves hN.le, ← mul_div_assoc, le_div_iff₀ (mul_pos hN hs)]
  calc
    _ = (ternaryOrder k : ℝ) * ((q : ℝ) - 1) := by rw [hroot]; field_simp
    _ ≤ _ := hreal

/-- On the ternary orders the error vanishes, so the limiting twice-edge coefficient is at least `√3`. -/
private lemma coefficient_bound {d : ℝ} (h : Tendsto (scaled (3 / 2)) atTop (𝓝 d)) :
    Real.sqrt 3 ≤ 2 * d := by
  have hN : Tendsto (fun k ↦ (ternaryOrder k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ternaryOrder_atTop
  have herror : Tendsto (fun k ↦ 1 / Real.sqrt (ternaryOrder k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hN)
  have hleft := herror.const_sub (Real.sqrt 3)
  rw [sub_zero] at hleft
  exact le_of_tendsto_of_tendsto' hleft ((h.comp ternaryOrder_atTop).const_mul 2) ternary_scaled

private lemma exponent_ge {α c : ℝ} (h : Tendsto (scaled α) atTop (𝓝 c)) : 3 / 2 ≤ α := by
  by_contra! hlt
  have hz := h.mul (power_ratio_zero hlt)
  rw [mul_zero] at hz
  have hzero : Tendsto (scaled (3 / 2)) atTop (𝓝 0) := by
    refine hz.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_div_cancel₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne'
  have := coefficient_bound hzero
  linarith [show 0 < Real.sqrt 3 by positivity]

/-- A power law entails a uniform `3/2` bound and the sharp asymptotic lower bound. -/
theorem consequences {α c : ℝ} (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (he : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n J : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    Bdd32 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (3 - ε) * (n : ℝ) ^ 3 ≤ (2 * (SimpleGraph.extremalNumber n J : ℝ)) ^ 2 := by
  have h := scaled_limit he
  have ha := (exponent_le hc h).antisymm (exponent_ge h)
  constructor
  · -- Absorb the finite exceptional positive orders into `C`; the denominator vanishes at zero.
    obtain ⟨C, hC, hbound⟩ := bound_of_isBigO_nat_atTop he.isBigO.of_const_mul_right
    refine ⟨C, hC, fun n ↦ ?_⟩
    rw [← ha]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hpos : 0 < α := zero_lt_one.trans_le hα.1
      rw [MildProof.extremal_zero, Nat.cast_zero, Real.zero_rpow hpos.ne', mul_zero]
    · have hp := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α
      simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hp.le] using
        hbound (x := n) hp.ne'
  · rw [ha] at h
    have hsq : 3 ≤ (2 * c) ^ 2 := calc
      3 = (Real.sqrt 3) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (coefficient_bound h) 2
    intro ε hε
    have hev := ((h.const_mul 2).pow 2).eventually_const_le (show 3 - ε < (2 * c) ^ 2 by linarith)
    filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hs : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
      rw [three_halves (Nat.cast_nonneg n), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    change 3 - ε ≤ (2 * scaled (3 / 2) n) ^ 2 at hn
    rw [scaled, ← mul_div_assoc, div_pow, hs] at hn
    exact (le_div_iff₀ (by positivity)).mp hn

end E713
