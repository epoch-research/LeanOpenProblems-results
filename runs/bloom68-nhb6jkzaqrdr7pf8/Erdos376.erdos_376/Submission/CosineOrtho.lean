import Submission.HalfCylinder
import Submission.Repulsion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real Cosine Orthogonality & Base-3 Riesz Product Bounds

This module proves:
1. Discrete cosine orthogonality on `ℤ / Qℤ` (`sum_range_cos_eq_if_dvd`).
2. Exact real factorization and Riesz product bound for cosine sums over `LowDigitsSet 3 K`
   (`abs_sum_lowDigitsSet_three_cos_le`).
3. Single-digit and multi-window cosine contraction (`abs_cos_pi_le_seven_eighths_of_not_clean`,
   `prod_abs_cos_multi_window_le`).
-/

namespace Erdos376

open Finset Real

/-- Telescoping sine-cosine identity:
`2 * sin α * cos (2 * a * α) = sin ((2 * a + 1) * α) - sin ((2 * a - 1) * α)`. -/
theorem two_mul_sin_mul_cos (α : ℝ) (a : ℕ) :
    2 * Real.sin α * Real.cos (2 * (a : ℝ) * α) =
      Real.sin ((2 * (a : ℝ) + 1) * α) - Real.sin ((2 * (a : ℝ) - 1) * α) := by
  have h1 : (2 * (a : ℝ) + 1) * α = 2 * (a : ℝ) * α + α := by ring
  have h2 : (2 * (a : ℝ) - 1) * α = 2 * (a : ℝ) * α - α := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

/-- Sum of `cos (2 * a * α)` over `a ∈ range Q` multiplied by `2 * sin α`. -/
theorem two_mul_sin_mul_sum_range_cos (Q : ℕ) (α : ℝ) :
    2 * Real.sin α * (∑ a ∈ Finset.range Q, Real.cos (2 * (a : ℝ) * α)) =
      Real.sin ((2 * (Q : ℝ) - 1) * α) + Real.sin α := by
  induction Q with
  | zero =>
    simp [Real.sin_neg]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, two_mul_sin_mul_cos]
    push_cast
    have h : (2 * ((n : ℝ) + 1) - 1) * α = (2 * (n : ℝ) + 1) * α := by ring
    rw [h]
    ring

open Classical in
/-- **Real Cosine Orthogonality on `ℤ / Qℤ`**:
For any `Q > 0` and `x : ℤ`, `∑ a ∈ range Q, cos (2 * π * a * x / Q)` equals `Q` if `Q ∣ x`
and `0` otherwise. -/
theorem sum_range_cos_eq_if_dvd {Q : ℕ} (hQ : 0 < Q) (x : ℤ) :
    (∑ a ∈ Finset.range Q, Real.cos (2 * Real.pi * (a : ℝ) * (x : ℝ) / (Q : ℝ))) =
      if (Q : ℤ) ∣ x then (Q : ℝ) else 0 := by
  have hQ_ne : (Q : ℝ) ≠ 0 := by positivity
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hterm : ∀ a ∈ Finset.range Q,
        Real.cos (2 * Real.pi * (a : ℝ) * (((Q : ℤ) * k : ℤ) : ℝ) / (Q : ℝ)) = 1 := by
      intro a _
      push_cast
      have harg : 2 * Real.pi * (a : ℝ) * ((Q : ℝ) * (k : ℝ)) / (Q : ℝ) =
          ((a * k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp [hQ_ne]
      rw [harg, Real.cos_int_mul_two_pi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]
  · set α := Real.pi * (x : ℝ) / (Q : ℝ) with hα
    have hsum := two_mul_sin_mul_sum_range_cos Q α
    have hcongr : (∑ a ∈ Finset.range Q, Real.cos (2 * Real.pi * (a : ℝ) * (x : ℝ) / (Q : ℝ))) =
        ∑ a ∈ Finset.range Q, Real.cos (2 * (a : ℝ) * α) := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      rw [hα]
      ring
    rw [hcongr]
    have hrhs : Real.sin ((2 * (Q : ℝ) - 1) * α) + Real.sin α = 0 := by
      have hangle : (2 * (Q : ℝ) - 1) * α = -α + (x : ℝ) * (2 * Real.pi) := by
        rw [hα]
        field_simp [hQ_ne]
        ring
      rw [hangle, Real.sin_add_int_mul_two_pi, Real.sin_neg, neg_add_cancel]
    rw [hrhs] at hsum
    have hsin_ne : Real.sin α ≠ 0 := by
      intro hsin
      rw [Real.sin_eq_zero_iff] at hsin
      obtain ⟨k, hk⟩ := hsin
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hxk : (x : ℝ) = (Q : ℝ) * (k : ℝ) := by
        rw [hα] at hk
        have hk2 : (k : ℝ) * Real.pi * (Q : ℝ) = Real.pi * (x : ℝ) := by
          rw [hk, div_mul_cancel₀ _ hQ_ne]
        nlinarith [Real.pi_pos]
      have hxk_int : x = (Q : ℤ) * k := by exact_mod_cast hxk
      exact hdvd ⟨k, hxk_int⟩
    have h2sin_ne : 2 * Real.sin α ≠ 0 := mul_ne_zero two_ne_zero hsin_ne
    exact (mul_eq_zero.mp hsum).resolve_left h2sin_ne

/-- Decomposition of a sum over `LowDigitsSet 3 (k + 1)` into two sums over `LowDigitsSet 3 k`. -/
theorem sum_lowDigitsSet_three_succ (k : ℕ) (f : ℕ → ℝ) :
    (∑ u ∈ LowDigitsSet 3 (k + 1), f u) =
      ∑ u ∈ LowDigitsSet 3 k, (f u + f (u + 3 ^ k)) := by
  have hb3 : 3 ≤ 3 := le_refl 3
  have hb2 : 2 ≤ 3 := by decide
  have hbk : 0 < 3 ^ k := pow_pos (by decide) k
  set S := LowDigitsSet 3 k ×ˢ Finset.range 2
  have hbij : Finset.image (fun p : ℕ × ℕ => p.1 + 3 ^ k * p.2) S = LowDigitsSet 3 (k + 1) := by
    ext n
    simp only [Finset.mem_image, S, Finset.mem_product, mem_lowDigitsSet,
      Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨u, d, ⟨⟨hu, hlu⟩, hd⟩, rfl⟩
      have hd_le : d ≤ (3 - 1) / 2 := by omega
      have hd_lt : d < 3 := by omega
      have hn_lt : u + 3 ^ k * d < 3 ^ (k + 1) := by
        rw [pow_succ]
        nlinarith
      have hld : LowDigits 3 d := by
        rw [lowDigits_iff_digitAt hb2]
        intro i
        rcases i with _ | i
        · simpa [digitAt, Nat.mod_eq_of_lt hd_lt] using hd_le
        · have hbpow : 3 ≤ 3 ^ (i + 1) := by
            simpa [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ i + 1)
          have : d / 3 ^ (i + 1) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hd_lt hbpow)
          simp [digitAt, this]
      exact ⟨hn_lt, (lowDigits_add_mul_pow_iff hb2 hu).mpr ⟨hlu, hld⟩⟩
    · rintro ⟨hn, hln⟩
      refine ⟨n % 3 ^ k, n / 3 ^ k, ⟨⟨Nat.mod_lt n hbk, ?_⟩, ?_⟩, Nat.mod_add_div n (3 ^ k)⟩
      · exact ((lowDigits_mod_and_div_iff hb2 k n).mp hln).1
      · have hdiv_lt : n / 3 ^ k < 3 := by
          rw [Nat.div_lt_iff_lt_mul hbk]
          simpa [pow_succ, Nat.mul_comm] using hn
        have hd0 := (lowDigits_iff_digitAt hb2).mp
          (((lowDigits_mod_and_div_iff hb2 k n).mp hln).2) 0
        simp only [digitAt, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hdiv_lt] at hd0
        omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + 3 ^ k * p.2) S := by
    rintro ⟨u1, d1⟩ h1 ⟨u2, d2⟩ h2 heq
    simp only [S, Finset.mem_coe, Finset.mem_product, mem_lowDigitsSet, Finset.mem_range] at h1 h2
    dsimp at heq
    have hdiv1 : (u1 + 3 ^ k * d1) / 3 ^ k = d1 := by
      rw [Nat.add_mul_div_left _ _ hbk, Nat.div_eq_of_lt h1.1.1, zero_add]
    have hdiv2 : (u2 + 3 ^ k * d2) / 3 ^ k = d2 := by
      rw [Nat.add_mul_div_left _ _ hbk, Nat.div_eq_of_lt h2.1.1, zero_add]
    have hd : d1 = d2 := by rw [← hdiv1, ← hdiv2, heq]
    subst hd
    ext <;> omega
  rw [← hbij, Finset.sum_image hinj, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Cosine sum-to-product identity:
`cos (2 * π * (φ + u * ξ)) + cos (2 * π * (φ + (u + 3^k) * ξ))`
`= 2 * cos (π * 3^k * ξ) * cos (2 * π * (φ + 3^k * ξ / 2 + u * ξ))`. -/
theorem cos_add_cos_shift (φ ξ : ℝ) (u k : ℕ) :
    Real.cos (2 * Real.pi * (φ + (u : ℝ) * ξ)) +
      Real.cos (2 * Real.pi * (φ + ((u + 3 ^ k : ℕ) : ℝ) * ξ)) =
    2 * Real.cos (Real.pi * (3 : ℝ) ^ k * ξ) *
      Real.cos (2 * Real.pi * ((φ + (3 : ℝ) ^ k * ξ / 2) + (u : ℝ) * ξ)) := by
  push_cast
  have h1 : 2 * Real.pi * (φ + (u : ℝ) * ξ) =
      2 * Real.pi * ((φ + (3 : ℝ) ^ k * ξ / 2) + (u : ℝ) * ξ) - Real.pi * (3 : ℝ) ^ k * ξ := by
    ring
  have h2 : 2 * Real.pi * (φ + ((u : ℝ) + (3 : ℝ) ^ k) * ξ) =
      2 * Real.pi * ((φ + (3 : ℝ) ^ k * ξ / 2) + (u : ℝ) * ξ) + Real.pi * (3 : ℝ) ^ k * ξ := by
    ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

/-- **Base-3 Riesz Product Bound on `LowDigitsSet 3 K`**:
For any phase `φ : ℝ` and frequency `ξ : ℝ`,
`|∑ u ∈ LowDigitsSet 3 K, cos (2 * π * (φ + u * ξ))| ≤ 2^K * ∏ j ∈ range K, |cos (π * 3^j * ξ)|`. -/
theorem abs_sum_lowDigitsSet_three_cos_le (K : ℕ) (ξ : ℝ) :
    ∀ φ : ℝ, |∑ u ∈ LowDigitsSet 3 K, Real.cos (2 * Real.pi * (φ + (u : ℝ) * ξ))| ≤
      (2 : ℝ) ^ K * ∏ j ∈ Finset.range K, |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)| := by
  induction K with
  | zero =>
    intro φ
    have hset : LowDigitsSet 3 0 = {0} := by
      ext n
      rw [mem_lowDigitsSet, pow_zero, Finset.mem_singleton]
      exact ⟨fun ⟨hn, _⟩ => by omega, fun h => by subst h; exact ⟨by omega, lowDigits_zero 3⟩⟩
    rw [hset]
    simp [Real.abs_cos_le_one]
  | succ k ih =>
    intro φ
    rw [sum_lowDigitsSet_three_succ]
    simp_rw [cos_add_cos_shift φ ξ _ k, ← Finset.mul_sum]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hih := ih (φ + (3 : ℝ) ^ k * ξ / 2)
    have hnonneg : 0 ≤ |Real.cos (Real.pi * (3 : ℝ) ^ k * ξ)| := abs_nonneg _
    calc 2 * |Real.cos (Real.pi * (3 : ℝ) ^ k * ξ)| *
          |∑ x ∈ LowDigitsSet 3 k, Real.cos (2 * Real.pi * (φ + (3 : ℝ) ^ k * ξ / 2 + (x : ℝ) * ξ))|
        ≤ 2 * |Real.cos (Real.pi * (3 : ℝ) ^ k * ξ)| *
          ((2 : ℝ) ^ k * ∏ j ∈ Finset.range k, |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)|) := by
            exact mul_le_mul_of_nonneg_left hih (by positivity)
      _ = (2 : ℝ) ^ (k + 1) * ∏ j ∈ Finset.range (k + 1), |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)| := by
            rw [pow_succ, Finset.prod_range_succ]
            ring

/-- Elementary bound `sqrt 3 / 2 ≤ 7 / 8`. -/
theorem sqrt_three_div_two_le_seven_eighths : Real.sqrt 3 / 2 ≤ (7 / 8 : ℝ) := by
  have h1 : Real.sqrt 3 ≤ (7 / 4 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- If `θ` has distance `≥ 1 / 6` to every integer `c : ℤ`, then `|cos (π * θ)| ≤ 7 / 8`. -/
theorem abs_cos_pi_le_of_not_clean {θ : ℝ}
    (h : ∀ c : ℤ, 1 / 6 ≤ |θ - (c : ℝ)|) :
    |Real.cos (Real.pi * θ)| ≤ 7 / 8 := by
  set c : ℤ := ⌊θ + 1 / 2⌋
  have hc_le : (c : ℝ) ≤ θ + 1 / 2 := Int.floor_le (θ + 1 / 2)
  have hc_gt : θ + 1 / 2 < (c : ℝ) + 1 := Int.lt_floor_add_one (θ + 1 / 2)
  have hge : (1 / 6 : ℝ) ≤ |θ - (c : ℝ)| := h c
  have hle : |θ - (c : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcos_shift : |Real.cos (Real.pi * θ)| = |Real.cos (Real.pi * (θ - (c : ℝ)))| := by
    have h1 : Real.pi * θ = Real.pi * (θ - (c : ℝ)) + (c : ℝ) * Real.pi := by ring
    rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have habs_arg : Real.cos (Real.pi * |θ - (c : ℝ)|) = |Real.cos (Real.pi * (θ - (c : ℝ)))| := by
    have hnonneg : 0 ≤ Real.cos (Real.pi * |θ - (c : ℝ)|) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · nlinarith [Real.pi_pos, abs_nonneg (θ - (c : ℝ))]
      · nlinarith [Real.pi_pos]
    rcases le_total 0 (θ - (c : ℝ)) with hpos | hneg
    · rw [abs_of_nonneg hpos, abs_of_nonneg (by rwa [abs_of_nonneg hpos] at hnonneg)]
    · rw [abs_of_nonpos hneg] at hnonneg ⊢
      have : Real.pi * -(θ - (c : ℝ)) = -(Real.pi * (θ - (c : ℝ))) := by ring
      rw [this, Real.cos_neg] at hnonneg ⊢
      exact (abs_of_nonneg hnonneg).symm
  rw [hcos_shift, ← habs_arg]
  have hmono : Real.cos (Real.pi * |θ - (c : ℝ)|) ≤ Real.cos (Real.pi / 6) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  rw [Real.cos_pi_div_six] at hmono
  exact le_trans hmono sqrt_three_div_two_le_seven_eighths

/-- On any window `[j0, j0 + b)` that is not clean for `ξ`, the product of `|cos (π * 3^j * ξ)|`
is at most `7 / 8`. -/
theorem prod_Ico_abs_cos_le_of_not_clean {j0 b : ℕ} {ξ : ℝ}
    (hnot : ¬ ∀ j, j0 ≤ j → j < j0 + b → ∃ c : ℤ, |(3 : ℝ) ^ j * ξ - (c : ℝ)| < 1 / 6) :
    (∏ j ∈ Finset.Ico j0 (j0 + b), |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)|) ≤ 7 / 8 := by
  push Not at hnot
  obtain ⟨j1, hj0, hj1, hnc⟩ := hnot
  have hj_mem : j1 ∈ Finset.Ico j0 (j0 + b) := Finset.mem_Ico.mpr ⟨hj0, hj1⟩
  rw [← Finset.mul_prod_erase _ _ hj_mem]
  have hj1_le : |Real.cos (Real.pi * (3 : ℝ) ^ j1 * ξ)| ≤ 7 / 8 := by
    rw [mul_assoc]
    exact abs_cos_pi_le_of_not_clean hnc
  have herase_le : (∏ x ∈ (Finset.Ico j0 (j0 + b)).erase j1,
      |Real.cos (Real.pi * (3 : ℝ) ^ x * ξ)|) ≤ 1 := by
    exact Finset.prod_le_one (fun x _ => abs_nonneg _) (fun x _ => Real.abs_cos_le_one _)
  have herase_nonneg : 0 ≤ ∏ x ∈ (Finset.Ico j0 (j0 + b)).erase j1,
      |Real.cos (Real.pi * (3 : ℝ) ^ x * ξ)| :=
    Finset.prod_nonneg (fun x _ => abs_nonneg _)
  nlinarith

/-- Product over `range (j0 + N * b)` bounded by product over `N` consecutive windows of length `b`. -/
theorem prod_range_abs_cos_le_prod_windows (j0 N b : ℕ) (ξ : ℝ) :
    (∏ j ∈ Finset.range (j0 + N * b), |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)|) ≤
      ∏ i ∈ Finset.range N,
        ∏ j ∈ Finset.Ico (j0 + i * b) (j0 + i * b + b), |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)| := by
  induction N with
  | zero =>
    simp only [Nat.zero_mul, add_zero, Finset.range_zero, Finset.prod_empty]
    exact Finset.prod_le_one (fun x _ => abs_nonneg _) (fun x _ => Real.abs_cos_le_one _)
  | succ n ih =>
    have hsplit : j0 + (n + 1) * b = (j0 + n * b) + b := by ring
    rw [hsplit, Finset.prod_range_add, Finset.prod_range_succ]
    have hIco : (∏ x ∈ Finset.range b, |Real.cos (Real.pi * (3 : ℝ) ^ (j0 + n * b + x) * ξ)|) =
        ∏ j ∈ Finset.Ico (j0 + n * b) (j0 + n * b + b), |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)| := by
      rw [Finset.prod_Ico_eq_prod_range]
      simp
    rw [hIco]
    exact mul_le_mul_of_nonneg_right ih (Finset.prod_nonneg fun x _ => abs_nonneg _)

open Classical in
/-- **Multi-Window Cosine Product Contraction**:
If among `N` windows `[j0 + i * b, j0 + i * b + b)` (`i < N`), at least `M` windows fail to be
clean for `ξ`, then `∏ j ∈ range (j0 + N * b), |cos (π * 3^j * ξ)| ≤ (7 / 8) ^ M`. -/
theorem prod_range_abs_cos_le_pow_of_bad_windows {j0 N b M : ℕ} {ξ : ℝ}
    (hbad : M ≤ ((Finset.range N).filter (fun i =>
      ¬ ∀ j, j0 + i * b ≤ j → j < j0 + i * b + b →
        ∃ c : ℤ, |(3 : ℝ) ^ j * ξ - (c : ℝ)| < 1 / 6)).card) :
    (∏ j ∈ Finset.range (j0 + N * b), |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)|) ≤
      (7 / 8 : ℝ) ^ M := by
  set P : ℕ → Prop := fun i =>
    ∀ j, j0 + i * b ≤ j → j < j0 + i * b + b → ∃ c : ℤ, |(3 : ℝ) ^ j * ξ - (c : ℝ)| < 1 / 6
  set F : ℕ → ℝ := fun i =>
    ∏ j ∈ Finset.Ico (j0 + i * b) (j0 + i * b + b), |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)|
  have h1 : (∏ j ∈ Finset.range (j0 + N * b), |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)|) ≤
      ∏ i ∈ Finset.range N, F i := prod_range_abs_cos_le_prod_windows j0 N b ξ
  have hF_nonneg : ∀ i, 0 ≤ F i := fun i => Finset.prod_nonneg fun j _ => abs_nonneg _
  have hF_le_one : ∀ i, F i ≤ 1 := fun i =>
    Finset.prod_le_one (fun j _ => abs_nonneg _) (fun j _ => Real.abs_cos_le_one _)
  have hF_bad : ∀ i ∈ (Finset.range N).filter (fun i => ¬ P i), F i ≤ 7 / 8 := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact prod_Ico_abs_cos_le_of_not_clean hi.2
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.range N) (fun i => ¬ P i) F).symm
  have hgood_le : (∏ i ∈ (Finset.range N).filter (fun i => ¬¬ P i), F i) ≤ 1 :=
    Finset.prod_le_one (fun i _ => hF_nonneg i) (fun i _ => hF_le_one i)
  have hbad_prod : (∏ i ∈ (Finset.range N).filter (fun i => ¬ P i), F i) ≤
      (7 / 8 : ℝ) ^ ((Finset.range N).filter (fun i => ¬ P i)).card := by
    calc (∏ i ∈ (Finset.range N).filter (fun i => ¬ P i), F i)
        ≤ ∏ _i ∈ (Finset.range N).filter (fun i => ¬ P i), (7 / 8 : ℝ) :=
          Finset.prod_le_prod (fun i _ => hF_nonneg i) hF_bad
      _ = (7 / 8 : ℝ) ^ ((Finset.range N).filter (fun i => ¬ P i)).card := by
          rw [Finset.prod_const]
  have hpow_mono : (7 / 8 : ℝ) ^ ((Finset.range N).filter (fun i => ¬ P i)).card ≤
      (7 / 8 : ℝ) ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hbad
  have hbad_nonneg : 0 ≤ ∏ i ∈ (Finset.range N).filter (fun i => ¬ P i), F i :=
    Finset.prod_nonneg (fun i _ => hF_nonneg i)
  calc (∏ j ∈ Finset.range (j0 + N * b), |Real.cos (Real.pi * (3 : ℝ) ^ j * ξ)|)
      ≤ ∏ i ∈ Finset.range N, F i := h1
    _ = (∏ i ∈ (Finset.range N).filter (fun i => ¬ P i), F i) *
          (∏ i ∈ (Finset.range N).filter (fun i => ¬¬ P i), F i) := hsplit
    _ ≤ (∏ i ∈ (Finset.range N).filter (fun i => ¬ P i), F i) * 1 :=
          mul_le_mul_of_nonneg_left hgood_le hbad_nonneg
    _ = ∏ i ∈ (Finset.range N).filter (fun i => ¬ P i), F i := mul_one _
    _ ≤ (7 / 8 : ℝ) ^ ((Finset.range N).filter (fun i => ¬ P i)).card := hbad_prod
    _ ≤ (7 / 8 : ℝ) ^ M := hpow_mono

/-- Telescoping sine-sine identity:
`2 * sin α * sin (2 * a * α) = cos ((2 * a - 1) * α) - cos ((2 * a + 1) * α)`. -/
theorem two_mul_sin_mul_sin (α : ℝ) (a : ℕ) :
    2 * Real.sin α * Real.sin (2 * (a : ℝ) * α) =
      Real.cos ((2 * (a : ℝ) - 1) * α) - Real.cos ((2 * (a : ℝ) + 1) * α) := by
  have h1 : (2 * (a : ℝ) - 1) * α = 2 * (a : ℝ) * α - α := by ring
  have h2 : (2 * (a : ℝ) + 1) * α = 2 * (a : ℝ) * α + α := by ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

/-- Sum of `sin (2 * a * α)` over `a ∈ range Q` multiplied by `2 * sin α`. -/
theorem two_mul_sin_mul_sum_range_sin (Q : ℕ) (α : ℝ) :
    2 * Real.sin α * (∑ a ∈ Finset.range Q, Real.sin (2 * (a : ℝ) * α)) =
      Real.cos α - Real.cos ((2 * (Q : ℝ) - 1) * α) := by
  induction Q with
  | zero =>
    simp [Real.cos_neg]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, two_mul_sin_mul_sin]
    push_cast
    have h : (2 * ((n : ℝ) + 1) - 1) * α = (2 * (n : ℝ) + 1) * α := by ring
    rw [h]
    ring

/-- **Real Sine Orthogonality on `ℤ / Qℤ`**:
For any `Q > 0` and `x : ℤ`, `∑ a ∈ range Q, sin (2 * π * a * x / Q) = 0`. -/
theorem sum_range_sin_eq_zero {Q : ℕ} (hQ : 0 < Q) (x : ℤ) :
    (∑ a ∈ Finset.range Q, Real.sin (2 * Real.pi * (a : ℝ) * (x : ℝ) / (Q : ℝ))) = 0 := by
  have hQ_ne : (Q : ℝ) ≠ 0 := by positivity
  set α := Real.pi * (x : ℝ) / (Q : ℝ) with hα
  have hcongr : (∑ a ∈ Finset.range Q, Real.sin (2 * Real.pi * (a : ℝ) * (x : ℝ) / (Q : ℝ))) =
      ∑ a ∈ Finset.range Q, Real.sin (2 * (a : ℝ) * α) := by
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    rw [hα]
    ring
  rw [hcongr]
  by_cases hsin : Real.sin α = 0
  · rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    apply Finset.sum_eq_zero
    intro a _
    have harg : 2 * (a : ℝ) * α = ((2 * (a : ℤ) * k : ℤ) : ℝ) * Real.pi := by
      rw [← hk]
      push_cast
      ring
    rw [harg, Real.sin_int_mul_pi]
  · have hsum := two_mul_sin_mul_sum_range_sin Q α
    have hrhs : Real.cos α - Real.cos ((2 * (Q : ℝ) - 1) * α) = 0 := by
      have hangle : (2 * (Q : ℝ) - 1) * α = -α + (x : ℝ) * (2 * Real.pi) := by
        rw [hα]
        field_simp [hQ_ne]
        ring
      rw [hangle, Real.cos_add_int_mul_two_pi, Real.cos_neg, sub_self]
    rw [hrhs] at hsum
    have h2sin_ne : 2 * Real.sin α ≠ 0 := mul_ne_zero two_ne_zero hsin
    exact (mul_eq_zero.mp hsum).resolve_left h2sin_ne

open Classical in
/-- **Shifted Real Cosine Orthogonality on `ℤ / Qℤ`**:
For any `Q > 0`, phase `φ : ℝ`, and `x : ℤ`,
`∑ a ∈ range Q, cos (φ + 2 * π * a * x / Q)` equals `Q * cos φ` if `Q ∣ x` and `0` otherwise. -/
theorem sum_range_cos_add_eq_if_dvd {Q : ℕ} (hQ : 0 < Q) (φ : ℝ) (x : ℤ) :
    (∑ a ∈ Finset.range Q, Real.cos (φ + 2 * Real.pi * (a : ℝ) * (x : ℝ) / (Q : ℝ))) =
      if (Q : ℤ) ∣ x then (Q : ℝ) * Real.cos φ else 0 := by
  simp_rw [Real.cos_add, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_range_cos_eq_if_dvd hQ x, sum_range_sin_eq_zero hQ x, mul_zero, sub_zero]
  split_ifs <;> ring

/-- Elementary quadratic cosine bound `1 - cos θ ≤ θ ^ 2 / 2` for all `θ : ℝ`. -/
theorem one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hsq := Real.sin_sq (θ / 2)
    linarith
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

/-- Normalized discrete Fejér kernel of width `M`:
`fejerKernel M ξ = (∑ r1 ∈ range M, ∑ r2 ∈ range M, cos (2 * π * ξ * (r1 - r2))) / M^2`. -/
noncomputable def fejerKernel (M : ℕ) (ξ : ℝ) : ℝ :=
  (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
    Real.cos (2 * Real.pi * ξ * ((r1 : ℝ) - (r2 : ℝ)))) / ((M : ℝ) ^ 2)

/-- Sum-of-squares representation of `fejerKernel`. -/
theorem fejerKernel_eq_sq_add_sq (M : ℕ) (ξ : ℝ) :
    fejerKernel M ξ =
      ((∑ r ∈ Finset.range M, Real.cos (2 * Real.pi * ξ * (r : ℝ))) ^ 2 +
       (∑ r ∈ Finset.range M, Real.sin (2 * Real.pi * ξ * (r : ℝ))) ^ 2) / ((M : ℝ) ^ 2) := by
  unfold fejerKernel
  congr 1
  simp_rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r1 _
  apply Finset.sum_congr rfl
  intro r2 _
  have harg : 2 * Real.pi * ξ * ((r1 : ℝ) - (r2 : ℝ)) =
      2 * Real.pi * ξ * (r1 : ℝ) - 2 * Real.pi * ξ * (r2 : ℝ) := by ring
  rw [harg, Real.cos_sub]

theorem fejerKernel_nonneg (M : ℕ) (ξ : ℝ) : 0 ≤ fejerKernel M ξ := by
  rw [fejerKernel_eq_sq_add_sq]
  positivity

@[simp]
theorem fejerKernel_zero {M : ℕ} (hM : 0 < M) : fejerKernel M 0 = 1 := by
  unfold fejerKernel
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  simp [hM_ne, sq]

theorem fejerKernel_le_one (M : ℕ) (ξ : ℝ) : fejerKernel M ξ ≤ 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le M) with rfl | hM
  · simp [fejerKernel]
  · unfold fejerKernel
    have hpos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    rw [div_le_one hpos]
    calc (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
          Real.cos (2 * Real.pi * ξ * ((r1 : ℝ) - (r2 : ℝ))))
        ≤ ∑ _r1 ∈ Finset.range M, ∑ _r2 ∈ Finset.range M, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro r1 _
          apply Finset.sum_le_sum
          intro r2 _
          exact Real.cos_le_one _
      _ = (M : ℝ) ^ 2 := by
          simp [sq]

/-- **Exact Fejér Partition of Unity**:
For any `M > 0` and any `η : ℝ`, `∑ a ∈ range M, fejerKernel M ((η + a) / M) = 1`. -/
theorem sum_range_fejerKernel_shift_eq_one {M : ℕ} (hM : 0 < M) (η : ℝ) :
    (∑ a ∈ Finset.range M, fejerKernel M ((η + (a : ℝ)) / (M : ℝ))) = 1 := by
  unfold fejerKernel
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  simp_rw [div_eq_mul_inv _ ((M : ℝ) ^ 2), ← Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ r1 ∈ Finset.range M,
      (∑ x ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
        Real.cos (2 * Real.pi * ((η + (x : ℝ)) / (M : ℝ)) * ((r1 : ℝ) - (r2 : ℝ)))) =
      (M : ℝ) := by
    intro r1 hr1
    rw [Finset.sum_comm]
    have hterm : ∀ r2 ∈ Finset.range M,
        (∑ a ∈ Finset.range M,
          Real.cos (2 * Real.pi * ((η + (a : ℝ)) / (M : ℝ)) * ((r1 : ℝ) - (r2 : ℝ)))) =
        if r1 = r2 then (M : ℝ) else 0 := by
      intro r2 hr2
      have hrew : ∀ a : ℕ,
          2 * Real.pi * ((η + (a : ℝ)) / (M : ℝ)) * ((r1 : ℝ) - (r2 : ℝ)) =
          (2 * Real.pi * η * ((r1 : ℝ) - (r2 : ℝ)) / (M : ℝ)) +
            2 * Real.pi * (a : ℝ) * (((r1 : ℤ) - (r2 : ℤ) : ℤ) : ℝ) / (M : ℝ) := by
        intro a
        push_cast
        ring
      simp_rw [hrew]
      rw [sum_range_cos_add_eq_if_dvd hM]
      rw [Finset.mem_range] at hr1 hr2
      by_cases heq : r1 = r2
      · subst heq
        simp
      · have hndvd : ¬ ((M : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ))) := by
          rintro ⟨k, hk⟩
          rcases eq_or_ne k 0 with rfl | hk0
          · omega
          · have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
            have hlt : |(r1 : ℤ) - (r2 : ℤ)| < (M : ℤ) := by
              rw [abs_lt]
              constructor <;> omega
            rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (M : ℤ))] at hlt
            nlinarith
        rw [if_neg hndvd, if_neg heq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hr1]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hM_ne]

/-- **Quadratic Bound on `1 - fejerKernel M (η / M)`**:
For any `M > 0` and `η : ℝ`, `1 - fejerKernel M (η / M) ≤ 2 * π^2 * η^2`. -/
theorem one_sub_fejerKernel_div_le {M : ℕ} (hM : 0 < M) (η : ℝ) :
    1 - fejerKernel M (η / (M : ℝ)) ≤ 2 * Real.pi ^ 2 * η ^ 2 := by
  unfold fejerKernel
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have h1 : (1 : ℝ) = (∑ _r1 ∈ Finset.range M, ∑ _r2 ∈ Finset.range M, (1 : ℝ)) / ((M : ℝ) ^ 2) := by
    simp [sq, hM_ne]
  conv_lhs => lhs; rw [h1]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [div_le_iff₀ hM_pos]
  calc (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
        (1 - Real.cos (2 * Real.pi * (η / (M : ℝ)) * ((r1 : ℝ) - (r2 : ℝ)))))
      ≤ ∑ _r1 ∈ Finset.range M, ∑ _r2 ∈ Finset.range M, (2 * Real.pi ^ 2 * η ^ 2) := by
        apply Finset.sum_le_sum
        intro r1 hr1
        apply Finset.sum_le_sum
        intro r2 hr2
        rw [Finset.mem_range] at hr1 hr2
        have hr1_lt : (r1 : ℝ) < (M : ℝ) := by exact_mod_cast hr1
        have hr2_lt : (r2 : ℝ) < (M : ℝ) := by exact_mod_cast hr2
        have hr1_nonneg : (0 : ℝ) ≤ (r1 : ℝ) := Nat.cast_nonneg r1
        have hr2_nonneg : (0 : ℝ) ≤ (r2 : ℝ) := Nat.cast_nonneg r2
        have hdiff_abs : |(r1 : ℝ) - (r2 : ℝ)| ≤ (M : ℝ) :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hdiff_sq : ((r1 : ℝ) - (r2 : ℝ)) ^ 2 ≤ (M : ℝ) ^ 2 := by
          rw [← sq_abs ((r1 : ℝ) - (r2 : ℝ))]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
        have hcos := one_sub_cos_le_sq_div_two (2 * Real.pi * (η / (M : ℝ)) * ((r1 : ℝ) - (r2 : ℝ)))
        have hsq_le : (2 * Real.pi * (η / (M : ℝ)) * ((r1 : ℝ) - (r2 : ℝ))) ^ 2 / 2 ≤
            2 * Real.pi ^ 2 * η ^ 2 := by
          have hid : (2 * Real.pi * (η / (M : ℝ)) * ((r1 : ℝ) - (r2 : ℝ))) ^ 2 / 2 =
              (2 * Real.pi ^ 2 * η ^ 2 / (M : ℝ) ^ 2) * ((r1 : ℝ) - (r2 : ℝ)) ^ 2 := by
            ring
          rw [hid]
          calc (2 * Real.pi ^ 2 * η ^ 2 / (M : ℝ) ^ 2) * ((r1 : ℝ) - (r2 : ℝ)) ^ 2
              ≤ (2 * Real.pi ^ 2 * η ^ 2 / (M : ℝ) ^ 2) * (M : ℝ) ^ 2 := by
                exact mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
            _ = 2 * Real.pi ^ 2 * η ^ 2 := div_mul_cancel₀ _ (ne_of_gt hM_pos)
        exact le_trans hcos hsq_le
    _ = 2 * Real.pi ^ 2 * η ^ 2 * (M : ℝ) ^ 2 := by
        simp [sq]
        ring

/-- **Ultraviolet Fejér Sum Bound**:
For any `M > 0` and `η : ℝ`, summing `fejerKernel M ((η + a) / M)` over all non-zero `a ∈ (range M).erase 0`
is bounded by `2 * π^2 * η^2`. -/
theorem sum_erase_zero_fejerKernel_shift_le {M : ℕ} (hM : 0 < M) (η : ℝ) :
    (∑ a ∈ (Finset.range M).erase 0, fejerKernel M ((η + (a : ℝ)) / (M : ℝ))) ≤
      2 * Real.pi ^ 2 * η ^ 2 := by
  have h0 : 0 ∈ Finset.range M := Finset.mem_range.mpr hM
  have hsum := sum_range_fejerKernel_shift_eq_one hM η
  rw [← Finset.add_sum_erase _ _ h0] at hsum
  simp only [Nat.cast_zero, add_zero] at hsum
  linarith [one_sub_fejerKernel_div_le hM η]

end Erdos376
