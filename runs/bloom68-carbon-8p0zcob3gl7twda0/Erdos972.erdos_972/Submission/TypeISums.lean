import Submission.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Linear Exponential Sums and Vaughan's Bilinear Type II Minor-Arc Inequality

This module proves:
1. **Jordan Lower Bound on `|sin(π θ)|`** (`two_mul_intDist_le_abs_sin_pi`):
   `2 * intDist θ ≤ |Real.sin (Real.pi * θ)|` for every `θ : ℝ`.
2. **Sharp Kusmin–Landau / Weyl Linear Exponential Sum Bound** (`addCharNormSq_le`):
   `|∑_{m ∈ Icc M₁ M₂} e(m θ)|^2 ≤ min ((Icc M₁ M₂).card ^ 2) (1 / (4 * (intDist θ) ^ 2))`.
3. **Vaughan's Bilinear Type II Exponential Sum Inequality** (`bilinear_exp_sum_normSq_le`):
   Cauchy–Schwarz Weyl differencing reducing general bilinear sums
   `∑_{d ∈ D₀} ∑_{e ∈ Icc E₁ E₂} a_d b_e e(β d e)` to linear `intDist` reciprocal sums, which combine
   directly with `card_Icc_intDist_le` (`Submission/Convergents.lean`).
-/

open scoped BigOperators

namespace Erdos972

noncomputable section

/-- `intDist x ≤ 1 / 2` for every real number `x`. -/
lemma intDist_le_half (x : ℝ) : intDist x ≤ 1 / 2 := by
  unfold intDist
  exact abs_sub_round x

/-- Jordan's inequality in periodic distance-to-integers form:
`2 * intDist θ ≤ |Real.sin (Real.pi * θ)|` for every `θ : ℝ`. -/
lemma two_mul_intDist_le_abs_sin_pi (θ : ℝ) :
    2 * intDist θ ≤ |Real.sin (Real.pi * θ)| := by
  set k : ℤ := round θ
  set δ : ℝ := θ - (k : ℝ)
  have hθ : θ = δ + (k : ℝ) := by dsimp only [δ]; ring
  have hsin_per : Real.sin (Real.pi * θ) = Real.sin (Real.pi * δ + (k : ℝ) * Real.pi) := by
    rw [hθ]; congr 1; ring
  have habs_sin : |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * δ)| := by
    rw [hsin_per, Real.sin_add_int_mul_pi, abs_mul]
    have hpow : |((-1 : ℝ) ^ k)| = 1 := by simp [abs_zpow]
    rw [hpow, one_mul]
  have habs_δ : |δ| = intDist θ := rfl
  have hsin_abs : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * intDist θ) := by
    rcases le_or_gt 0 δ with hnn | hneg
    · have hd : intDist θ = δ := by rw [← habs_δ, abs_of_nonneg hnn]
      rw [hd]
      have harg_nn : 0 ≤ Real.pi * δ := mul_nonneg Real.pi_pos.le hnn
      have harg_le : Real.pi * δ ≤ Real.pi := by
        have h1 : δ ≤ 1 / 2 := by rw [← hd]; exact intDist_le_half θ
        nlinarith [Real.pi_pos]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_le)
    · have hd : intDist θ = -δ := by rw [← habs_δ, abs_of_neg hneg]
      have h1 : Real.pi * δ = -(Real.pi * intDist θ) := by rw [hd]; ring
      rw [h1, Real.sin_neg, abs_neg]
      have harg_nn : 0 ≤ Real.pi * intDist θ := mul_nonneg Real.pi_pos.le (intDist_nonneg θ)
      have harg_le : Real.pi * intDist θ ≤ Real.pi := by
        have hhalf := intDist_le_half θ
        nlinarith [Real.pi_pos]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_le)
  rw [habs_sin, hsin_abs]
  have harg0 : 0 ≤ Real.pi * intDist θ := mul_nonneg Real.pi_pos.le (intDist_nonneg θ)
  have harg_pi2 : Real.pi * intDist θ ≤ Real.pi / 2 := by
    have hhalf := intDist_le_half θ
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin harg0 harg_pi2
  have hlhs : 2 / Real.pi * (Real.pi * intDist θ) = 2 * intDist θ := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rwa [hlhs] at hjordan

/-- Squared modulus `|∑_{m ∈ Icc M₁ M₂} e(m θ)|^2` of a linear exponential sum. -/
def addCharNormSq (M₁ M₂ : ℕ) (θ : ℝ) : ℝ :=
  (∑ m ∈ Finset.Icc M₁ M₂, Real.cos (2 * Real.pi * (m : ℝ) * θ)) ^ 2 +
  (∑ m ∈ Finset.Icc M₁ M₂, Real.sin (2 * Real.pi * (m : ℝ) * θ)) ^ 2

/-- Trivial cardinality bound `addCharNormSq M₁ M₂ θ ≤ ((Icc M₁ M₂).card : ℝ) ^ 2`. -/
lemma addCharNormSq_le_card_sq (M₁ M₂ : ℕ) (θ : ℝ) :
    addCharNormSq M₁ M₂ θ ≤ ((Finset.Icc M₁ M₂).card : ℝ) ^ 2 := by
  unfold addCharNormSq
  have hexp :
      (∑ m ∈ Finset.Icc M₁ M₂, Real.cos (2 * Real.pi * (m : ℝ) * θ)) ^ 2 +
      (∑ m ∈ Finset.Icc M₁ M₂, Real.sin (2 * Real.pi * (m : ℝ) * θ)) ^ 2 =
        ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc M₁ M₂,
          (Real.cos (2 * Real.pi * (m : ℝ) * θ) * Real.cos (2 * Real.pi * (n : ℝ) * θ) +
           Real.sin (2 * Real.pi * (m : ℝ) * θ) * Real.sin (2 * Real.pi * (n : ℝ) * θ)) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ (Finset.sum_add_distrib).symm
  rw [hexp]
  calc
    ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc M₁ M₂,
        (Real.cos (2 * Real.pi * (m : ℝ) * θ) * Real.cos (2 * Real.pi * (n : ℝ) * θ) +
         Real.sin (2 * Real.pi * (m : ℝ) * θ) * Real.sin (2 * Real.pi * (n : ℝ) * θ))
      ≤ ∑ _m ∈ Finset.Icc M₁ M₂, ∑ _n ∈ Finset.Icc M₁ M₂, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
        rw [← Real.cos_sub]
        exact Real.cos_le_one _
    _ = ((Finset.Icc M₁ M₂).card : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, sq]

/-- Telescoping identity `(2 * sin(π θ))^2 * addCharNormSq M₁ M₂ θ ≤ 4`. -/
lemma four_mul_sin_sq_mul_addCharNormSq_le (M₁ M₂ : ℕ) (θ : ℝ) :
    (2 * Real.sin (Real.pi * θ)) ^ 2 * addCharNormSq M₁ M₂ θ ≤ 4 := by
  rcases lt_or_ge M₂ M₁ with hgt | hle
  · have hemp : Finset.Icc M₁ M₂ = ∅ := Finset.Icc_eq_empty (by omega)
    unfold addCharNormSq
    rw [hemp]
    simp
  · -- Telescope `2 * sin(π θ) * cos(2 π m θ)` and `2 * sin(π θ) * sin(2 π m θ)` over `Icc M₁ M₂`
    let A : ℕ → ℝ := fun m ↦ (2 * (m : ℝ) + 1) * Real.pi * θ
    let B : ℕ → ℝ := fun m ↦ (2 * (m : ℝ) - 1) * Real.pi * θ
    have hA_prev : ∀ m : ℕ, B (m + 1) = A m := by
      intro m; dsimp only [A, B]; push_cast; ring
    have hcos_step : ∀ m : ℕ,
        2 * Real.sin (Real.pi * θ) * Real.cos (2 * Real.pi * (m : ℝ) * θ) =
          Real.sin (A m) - Real.sin (B m) := by
      intro m
      have hA_eq : A m = 2 * Real.pi * (m : ℝ) * θ + Real.pi * θ := by dsimp only [A]; ring
      have hB_eq : B m = 2 * Real.pi * (m : ℝ) * θ - Real.pi * θ := by dsimp only [B]; ring
      rw [hA_eq, hB_eq, Real.sin_add, Real.sin_sub]
      ring
    have hsin_step : ∀ m : ℕ,
        2 * Real.sin (Real.pi * θ) * Real.sin (2 * Real.pi * (m : ℝ) * θ) =
          Real.cos (B m) - Real.cos (A m) := by
      intro m
      have hA_eq : A m = 2 * Real.pi * (m : ℝ) * θ + Real.pi * θ := by dsimp only [A]; ring
      have hB_eq : B m = 2 * Real.pi * (m : ℝ) * θ - Real.pi * θ := by dsimp only [B]; ring
      rw [hA_eq, hB_eq, Real.cos_add, Real.cos_sub]
      ring
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    have htel : ∀ (f g : ℕ → ℝ), (∀ m, g (m + 1) = f m) →
        ∑ m ∈ Finset.Icc M₁ (M₁ + d), (f m - g m) = f (M₁ + d) - g M₁ := by
      intro f g hfg
      induction d with
      | zero => simp
      | succ k ih =>
          have hsplit : Finset.Icc M₁ (M₁ + (k + 1)) =
              insert (M₁ + k + 1) (Finset.Icc M₁ (M₁ + k)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih, hfg (M₁ + k)]
          have : M₁ + (k + 1) = M₁ + k + 1 := by omega
          rw [this]
          ring
    have hsum_cos : 2 * Real.sin (Real.pi * θ) *
        (∑ m ∈ Finset.Icc M₁ (M₁ + d), Real.cos (2 * Real.pi * (m : ℝ) * θ)) =
          Real.sin (A (M₁ + d)) - Real.sin (B M₁) := by
      rw [Finset.mul_sum]
      calc
        ∑ m ∈ Finset.Icc M₁ (M₁ + d),
            2 * Real.sin (Real.pi * θ) * Real.cos (2 * Real.pi * (m : ℝ) * θ)
          = ∑ m ∈ Finset.Icc M₁ (M₁ + d), (Real.sin (A m) - Real.sin (B m)) :=
            Finset.sum_congr rfl fun m _ ↦ hcos_step m
        _ = Real.sin (A (M₁ + d)) - Real.sin (B M₁) :=
            htel (fun m ↦ Real.sin (A m)) (fun m ↦ Real.sin (B m)) (fun m ↦ by rw [hA_prev])
    have hsum_sin : 2 * Real.sin (Real.pi * θ) *
        (∑ m ∈ Finset.Icc M₁ (M₁ + d), Real.sin (2 * Real.pi * (m : ℝ) * θ)) =
          Real.cos (B M₁) - Real.cos (A (M₁ + d)) := by
      rw [Finset.mul_sum]
      calc
        ∑ m ∈ Finset.Icc M₁ (M₁ + d),
            2 * Real.sin (Real.pi * θ) * Real.sin (2 * Real.pi * (m : ℝ) * θ)
          = ∑ m ∈ Finset.Icc M₁ (M₁ + d), (Real.cos (B m) - Real.cos (A m)) := by
            refine Finset.sum_congr rfl fun m _ ↦ hsin_step m
        _ = -(∑ m ∈ Finset.Icc M₁ (M₁ + d), (Real.cos (A m) - Real.cos (B m))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = -(Real.cos (A (M₁ + d)) - Real.cos (B M₁)) := by
            rw [htel (fun m ↦ Real.cos (A m)) (fun m ↦ Real.cos (B m)) (fun m ↦ by rw [hA_prev])]
        _ = Real.cos (B M₁) - Real.cos (A (M₁ + d)) := by ring
    unfold addCharNormSq
    have hmul_eq : (2 * Real.sin (Real.pi * θ)) ^ 2 *
        ((∑ m ∈ Finset.Icc M₁ (M₁ + d), Real.cos (2 * Real.pi * (m : ℝ) * θ)) ^ 2 +
         (∑ m ∈ Finset.Icc M₁ (M₁ + d), Real.sin (2 * Real.pi * (m : ℝ) * θ)) ^ 2) =
        (Real.sin (A (M₁ + d)) - Real.sin (B M₁)) ^ 2 +
        (Real.cos (B M₁) - Real.cos (A (M₁ + d))) ^ 2 := by
      rw [← hsum_cos, ← hsum_sin]
      ring
    rw [hmul_eq]
    have hp1 := Real.sin_sq_add_cos_sq (A (M₁ + d))
    have hp2 := Real.sin_sq_add_cos_sq (B M₁)
    nlinarith [sq_nonneg (Real.sin (A (M₁ + d)) + Real.sin (B M₁)),
      sq_nonneg (Real.cos (A (M₁ + d)) + Real.cos (B M₁))]

/-- **Sharp Kusmin–Landau / Weyl Linear Exponential Sum Bound**:
For any `θ : ℝ` with `0 < intDist θ`,
`addCharNormSq M₁ M₂ θ ≤ min (((Finset.Icc M₁ M₂).card : ℝ) ^ 2) (1 / (4 * intDist θ ^ 2))`. -/
theorem addCharNormSq_le {M₁ M₂ : ℕ} {θ : ℝ} (hθ : 0 < intDist θ) :
    addCharNormSq M₁ M₂ θ ≤
      min (((Finset.Icc M₁ M₂).card : ℝ) ^ 2) (1 / (4 * intDist θ ^ 2)) := by
  refine le_min (addCharNormSq_le_card_sq M₁ M₂ θ) ?_
  have hjordan := two_mul_intDist_le_abs_sin_pi θ
  have hsq_sin : 16 * intDist θ ^ 2 ≤ (2 * Real.sin (Real.pi * θ)) ^ 2 := by
    nlinarith [hjordan, intDist_nonneg θ, abs_nonneg (Real.sin (Real.pi * θ)),
      sq_abs (Real.sin (Real.pi * θ))]
  have hnn : 0 ≤ addCharNormSq M₁ M₂ θ := by unfold addCharNormSq; positivity
  have htel := four_mul_sin_sq_mul_addCharNormSq_le M₁ M₂ θ
  have h16 : 16 * intDist θ ^ 2 * addCharNormSq M₁ M₂ θ ≤ 4 :=
    (mul_le_mul_of_nonneg_right hsq_sin hnn).trans htel
  have hden_pos : 0 < 4 * intDist θ ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  linarith

/-- **Vaughan's Bilinear Type II Exponential Sum Inequality** (Cauchy–Schwarz Weyl differencing):
For any finite set `D₀ : Finset ℕ`, interval `Icc E₁ E₂`, real weights `a, b : ℕ → ℝ`, and `β : ℝ`,
the squared modulus of `∑_{d ∈ D₀} ∑_{e ∈ Icc E₁ E₂} a_d b_e e(β d e)` is bounded by
`(∑_{e ∈ Icc E₁ E₂} b_e ^ 2) * ∑_{d₁ ∈ D₀} ∑_{d₂ ∈ D₀} |a_{d₁}| * |a_{d₂}| * √(addCharNormSq E₁ E₂ (β * (d₁ - d₂)))`. -/
theorem bilinear_exp_sum_normSq_le (D₀ : Finset ℕ) (E₁ E₂ : ℕ) (a b : ℕ → ℝ) (β : ℝ) :
    (∑ d ∈ D₀, ∑ e ∈ Finset.Icc E₁ E₂, a d * b e * Real.cos (2 * Real.pi * β * (d : ℝ) * (e : ℝ))) ^ 2 +
    (∑ d ∈ D₀, ∑ e ∈ Finset.Icc E₁ E₂, a d * b e * Real.sin (2 * Real.pi * β * (d : ℝ) * (e : ℝ))) ^ 2 ≤
      (∑ e ∈ Finset.Icc E₁ E₂, b e ^ 2) *
        ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀,
          |a d₁| * |a d₂| * Real.sqrt (addCharNormSq E₁ E₂ (β * ((d₁ : ℝ) - (d₂ : ℝ)))) := by
  set E₀ := Finset.Icc E₁ E₂
  -- Swap `d` and `e`, then apply Cauchy–Schwarz over `e ∈ E₀`
  let C_e : ℕ → ℝ := fun e ↦ ∑ d ∈ D₀, a d * Real.cos (2 * Real.pi * β * (d : ℝ) * (e : ℝ))
  let S_e : ℕ → ℝ := fun e ↦ ∑ d ∈ D₀, a d * Real.sin (2 * Real.pi * β * (d : ℝ) * (e : ℝ))
  have hswapC : (∑ d ∈ D₀, ∑ e ∈ E₀, a d * b e * Real.cos (2 * Real.pi * β * (d : ℝ) * (e : ℝ))) =
      ∑ e ∈ E₀, b e * C_e e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp only [C_e]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hswapS : (∑ d ∈ D₀, ∑ e ∈ E₀, a d * b e * Real.sin (2 * Real.pi * β * (d : ℝ) * (e : ℝ))) =
      ∑ e ∈ E₀, b e * S_e e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp only [S_e]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hswapC, hswapS]
  have hcsC := Finset.sum_mul_sq_le_sq_mul_sq E₀ b C_e
  have hcsS := Finset.sum_mul_sq_le_sq_mul_sq E₀ b S_e
  have hsumCS : (∑ e ∈ E₀, b e * C_e e) ^ 2 + (∑ e ∈ E₀, b e * S_e e) ^ 2 ≤
      (∑ e ∈ E₀, b e ^ 2) * ∑ e ∈ E₀, (C_e e ^ 2 + S_e e ^ 2) := by
    rw [Finset.sum_add_distrib, mul_add]
    linarith
  refine hsumCS.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  -- Expand `∑_{e ∈ E₀} (C_e^2 + S_e^2)` as a double sum over `d₁, d₂ ∈ D₀`
  have hexp : ∑ e ∈ E₀, (C_e e ^ 2 + S_e e ^ 2) =
      ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀, a d₁ * a d₂ *
        ∑ e ∈ E₀, Real.cos (2 * Real.pi * (e : ℝ) * (β * ((d₁ : ℝ) - (d₂ : ℝ)))) := by
    have hpt : ∀ e, C_e e ^ 2 + S_e e ^ 2 =
        ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀, a d₁ * a d₂ *
          Real.cos (2 * Real.pi * (e : ℝ) * (β * ((d₁ : ℝ) - (d₂ : ℝ)))) := by
      intro e
      dsimp only [C_e, S_e]
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      have harg : 2 * Real.pi * (e : ℝ) * (β * ((d₁ : ℝ) - (d₂ : ℝ))) =
          2 * Real.pi * β * (d₁ : ℝ) * (e : ℝ) - 2 * Real.pi * β * (d₂ : ℝ) * (e : ℝ) := by ring
      rw [harg, Real.cos_sub]
      ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ ↦ (Finset.mul_sum E₀ _ _).symm
  rw [hexp]
  refine Finset.sum_le_sum fun d₁ _ ↦ Finset.sum_le_sum fun d₂ _ ↦ ?_
  set θ := β * ((d₁ : ℝ) - (d₂ : ℝ))
  have hcos_le_sqrt : |∑ e ∈ E₀, Real.cos (2 * Real.pi * (e : ℝ) * θ)| ≤
      Real.sqrt (addCharNormSq E₁ E₂ θ) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    unfold addCharNormSq
    have : 0 ≤ (∑ m ∈ E₀, Real.sin (2 * Real.pi * (m : ℝ) * θ)) ^ 2 := sq_nonneg _
    dsimp only [E₀] at this ⊢
    linarith
  calc
    a d₁ * a d₂ * ∑ e ∈ E₀, Real.cos (2 * Real.pi * (e : ℝ) * θ)
      ≤ |a d₁ * a d₂ * ∑ e ∈ E₀, Real.cos (2 * Real.pi * (e : ℝ) * θ)| := le_abs_self _
    _ = |a d₁| * |a d₂| * |∑ e ∈ E₀, Real.cos (2 * Real.pi * (e : ℝ) * θ)| := by
        rw [abs_mul, abs_mul]
    _ ≤ |a d₁| * |a d₂| * Real.sqrt (addCharNormSq E₁ E₂ θ) :=
        mul_le_mul_of_nonneg_left hcos_le_sqrt (by positivity)

/-- Total-domain Kusmin–Landau majorant valid for all `θ : ℝ` (including `intDist θ = 0`). -/
def weylBound (B θ : ℝ) : ℝ :=
  if 0 < intDist θ then min B (1 / (2 * intDist θ)) else B

lemma weylBound_nonneg {B : ℝ} (hB : 0 ≤ B) (θ : ℝ) : 0 ≤ weylBound B θ := by
  unfold weylBound
  split_ifs with h
  · exact le_min hB (by positivity)
  · exact hB

lemma weylBound_le_left {B : ℝ} (θ : ℝ) : weylBound B θ ≤ B := by
  unfold weylBound
  split_ifs with h
  · exact min_le_left _ _
  · exact le_rfl

/-- Uniform square-root linear exponential sum bound valid for every `θ : ℝ` (rational or irrational). -/
lemma sqrt_addCharNormSq_le_weylBound (M₁ M₂ : ℕ) (θ : ℝ) :
    Real.sqrt (addCharNormSq M₁ M₂ θ) ≤ weylBound ((Finset.Icc M₁ M₂).card : ℝ) θ := by
  unfold weylBound
  split_ifs with hθ
  · have hbound := addCharNormSq_le (M₁ := M₁) (M₂ := M₂) hθ
    rcases le_total (((Finset.Icc M₁ M₂).card : ℝ)) (1 / (2 * intDist θ)) with h1 | h2
    · rw [min_eq_left h1]
      calc
        Real.sqrt (addCharNormSq M₁ M₂ θ)
          ≤ Real.sqrt (((Finset.Icc M₁ M₂).card : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (addCharNormSq_le_card_sq M₁ M₂ θ)
        _ = ((Finset.Icc M₁ M₂).card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    · rw [min_eq_right h2]
      have hsq : 1 / (4 * intDist θ ^ 2) = (1 / (2 * intDist θ)) ^ 2 := by ring
      calc
        Real.sqrt (addCharNormSq M₁ M₂ θ)
          ≤ Real.sqrt (1 / (4 * intDist θ ^ 2)) :=
            Real.sqrt_le_sqrt (hbound.trans (min_le_right _ _))
        _ = 1 / (2 * intDist θ) := by
            rw [hsq]
            exact Real.sqrt_sq (by positivity)
  · calc
      Real.sqrt (addCharNormSq M₁ M₂ θ)
        ≤ Real.sqrt (((Finset.Icc M₁ M₂).card : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (addCharNormSq_le_card_sq M₁ M₂ θ)
      _ = ((Finset.Icc M₁ M₂).card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

/-- Helper bound transferring `card_Icc_intDist_le` from `[-K, K]` to `[1, K]`. -/
lemma card_Icc_pos_intDist_le {α : ℝ} {q : ℚ} (hq : |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2)
    (K : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (((Finset.Icc 1 K).filter (fun m : ℕ ↦ intDist ((m : ℝ) * α) ≤ δ)).card : ℝ) ≤
      4 * (K : ℝ) / (q.den : ℝ) + 1 + 4 * (q.den : ℝ) * δ + 16 * (K : ℝ) * δ := by
  classical
  let S_nat := (Finset.Icc 1 K).filter (fun m : ℕ ↦ intDist ((m : ℝ) * α) ≤ δ)
  let S_int := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun m : ℤ ↦ intDist ((m : ℝ) * α) ≤ δ)
  have hmaps : (S_nat : Set ℕ).MapsTo (fun m : ℕ ↦ (m : ℤ)) (S_int : Set ℤ) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hdist⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmK⟩
    dsimp only
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa using hdist
  have hinj : Set.InjOn (fun m : ℕ ↦ (m : ℤ)) (S_nat : Set ℕ) :=
    fun _ _ _ _ h ↦ Int.ofNat.inj h
  have hle_nat : S_nat.card ≤ S_int.card := Finset.card_le_card_of_injOn _ hmaps hinj
  exact (Nat.cast_le.mpr hle_nat).trans (card_Icc_intDist_le hq K hδ)

/-- Dyadic decomposition of `[0, 2^L / D]`: every `x ≤ 2^L / D` either satisfies
`x ≤ 1 / D` or lies in `(2^j / D, 2^(j+1) / D]` for some `j < L`. -/
lemma le_or_exists_dyadic_Ioc {D x : ℝ} :
    ∀ L : ℕ, x ≤ (2 : ℝ) ^ L / D →
      x ≤ 1 / D ∨ ∃ j ∈ Finset.range L, (2 : ℝ) ^ j / D < x ∧ x ≤ (2 : ℝ) ^ (j + 1) / D := by
  intro L
  induction L with
  | zero =>
      intro hx
      left
      simpa using hx
  | succ k ih =>
      intro hx
      rcases le_or_gt x ((2 : ℝ) ^ k / D) with hle | hgt
      · rcases ih hle with h0 | ⟨j, hj, hj1, hj2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hj1, hj2⟩
      · exact Or.inr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hgt, hx⟩

/-- **Vaughan's Reciprocal `intDist` Average Bound**:
Whenever `|α - q| < 1 / q.den ^ 2` and `q.den ≤ 2 ^ L`, for any `K : ℕ` and `B ≥ 0`,
`∑ m ∈ Icc 1 K, weylBound B (m * α) ≤ (12 * K / q.den + 3) * B + L * (20 * K + 5 * q.den)`. -/
theorem sum_weylBound_Icc_le {α : ℝ} {q : ℚ} (hq : |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2)
    {L : ℕ} (hL : (q.den : ℝ) ≤ (2 : ℝ) ^ L) (K : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∑ m ∈ Finset.Icc 1 K, weylBound B ((m : ℝ) * α) ≤
      (12 * (K : ℝ) / (q.den : ℝ) + 3) * B + (L : ℝ) * (20 * (K : ℝ) + 5 * (q.den : ℝ)) := by
  classical
  have hq_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  set D : ℝ := 2 * (q.den : ℝ)
  have hD_pos : 0 < D := by positivity
  let S₀ := (Finset.Icc 1 K).filter (fun m : ℕ ↦ intDist ((m : ℝ) * α) ≤ 1 / D)
  let S_hi : ℕ → Finset ℕ := fun j ↦
    (Finset.Icc 1 K).filter (fun m : ℕ ↦
      (2 : ℝ) ^ j / D < intDist ((m : ℝ) * α) ∧ intDist ((m : ℝ) * α) ≤ (2 : ℝ) ^ (j + 1) / D)
  have hcov : Finset.Icc 1 K ⊆ S₀ ∪ (Finset.range L).biUnion S_hi := by
    intro m hm
    have hupper : intDist ((m : ℝ) * α) ≤ (2 : ℝ) ^ L / D := by
      have hhalf : intDist ((m : ℝ) * α) ≤ 1 / 2 := intDist_le_half _
      have hhalf_le : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ L / D := by
        dsimp only [D]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact hhalf.trans hhalf_le
    rcases le_or_exists_dyadic_Ioc L hupper with h0 | ⟨j, hj, hj1, hj2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hm, hj1, hj2⟩⟩)
  -- Bound `∑_{m ∈ S₀}`
  have hS₀_sum : ∑ m ∈ S₀, weylBound B ((m : ℝ) * α) ≤ (12 * (K : ℝ) / (q.den : ℝ) + 3) * B := by
    calc
      ∑ m ∈ S₀, weylBound B ((m : ℝ) * α)
        ≤ ∑ _m ∈ S₀, B := Finset.sum_le_sum fun m _ ↦ weylBound_le_left _
      _ = (S₀.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * (K : ℝ) / (q.den : ℝ) + 3) * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          have hcard := card_Icc_pos_intDist_le hq K (by positivity : (0 : ℝ) ≤ 1 / D)
          dsimp only [S₀, D] at hcard ⊢
          have hq_ne : (q.den : ℝ) ≠ 0 := hq_pos.ne'
          have hsimp : 4 * (K : ℝ) / (q.den : ℝ) + 1 +
              4 * (q.den : ℝ) * (1 / (2 * (q.den : ℝ))) +
              16 * (K : ℝ) * (1 / (2 * (q.den : ℝ))) =
              12 * (K : ℝ) / (q.den : ℝ) + 3 := by
            field_simp
            ring
          linarith
  -- Bound `∑_{m ∈ S_hi j}` for each `j ∈ range L`
  have hShi_sum : ∀ j ∈ Finset.range L,
      ∑ m ∈ S_hi j, weylBound B ((m : ℝ) * α) ≤ 20 * (K : ℝ) + 5 * (q.den : ℝ) := by
    intro j _
    have hpt : ∀ m ∈ S_hi j, weylBound B ((m : ℝ) * α) ≤ (q.den : ℝ) / (2 : ℝ) ^ j := by
      intro m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨hgt, _⟩
      have hpos : 0 < intDist ((m : ℝ) * α) := lt_trans (by positivity) hgt
      unfold weylBound
      rw [if_pos hpos]
      refine (min_le_right _ _).trans ?_
      have h1 : 1 / (2 * ((2 : ℝ) ^ j / D)) = (q.den : ℝ) / (2 : ℝ) ^ j := by
        dsimp only [D]
        have hq_ne : (q.den : ℝ) ≠ 0 := hq_pos.ne'
        have h2_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp
      rw [← h1]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hcard_le : ((S_hi j).card : ℝ) ≤
        4 * (K : ℝ) / (q.den : ℝ) + 1 +
          4 * (q.den : ℝ) * ((2 : ℝ) ^ (j + 1) / D) +
          16 * (K : ℝ) * ((2 : ℝ) ^ (j + 1) / D) := by
      have hsub : S_hi j ⊆ (Finset.Icc 1 K).filter
          (fun m : ℕ ↦ intDist ((m : ℝ) * α) ≤ (2 : ℝ) ^ (j + 1) / D) :=
        fun m hm ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.2⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (card_Icc_pos_intDist_le hq K (by positivity))
    calc
      ∑ m ∈ S_hi j, weylBound B ((m : ℝ) * α)
        ≤ ∑ _m ∈ S_hi j, ((q.den : ℝ) / (2 : ℝ) ^ j) := Finset.sum_le_sum hpt
      _ = ((S_hi j).card : ℝ) * ((q.den : ℝ) / (2 : ℝ) ^ j) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (K : ℝ) / (q.den : ℝ) + 1 +
            4 * (q.den : ℝ) * ((2 : ℝ) ^ (j + 1) / D) +
            16 * (K : ℝ) * ((2 : ℝ) ^ (j + 1) / D)) * ((q.den : ℝ) / (2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ 20 * (K : ℝ) + 5 * (q.den : ℝ) := by
          have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hq_ne : (q.den : ℝ) ≠ 0 := hq_pos.ne'
          have h2_ne : (2 : ℝ) ^ j ≠ 0 := hpow_pos.ne'
          have heq_alg : (4 * (K : ℝ) / (q.den : ℝ) + 1 +
              4 * (q.den : ℝ) * ((2 : ℝ) ^ (j + 1) / D) +
              16 * (K : ℝ) * ((2 : ℝ) ^ (j + 1) / D)) * ((q.den : ℝ) / (2 : ℝ) ^ j) =
              (4 * (K : ℝ) + (q.den : ℝ)) / (2 : ℝ) ^ j + (4 * (q.den : ℝ) + 16 * (K : ℝ)) := by
            dsimp only [D]
            rw [pow_succ]
            field_simp
            ring
          rw [heq_alg]
          have hdiv_le : (4 * (K : ℝ) + (q.den : ℝ)) / (2 : ℝ) ^ j ≤ 4 * (K : ℝ) + (q.den : ℝ) :=
            div_le_self (by positivity) hpow_ge1
          linarith
  -- Disjointness of `S₀` and the dyadic shells `S_hi j`
  have hdisj0 : Disjoint S₀ ((Finset.range L).biUnion S_hi) := by
    refine Finset.disjoint_left.mpr fun m hm0 hmhi ↦ ?_
    have hle1 : intDist ((m : ℝ) * α) ≤ 1 / D := (Finset.mem_filter.mp hm0).2
    rcases Finset.mem_biUnion.mp hmhi with ⟨j, _, hmj⟩
    have hgtj : (2 : ℝ) ^ j / D < intDist ((m : ℝ) * α) := (Finset.mem_filter.mp hmj).2.1
    have h1_le : 1 / D ≤ (2 : ℝ) ^ j / D :=
      div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hD_pos.le
    linarith
  have hpwd : ((Finset.range L : Set ℕ)).PairwiseDisjoint S_hi := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (Finset.mem_filter.mp hm₁).2.2
      have h2 := (Finset.mem_filter.mp hm₂).2.1
      have hpow : (2 : ℝ) ^ (j₁ + 1) / D ≤ (2 : ℝ) ^ j₂ / D :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) hD_pos.le
      linarith
    · have h1 := (Finset.mem_filter.mp hm₂).2.2
      have h2 := (Finset.mem_filter.mp hm₁).2.1
      have hpow : (2 : ℝ) ^ (j₂ + 1) / D ≤ (2 : ℝ) ^ j₁ / D :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hgt) hD_pos.le
      linarith
  calc
    ∑ m ∈ Finset.Icc 1 K, weylBound B ((m : ℝ) * α)
      ≤ ∑ m ∈ S₀ ∪ (Finset.range L).biUnion S_hi, weylBound B ((m : ℝ) * α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ weylBound_nonneg hB _
    _ = (∑ m ∈ S₀, weylBound B ((m : ℝ) * α)) +
        ∑ j ∈ Finset.range L, ∑ m ∈ S_hi j, weylBound B ((m : ℝ) * α) := by
        rw [Finset.sum_union hdisj0, Finset.sum_biUnion hpwd]
    _ ≤ (12 * (K : ℝ) / (q.den : ℝ) + 3) * B +
        ∑ _j ∈ Finset.range L, (20 * (K : ℝ) + 5 * (q.den : ℝ)) := by
        refine add_le_add hS₀_sum (Finset.sum_le_sum fun j hj ↦ hShi_sum j hj)
    _ = (12 * (K : ℝ) / (q.den : ℝ) + 3) * B + (L : ℝ) * (20 * (K : ℝ) + 5 * (q.den : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Symmetry `intDist (-x) = intDist x`? Note `round (-x)` need not equal `-round x` at half-integers,
WAIT: `intDist (-x) = intDist x` DOES hold for ALL `x : ℝ` because `intDist x = inf_{z : ℤ} |x - z|`! -/
lemma intDist_neg (x : ℝ) : intDist (-x) = intDist x := by
  apply le_antisymm
  · have h1 := intDist_le (-x) (-round x)
    have h2 : |-x - (((-round x : ℤ) : ℝ))| = intDist x := by
      unfold intDist
      push_cast
      rw [← abs_neg]
      congr 1
      ring
    linarith
  · have h1 := intDist_le x (-round (-x))
    have h2 : |x - (((-round (-x) : ℤ) : ℝ))| = intDist (-x) := by
      unfold intDist
      push_cast
      rw [← abs_neg]
      congr 1
      ring
    linarith

lemma weylBound_neg (B x : ℝ) : weylBound B (-x) = weylBound B x := by
  unfold weylBound
  rw [intDist_neg]

/-- **Vaughan's Closed-Form Type II Minor-Arc Exponential Sum Theorem**:
Suppose `D₀ ⊆ Finset.Icc 1 D`, `|a d| ≤ 1` on `D₀`, `|b e| ≤ 1` on `Icc E₁ E₂`,
`|β - q| < 1 / q.den ^ 2`, and `q.den ≤ 2 ^ L`. Setting `E := ((Finset.Icc E₁ E₂).card : ℝ)`,
`|∑_{d ∈ D₀} ∑_{e ∈ Icc E₁ E₂} a_d b_e e(β d e)|^2 ≤
  E * (D * E + 2 * D * ((12 * D / q.den + 3) * E + L * (20 * D + 5 * q.den)))`. -/
theorem vaughan_type_II_minor_arc_le {D : ℕ} {D₀ : Finset ℕ} (hD₀ : D₀ ⊆ Finset.Icc 1 D)
    (E₁ E₂ : ℕ) {a b : ℕ → ℝ} (ha : ∀ d ∈ D₀, |a d| ≤ 1)
    (hb : ∀ e ∈ Finset.Icc E₁ E₂, |b e| ≤ 1)
    {β : ℝ} {q : ℚ} (hq : |β - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2)
    {L : ℕ} (hL : (q.den : ℝ) ≤ (2 : ℝ) ^ L) :
    (∑ d ∈ D₀, ∑ e ∈ Finset.Icc E₁ E₂, a d * b e * Real.cos (2 * Real.pi * β * (d : ℝ) * (e : ℝ))) ^ 2 +
    (∑ d ∈ D₀, ∑ e ∈ Finset.Icc E₁ E₂, a d * b e * Real.sin (2 * Real.pi * β * (d : ℝ) * (e : ℝ))) ^ 2 ≤
      ((Finset.Icc E₁ E₂).card : ℝ) *
        ((D : ℝ) * ((Finset.Icc E₁ E₂).card : ℝ) +
         2 * (D : ℝ) * ((12 * (D : ℝ) / (q.den : ℝ) + 3) * ((Finset.Icc E₁ E₂).card : ℝ) +
           (L : ℝ) * (20 * (D : ℝ) + 5 * (q.den : ℝ)))) := by
  classical
  set E : ℝ := ((Finset.Icc E₁ E₂).card : ℝ)
  have hE_nn : 0 ≤ E := Nat.cast_nonneg _
  have hcard_D₀ : (D₀.card : ℝ) ≤ (D : ℝ) := by
    have hle : D₀.card ≤ (Finset.Icc 1 D).card := Finset.card_le_card hD₀
    rw [Nat.card_Icc] at hle
    exact_mod_cast (hle.trans (by omega : D + 1 - 1 ≤ D))
  have hb_sum : ∑ e ∈ Finset.Icc E₁ E₂, b e ^ 2 ≤ E := by
    calc
      ∑ e ∈ Finset.Icc E₁ E₂, b e ^ 2
        ≤ ∑ _e ∈ Finset.Icc E₁ E₂, (1 : ℝ) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have h1 := hb e he
          nlinarith [abs_nonneg (b e), sq_abs (b e)]
      _ = E := by simp [E]
  -- Bound the double Weyl sum over `(d₁, d₂) ∈ D₀ × D₀`
  let W : ℝ := (12 * (D : ℝ) / (q.den : ℝ) + 3) * E + (L : ℝ) * (20 * (D : ℝ) + 5 * (q.den : ℝ))
  have hW_nn : 0 ≤ W := by
    dsimp only [W]
    positivity
  have hrow_lt : ∀ d₁ ∈ D₀,
      ∑ d₂ ∈ D₀.filter (fun x ↦ x < d₁), weylBound E (β * ((d₁ : ℝ) - (d₂ : ℝ))) ≤ W := by
    intro d₁ hd₁
    have hd₁_le : d₁ ≤ D := (Finset.mem_Icc.mp (hD₀ hd₁)).2
    let φ : ℕ → ℕ := fun d₂ ↦ d₁ - d₂
    have hmaps : ((D₀.filter (fun x ↦ x < d₁)) : Set ℕ).MapsTo φ (Finset.Icc 1 D : Set ℕ) := by
      intro d₂ hd₂
      rcases Finset.mem_filter.mp hd₂ with ⟨hd₂D, hlt⟩
      have hd₂_ge1 : 1 ≤ d₂ := (Finset.mem_Icc.mp (hD₀ hd₂D)).1
      dsimp only [φ]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn φ ((D₀.filter (fun x ↦ x < d₁)) : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ < d₁ := (Finset.mem_filter.mp hx₁).2
      have h2 : x₂ < d₁ := (Finset.mem_filter.mp hx₂).2
      dsimp only [φ] at heq
      omega
    calc
      ∑ d₂ ∈ D₀.filter (fun x ↦ x < d₁), weylBound E (β * ((d₁ : ℝ) - (d₂ : ℝ)))
        = ∑ d₂ ∈ D₀.filter (fun x ↦ x < d₁), weylBound E ((φ d₂ : ℝ) * β) := by
          refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
          have hlt : d₂ < d₁ := (Finset.mem_filter.mp hd₂).2
          dsimp only [φ]
          rw [Nat.cast_sub hlt.le]
          congr 1
          ring
      _ = ∑ m ∈ (D₀.filter (fun x ↦ x < d₁)).image φ, weylBound E ((m : ℝ) * β) :=
          (Finset.sum_image (f := fun m : ℕ ↦ weylBound E ((m : ℝ) * β)) hinj).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 D, weylBound E ((m : ℝ) * β) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ weylBound_nonneg hE_nn _
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨d₂, hd₂, rfl⟩
          exact hmaps hd₂
      _ ≤ W := sum_weylBound_Icc_le hq hL D hE_nn
  have hdouble_W :
      ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀,
        |a d₁| * |a d₂| * Real.sqrt (addCharNormSq E₁ E₂ (β * ((d₁ : ℝ) - (d₂ : ℝ)))) ≤
        (D : ℝ) * E + 2 * (D : ℝ) * W := by
    have hstep1 :
        ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀,
          |a d₁| * |a d₂| * Real.sqrt (addCharNormSq E₁ E₂ (β * ((d₁ : ℝ) - (d₂ : ℝ)))) ≤
          ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀, weylBound E (β * ((d₁ : ℝ) - (d₂ : ℝ))) := by
      refine Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ ?_
      have hprod_le1 : |a d₁| * |a d₂| ≤ 1 := by
        have h1 := ha d₁ hd₁
        have h2 := ha d₂ hd₂
        nlinarith [abs_nonneg (a d₁), abs_nonneg (a d₂)]
      have hsqrt_le := sqrt_addCharNormSq_le_weylBound E₁ E₂ (β * ((d₁ : ℝ) - (d₂ : ℝ)))
      calc
        |a d₁| * |a d₂| * Real.sqrt (addCharNormSq E₁ E₂ (β * ((d₁ : ℝ) - (d₂ : ℝ))))
          ≤ 1 * Real.sqrt (addCharNormSq E₁ E₂ (β * ((d₁ : ℝ) - (d₂ : ℝ)))) :=
            mul_le_mul_of_nonneg_right hprod_le1 (Real.sqrt_nonneg _)
        _ ≤ weylBound E (β * ((d₁ : ℝ) - (d₂ : ℝ))) := by simpa [E] using hsqrt_le
    -- Split `(d₁, d₂)` into `d₁ = d₂`, `d₂ < d₁`, and `d₁ < d₂`
    have hsplit_all :
        ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀, weylBound E (β * ((d₁ : ℝ) - (d₂ : ℝ))) =
          (∑ d₁ ∈ D₀, weylBound E 0) +
          (∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀.filter (fun x ↦ x < d₁), weylBound E (β * ((d₁ : ℝ) - (d₂ : ℝ)))) +
          (∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀.filter (fun x ↦ d₁ < x), weylBound E (β * ((d₁ : ℝ) - (d₂ : ℝ)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
      rw [← Finset.add_sum_erase D₀ _ hd₁]
      have hzero_arg : β * ((d₁ : ℝ) - (d₁ : ℝ)) = 0 := by ring
      rw [hzero_arg]
      have hpart : D₀.erase d₁ = D₀.filter (fun x ↦ x < d₁) ∪ D₀.filter (fun x ↦ d₁ < x) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun ⟨hne, hx⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
          fun h ↦ h.elim (fun ⟨hx, hlt⟩ ↦ ⟨hlt.ne, hx⟩) (fun ⟨hx, hgt⟩ ↦ ⟨hgt.ne', hx⟩)⟩
      have hdisj : Disjoint (D₀.filter (fun x ↦ x < d₁)) (D₀.filter (fun x ↦ d₁ < x)) := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        omega
      rw [hpart, Finset.sum_union hdisj, add_assoc]
    -- Bijection swapping `(d₁, d₂)` on `d₁ < d₂` using `weylBound_neg`
    have hsymm_gt :
        ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀.filter (fun x ↦ d₁ < x), weylBound E (β * ((d₁ : ℝ) - (d₂ : ℝ))) =
          ∑ d₂ ∈ D₀, ∑ d₁ ∈ D₀.filter (fun x ↦ x < d₂), weylBound E (β * ((d₂ : ℝ) - (d₁ : ℝ))) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ ?_
      split_ifs with hlt
      · have hneg : β * ((d₁ : ℝ) - (d₂ : ℝ)) = -(β * ((d₂ : ℝ) - (d₁ : ℝ))) := by ring
        rw [hneg, weylBound_neg]
      · rfl
    have hdiag_le : ∑ _d₁ ∈ D₀, weylBound E 0 ≤ (D : ℝ) * E := by
      calc
        ∑ _d₁ ∈ D₀, weylBound E 0 ≤ ∑ _d₁ ∈ D₀, E := Finset.sum_le_sum fun _ _ ↦ weylBound_le_left 0
        _ = (D₀.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * E := mul_le_mul_of_nonneg_right hcard_D₀ hE_nn
    have hoff_le : ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀.filter (fun x ↦ x < d₁),
        weylBound E (β * ((d₁ : ℝ) - (d₂ : ℝ))) ≤ (D : ℝ) * W := by
      calc
        ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀.filter (fun x ↦ x < d₁), weylBound E (β * ((d₁ : ℝ) - (d₂ : ℝ)))
          ≤ ∑ _d₁ ∈ D₀, W := Finset.sum_le_sum hrow_lt
        _ = (D₀.card : ℝ) * W := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * W := mul_le_mul_of_nonneg_right hcard_D₀ hW_nn
    linarith
  have hbil := bilinear_exp_sum_normSq_le D₀ E₁ E₂ a b β
  have hnonneg_sum : 0 ≤ ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀,
      |a d₁| * |a d₂| * Real.sqrt (addCharNormSq E₁ E₂ (β * ((d₁ : ℝ) - (d₂ : ℝ)))) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  calc
    (∑ d ∈ D₀, ∑ e ∈ Finset.Icc E₁ E₂, a d * b e * Real.cos (2 * Real.pi * β * (d : ℝ) * (e : ℝ))) ^ 2 +
    (∑ d ∈ D₀, ∑ e ∈ Finset.Icc E₁ E₂, a d * b e * Real.sin (2 * Real.pi * β * (d : ℝ) * (e : ℝ))) ^ 2
      ≤ (∑ e ∈ Finset.Icc E₁ E₂, b e ^ 2) *
          ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀,
            |a d₁| * |a d₂| * Real.sqrt (addCharNormSq E₁ E₂ (β * ((d₁ : ℝ) - (d₂ : ℝ)))) := hbil
    _ ≤ E * ∑ d₁ ∈ D₀, ∑ d₂ ∈ D₀,
          |a d₁| * |a d₂| * Real.sqrt (addCharNormSq E₁ E₂ (β * ((d₁ : ℝ) - (d₂ : ℝ)))) :=
        mul_le_mul_of_nonneg_right hb_sum hnonneg_sum
    _ ≤ E * ((D : ℝ) * E + 2 * (D : ℝ) * W) :=
        mul_le_mul_of_nonneg_left hdouble_W hE_nn

end

end Erdos972
