import Mathlib

/-!
# A Taylor-polynomial Landau–Siegel estimate

The Taylor coefficients are those of `F` at `2`, not of its regular part `G`.
Only the series for `G` is evaluated at `β`: the pole at `1` is handled by a
*finite* geometric sum. No value of `F` at the pole is prescribed.

* `Hypotheses.finite_estimate` gives an absolute constant `4` at every degree.
* `Hypotheses.residue_lower_of_polynomial_bound` converts a bound `M ≤ B*q^k`
  into a residue lower bound with exponent `-4*k*(1-β)`.
* `Hypotheses.residue_lower_of_gap` specializes this to a target exponent `-ε`.
-/

namespace SiegelTaylor

open Finset Metric Filter
open scoped Topology

/-- The coefficient of `(z - 2)^n` in the Taylor expansion at `2`. -/
noncomputable def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 2 / n.factorial

/-- The first `m` Taylor terms at `2`, evaluated at `z`. -/
noncomputable def taylorSum (f : ℂ → ℂ) (z : ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ range m, coeff f n * (z - 2) ^ n

@[simp] theorem coeff_zero (f : ℂ → ℂ) : coeff f 0 = f 2 := by simp [coeff]

/-- Cauchy's bound for the normalized coefficients. -/
theorem norm_coeff_le {g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (closedBall 2 R))
    (hM : ∀ z ∈ closedBall 2 R, ‖g z‖ ≤ M) (n : ℕ) :
    ‖coeff g n‖ ≤ M / R ^ n := by
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (hg.diffContOnCl_ball Set.Subset.rfl) (fun z hz ↦ hM z (sphere_subset_closedBall hz))
  rw [coeff, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  exact hd.trans_eq (by ring)

/-- A remainder estimate inside the disk; `m` is the index of the first omitted term. -/
theorem norm_taylorSum_sub_le {g : ℂ → ℂ} {R M : ℝ} {z : ℂ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (closedBall 2 R))
    (hM : ∀ w ∈ closedBall 2 R, ‖g w‖ ≤ M) (hz : z ∈ ball 2 R) (m : ℕ) :
    ‖taylorSum g z m - g z‖ ≤ M * (‖z - 2‖ / R) ^ m / (1 - ‖z - 2‖ / R) := by
  have hs := Complex.hasSum_taylorSeries_on_ball (hg.mono ball_subset_closedBall) hz
  apply norm_sub_le_of_geometric_bound_of_hasSum ((div_lt_one hR).2 (mem_ball_iff_norm.1 hz))
  · intro n
    rw [norm_mul, norm_pow]
    calc
      ‖coeff g n‖ * ‖z - 2‖ ^ n ≤ (M / R ^ n) * ‖z - 2‖ ^ n := by
        gcongr
        exact norm_coeff_le hR hg hM n
      _ = M * (‖z - 2‖ / R) ^ n := by rw [div_pow]; ring
  · apply hs.congr_fun
    intro n
    simp only [coeff, smul_eq_mul, div_eq_mul_inv]
    ring

/-- Real part of a Taylor polynomial evaluated on the real axis to the left of the center
(the identity itself holds for every real `b`). -/
theorem taylorSum_re (f : ℂ → ℂ) (b : ℝ) (m : ℕ) :
    (taylorSum f b m).re = ∑ n ∈ range m, (-1 : ℝ) ^ n * (coeff f n).re * (2 - b) ^ n := by
  rw [taylorSum, Complex.re_sum]
  apply sum_congr rfl
  intro n _
  have hn : ((b : ℂ) - 2) ^ n = (((b - 2) ^ n : ℝ) : ℂ) := by simp
  rw [hn, Complex.re_mul_ofReal, show b - 2 = -1 * (2 - b) by ring, mul_pow]
  ring

/-- Local data for the estimate. `G` is the regular extension of
`F(z) - lam/(z-1)` across `1` on the disk; neither a bound nor a sign is
required for `F(1)`. -/
structure Hypotheses (F G : ℂ → ℂ) (lam M β : ℝ) : Prop where
  residue_nonneg : 0 ≤ lam
  regular : DifferentiableOn ℂ G (closedBall 2 (3 / 2))
  bound : ∀ z ∈ closedBall 2 (3 / 2), ‖G z‖ ≤ M
  decomp : ∀ z ∈ closedBall 2 (3 / 2), z ≠ 1 → F z = G z + (lam : ℂ) / (z - 1)
  coeff_nonneg : ∀ n : ℕ, 0 ≤ (-1 : ℝ) ^ n * (coeff F n).re
  center : 1 ≤ (F 2).re
  beta_lower : 9 / 10 ≤ β
  beta_lt_one : β < 1
  beta_nonpos : (F β).re ≤ 0

/-- The polar term contributes exactly `lam * (-1)^n` to coefficient `n`. -/
theorem coeff_pole (lam : ℝ) (n : ℕ) :
    coeff (fun z : ℂ ↦ (lam : ℂ) / (z - 1)) n = (lam : ℂ) * (-1) ^ n := by
  unfold coeff
  simp only [div_eq_mul_inv (lam : ℂ), iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_comp_sub_const n (Inv.inv : ℂ → ℂ) 1,
    iteratedDeriv_eq_iterate, iter_deriv_inv']
  norm_num
  field_simp [Nat.factorial_ne_zero]

namespace Hypotheses

variable {F G : ℂ → ℂ} {lam M β : ℝ} (h : Hypotheses F G lam M β)

include h

/-- This coefficient identity requires the decomposition only as a germ at `2`. -/
theorem coeff_decomp (n : ℕ) : coeff F n = coeff G n + (lam : ℂ) * (-1) ^ n := by
  have hFG : F =ᶠ[𝓝 (2 : ℂ)] fun z ↦ G z + (lam : ℂ) / (z - 1) := by
    filter_upwards [closedBall_mem_nhds (2 : ℂ) (by norm_num : 0 < (3 / 2 : ℝ)),
      eventually_ne_nhds (by norm_num : (2 : ℂ) ≠ 1)] with z hz hz'
    exact h.decomp z hz hz'
  have hg := h.regular.analyticAt (closedBall_mem_nhds _ (by norm_num))
  have hp : AnalyticAt ℂ (fun z : ℂ ↦ (lam : ℂ) / (z - 1)) 2 := by
    fun_prop (disch := norm_num)
  rw [← coeff_pole, coeff, hFG.iteratedDeriv_eq n, iteratedDeriv_fun_add hg.contDiffAt hp.contDiffAt,
    add_div]
  rfl

/-- Exact splitting of every Taylor polynomial, independent of convergence at `z`. -/
theorem taylorSum_decomp (z : ℂ) (m : ℕ) :
    taylorSum F z m = taylorSum G z m + (lam : ℂ) * ∑ n ∈ range m, (2 - z) ^ n := by
  simp only [taylorSum, h.coeff_decomp, add_mul, sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [mul_assoc, ← mul_pow]
  ring_nf

/-- The exact difference of the two Taylor remainders off the pole.
The polar correction does not involve any infinite series. -/
theorem taylorSum_sub_eq (z : ℂ) (hz : z ∈ closedBall 2 (3 / 2)) (hz' : z ≠ 1) (m : ℕ) :
    taylorSum F z m - F z = taylorSum G z m - G z + (lam : ℂ) * (2 - z) ^ m / (1 - z) := by
  have hx : 2 - z ≠ 1 := by intro he; apply hz'; linear_combination -he
  rw [h.taylorSum_decomp, h.decomp z hz hz', geom_sum_eq hx, show 2 - z - 1 = 1 - z by ring]
  field_simp [sub_ne_zero.mpr hz', sub_ne_zero.mpr hz'.symm]
  ring

theorem norm_beta_sub_two : ‖(β : ℂ) - 2‖ = 2 - β := by
  have hβ : β ≤ 2 := by linarith [h.beta_lt_one]
  rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hβ)]
  ring

theorem beta_mem_ball : (β : ℂ) ∈ ball 2 (3 / 2) := by
  rw [mem_ball_iff_norm, h.norm_beta_sub_two]
  linarith [h.beta_lower]

theorem bound_nonneg : 0 ≤ M :=
  (norm_nonneg _).trans (h.bound 2 (mem_closedBall_self (by norm_num)))

/-- Every Taylor polynomial of nonnegative degree includes the constant term, and
all subsequent terms have nonnegative real part when evaluated at `β`. -/
theorem one_le_taylorSum_re (N : ℕ) : 1 ≤ (taylorSum F β (N + 1)).re := by
  rw [taylorSum_re]
  have hx : 0 ≤ 2 - β := by linarith [h.beta_lt_one]
  have hn (n : ℕ) : 0 ≤ (-1 : ℝ) ^ n * (coeff F n).re * (2 - β) ^ n :=
    mul_nonneg (h.coeff_nonneg n) (pow_nonneg hx n)
  apply h.center.trans
  simpa using (single_le_sum (fun n _ ↦ hn n) (show 0 ∈ range (N + 1) by simp))

/-- Finite-degree inequality with the full geometric-tail denominator. -/
theorem finite_estimate_exact (N : ℕ) :
    1 ≤ M * ((2 - β) / (3 / 2)) ^ (N + 1) / (1 - (2 - β) / (3 / 2)) +
      lam * (2 - β) ^ (N + 1) / (1 - β) := by
  have heq := congrArg Complex.re (h.taylorSum_sub_eq β (ball_subset_closedBall h.beta_mem_ball)
    (Complex.ofReal_ne_one.mpr h.beta_lt_one.ne) (N + 1))
  have hp : (lam : ℂ) * (2 - (β : ℂ)) ^ (N + 1) / (1 - (β : ℂ)) =
      ((lam * (2 - β) ^ (N + 1) / (1 - β) : ℝ) : ℂ) := by simp
  rw [hp, Complex.sub_re, Complex.add_re, Complex.ofReal_re] at heq
  have ht := (Complex.re_le_norm _).trans (norm_taylorSum_sub_le (by norm_num) h.regular h.bound
    h.beta_mem_ball (N + 1))
  rw [h.norm_beta_sub_two] at ht
  linarith only [h.one_le_taylorSum_re N, h.beta_nonpos, heq, ht]

/-- The Landau–Siegel Taylor inequality, with an absolute constant `4`, for every
truncation degree `N` (including `N = 0`). -/
theorem finite_estimate (N : ℕ) :
    1 ≤ 4 * M * ((2 - β) / (3 / 2)) ^ (N + 1) + lam * (2 - β) ^ (N + 1) / (1 - β) := by
  refine (h.finite_estimate_exact N).trans (add_le_add ?_ le_rfl)
  let u := (2 - β) / (3 / 2)
  change M * u ^ (N + 1) / (1 - u) ≤ 4 * M * u ^ (N + 1)
  have hu : u ≤ 3 / 4 := by dsimp [u]; linarith [h.beta_lower]
  have hu₀ : 0 ≤ u := by dsimp [u]; linarith [h.beta_lt_one]
  have hM := h.bound_nonneg
  apply (div_le_iff₀ (by linarith : 0 < 1 - u)).2
  calc
    M * u ^ (N + 1) = (4 * M * u ^ (N + 1)) * (1 / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- A power lower bound in terms of any `T ≥ max 1 (8*M)`.
Use degree `⌊4 log T⌋`: the regular tail then costs at most `1/2`, while
the pole amplifies by at most `2 * T^(4*(1-β))`. -/
theorem residue_lower_of_majorant {T : ℝ} (hT : 1 ≤ T) (hMT : 8 * M ≤ T) :
    (1 - β) / 4 * T ^ (-(4 * (1 - β))) ≤ lam := by
  let δ := 1 - β
  let x := 2 - β
  let u := x / (3 / 2)
  let N := ⌊4 * Real.log T⌋₊
  have hδ : 0 < δ := sub_pos.mpr h.beta_lt_one
  have hx : x = δ + 1 := by dsimp [x, δ]; ring
  have hx₀ : 0 ≤ x := by linarith
  have hx₂ : x ≤ 2 := by dsimp [x]; linarith [h.beta_lower]
  have hu₀ : 0 ≤ u := div_nonneg hx₀ (by norm_num)
  have hu : u ≤ -(1 / 4) + 1 := by dsimp [u, x]; linarith [h.beta_lower]
  have hT₀ : 0 < T := by linarith
  have hN₁ : 4 * Real.log T < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN₂ : (N : ℝ) ≤ 4 * Real.log T := Nat.floor_le (by linarith [Real.log_nonneg hT])
  have htail : u ^ (N + 1) ≤ T⁻¹ := calc
    u ^ (N + 1) ≤ Real.exp (-(1 / 4)) ^ (N + 1) :=
      pow_le_pow_left₀ hu₀ (hu.trans (Real.add_one_le_exp _)) _
    _ = Real.exp (((N + 1 : ℕ) : ℝ) * (-(1 / 4))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-Real.log T) := Real.exp_le_exp.mpr (by push_cast; linarith)
    _ = T⁻¹ := by rw [Real.exp_neg, Real.exp_log hT₀]
  have hsmall : 4 * M * u ^ (N + 1) ≤ 1 / 2 := calc
    4 * M * u ^ (N + 1) ≤ 4 * M * T⁻¹ :=
      mul_le_mul_of_nonneg_left htail (by linarith [h.bound_nonneg])
    _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hT₀]; linarith
  have hfinite : 1 ≤ 4 * M * u ^ (N + 1) + lam * x ^ (N + 1) / δ := h.finite_estimate N
  have hhalf : 1 / 2 ≤ lam * x ^ (N + 1) / δ := by linarith only [hfinite, hsmall]
  have hxN : x ^ N ≤ T ^ (4 * δ) := calc
    x ^ N ≤ Real.exp δ ^ N := pow_le_pow_left₀ hx₀ (hx.le.trans (Real.add_one_le_exp _)) _
    _ = Real.exp ((N : ℝ) * δ) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log T * (4 * δ)) :=
      Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hN₂ hδ.le])
    _ = T ^ (4 * δ) := (Real.rpow_def_of_pos hT₀ _).symm
  have hxN' : x ^ (N + 1) ≤ T ^ (4 * δ) * 2 := by
    rw [pow_succ]; exact mul_le_mul hxN hx₂ hx₀ (Real.rpow_nonneg hT₀.le _)
  have hl := ((le_div_iff₀ hδ).1 hhalf).trans (mul_le_mul_of_nonneg_left hxN' h.residue_nonneg)
  change δ / 4 * T ^ (-(4 * δ)) ≤ lam
  rw [Real.rpow_neg hT₀.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hT₀ _)]
  linarith only [hl]

/-- Uniform power form for a polynomial bound on the regular part. After extracting
`1-β`, the multiplicative constant depends only on `B`; the exponent tends to zero
linearly in `1-β`. All powers of `q` are real powers. -/
theorem residue_lower_of_polynomial_bound {B q k : ℝ} (hq : 1 ≤ q) (hk : 0 ≤ k)
    (hM : M ≤ B * q ^ k) :
    (1 - β) / (32 * max 1 B) * q ^ (-(4 * k * (1 - β))) ≤ lam := by
  let A : ℝ := 8 * max 1 B
  have hA : 1 ≤ A := by dsimp [A]; linarith [le_max_left (1 : ℝ) B]
  have hq₀ : 0 ≤ q := by linarith
  have hqk := Real.one_le_rpow hq hk
  have hT : 1 ≤ A * q ^ k := one_le_mul_of_one_le_of_one_le hA hqk
  have hMT : 8 * M ≤ A * q ^ k := calc
    8 * M ≤ 8 * (B * q ^ k) := by linarith
    _ ≤ 8 * (max 1 B * q ^ k) := by gcongr; exact le_max_right _ _
    _ = A * q ^ k := by dsimp [A]; ring
  have hl := h.residue_lower_of_majorant hT hMT
  have hA₀ : 0 ≤ A := by linarith
  rw [Real.mul_rpow hA₀ (Real.rpow_nonneg hq₀ _), ← Real.rpow_mul hq₀,
    show k * (-(4 * (1 - β))) = -(4 * k * (1 - β)) by ring, ← mul_assoc] at hl
  have hfactor : A⁻¹ ≤ A ^ (-(4 * (1 - β))) := calc
    A⁻¹ = A ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hA (by linarith [h.beta_lower])
  apply le_trans ?_ hl
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hq₀ _)
  calc
    (1 - β) / (32 * max 1 B) = (1 - β) / 4 * A⁻¹ := by simp [A, div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (by linarith [h.beta_lt_one])

/-- In particular, a gap small enough that `4*k*(1-β) ≤ ε` gives exponent `-ε`. -/
theorem residue_lower_of_gap {B q k ε : ℝ} (hq : 1 ≤ q) (hk : 0 ≤ k)
    (hM : M ≤ B * q ^ k) (hgap : 4 * k * (1 - β) ≤ ε) :
    (1 - β) / (32 * max 1 B) * q ^ (-ε) ≤ lam := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg hgap)) ?_)
    (h.residue_lower_of_polynomial_bound hq hk hM)
  exact div_nonneg (sub_nonneg.mpr h.beta_lt_one.le) (by positivity)

end Hypotheses

end SiegelTaylor
