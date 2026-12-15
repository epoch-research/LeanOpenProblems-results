import Mathlib

namespace Erdos66

open Filter ArithmeticFunction.vonMangoldt

variable {q : ℕ} {a : ZMod q}

/-- Term of the AP von Mangoldt series at `s = 1 + 1/T`. -/
private noncomputable def apTerm (a : ZMod q) (T : ℝ) (n : ℕ) : ℝ :=
  residueClass a n / (n : ℝ) ^ (1 + T⁻¹)

private lemma apTerm_nonneg (a : ZMod q) (T : ℝ) (n : ℕ) : 0 ≤ apTerm a T n :=
  div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma apTerm_summable (a : ZMod q) {T : ℝ} (hT : 0 < T) :
    Summable (apTerm a T) := by
  have hs : 1 < 1 + T⁻¹ := lt_add_of_pos_right _ (inv_pos.mpr hT)
  exact LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hs

open Complex LSeries in
/-- The continuous remainder after subtracting the pole is bounded on `[1, 2]`.
Thus the sum at scale `T ≥ 1` is `T / φ(q)` up to a uniform additive error. -/
private lemma apTerm_estimate [NeZero q] (ha : IsUnit a) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → |(∑' n, apTerm a T n) - (q.totient : ℝ)⁻¹ * T| ≤ C := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun _ _ ↦ trivial) |>.comp continuous_ofReal.continuousOn fun x hx ↦ by
        simpa only [Set.mem_ofPred_eq, ofReal_re] using hx.1
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont.abs
  refine ⟨C, fun T hT ↦ ?_⟩
  have hs : 1 < 1 + T⁻¹ := lt_add_of_pos_right _ (inv_pos.mpr (zero_lt_one.trans_le hT))
  have hs' : 1 + T⁻¹ ∈ Set.Icc (1 : ℝ) 2 :=
    ⟨hs.le, by linarith [inv_le_one_of_one_le₀ hT]⟩
  -- Identify the real sum with the complex L-series, including the zero term.
  have hreal {x : ℝ} (hx : 1 < x) :
      ∑' n, residueClass a n / (n : ℝ) ^ x =
        (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hx,
      eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
      LSeries, term]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
    · rfl
  unfold apTerm
  rw [hreal hs, add_sub_cancel_left, div_inv_eq_mul, add_sub_cancel_right]
  exact hC ⟨_, hs', rfl⟩

private lemma apTerm_rescale (a : ZMod q) {n : ℕ} (hn : 0 < n) (T U : ℝ) :
    apTerm a T n = Real.exp (Real.log n * (U⁻¹ - T⁻¹)) * apTerm a U n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold apTerm
  rw [← Real.rpow_def_of_pos hn', show U⁻¹ - T⁻¹ = (1 + U⁻¹) - (1 + T⁻¹) by ring,
    Real.rpow_sub hn', div_mul_div_comm, mul_comm _ (residueClass a n),
    mul_div_mul_right _ _ (Real.rpow_pos_of_pos hn' (1 + U⁻¹)).ne']

/-- Outside the target interval, compare the term at scale `10 * X` with
that at `X` for small primes and `20 * X` for large primes. For nonprimes
use a summable majorant independent of `X`. -/
private lemma apTerm_tail_bound (a : ZMod q) {X : ℝ} (hX : 0 < X) (n : ℕ)
    (out : n.Prime → (n : ZMod q) = a → X ≤ Real.log n → 1000 * X < Real.log n) :
    apTerm a (10 * X) n ≤ 3 * apTerm a X n + 1 / 10 * apTerm a (20 * X) n +
      (if n.Prime then 0 else residueClass a n) / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [apTerm]
  by_cases hmod : (n : ZMod q) = a
  swap
  · have hz : residueClass a n = 0 := by simp [residueClass, hmod]
    simp [apTerm, hz]
  have h₁ : 0 ≤ 3 * apTerm a X n := mul_nonneg (by norm_num) (apTerm_nonneg ..)
  have h₂ : 0 ≤ 1 / 10 * apTerm a (20 * X) n := mul_nonneg (by norm_num) (apTerm_nonneg ..)
  by_cases hp : n.Prime
  · rw [if_pos hp, zero_div, add_zero]
    rcases lt_or_ge (Real.log n) X with h | h
    · refine le_add_of_le_of_nonneg ?_ h₂
      rw [apTerm_rescale a hn _ X]
      refine mul_le_mul_of_nonneg_right ?_ (apTerm_nonneg ..)
      refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_one_lt_three.le
      field_simp
      linarith
    · have hlarge := out hp hmod h
      refine le_add_of_nonneg_of_le h₁ ?_
      rw [apTerm_rescale a hn _ (20 * X)]
      refine mul_le_mul_of_nonneg_right ?_ (apTerm_nonneg ..)
      calc
        _ ≤ Real.exp (-50) := by
          apply Real.exp_le_exp.mpr
          field_simp
          linarith
        _ ≤ 1 / 10 := by
          rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.add_one_le_exp 50]
  · rw [if_neg hp]
    refine le_add_of_nonneg_of_le (add_nonneg h₁ h₂) ?_
    refine div_le_div_of_nonneg_left (residueClass_nonneg a _) (Nat.cast_pos.mpr hn) ?_
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_cast) (by simp [hX.le])

/-- Every sufficiently large logarithmic interval `[X, 1000 X]` contains
`log p` for a prime in the given reduced residue class. -/
theorem ap_log_primes {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∀ᶠ X : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ X ≤ Real.log p ∧
      Real.log p ≤ 1000 * X := by
  obtain ⟨C, hC⟩ := apTerm_estimate ha
  let N (n : ℕ) : ℝ := (if n.Prime then 0 else residueClass a n) / n
  have hN : Summable N := summable_residueClass_non_primes_div a
  have hq : 0 < (q.totient : ℝ)⁻¹ := inv_pos.mpr (mod_cast q.totient.pos_of_neZero)
  -- The gap between the main terms is `(10 - 3 - 20 / 10) * X / φ(q)`.
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_gt_atTop ((41 / 10 * C + ∑' n, N n) / (5 * (q.totient : ℝ)⁻¹))] with X hX hgap
  replace hgap := (div_lt_iff₀' (by positivity : 0 < 5 * (q.totient : ℝ)⁻¹)).mp hgap
  have hpos : 0 < X := zero_lt_one.trans_le hX
  by_contra! hmiss
  have A := (apTerm_summable a hpos).mul_left 3
  have B := (apTerm_summable a (show 0 < 20 * X by positivity)).mul_left (1 / 10)
  have D := apTerm_summable a (show 0 < 10 * X by positivity)
  have hsum := D.tsum_le_tsum (fun n ↦ apTerm_tail_bound a hpos n (hmiss n)) ((A.add B).add hN)
  rw [(A.add B).tsum_add hN, A.tsum_add B, tsum_mul_left, tsum_mul_left] at hsum
  have h₁ := (abs_le.mp (hC X hX)).2
  have h₁₀ := (abs_le.mp (hC (10 * X) (by linarith))).1
  have h₂₀ := (abs_le.mp (hC (20 * X) (by linarith))).2
  linarith only [hsum, h₁, h₁₀, h₂₀, hgap]

end Erdos66
