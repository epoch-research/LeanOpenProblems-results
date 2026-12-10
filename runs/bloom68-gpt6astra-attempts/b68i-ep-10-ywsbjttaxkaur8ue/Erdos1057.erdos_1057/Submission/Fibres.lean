import Submission.LambdaTail
import Submission.Counting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exact lambda fibres and a reduction of the Carmichael counting asymptotic

`F x M` counts precisely the Carmichael numbers at real height at most `x`
whose Carmichael-function value is `M`. All such sets are finite. The positive
labels up to `Y` give an exact finite decomposition together with the
large-lambda tail.

The asymptotic results below are reductions, not proofs of the counting
conjecture or of the existence of sufficiently large fibres.
-/

namespace CarmichaelFibres

open Filter
open scoped BigOperators Topology

/-- The exact fibre, with the original Carmichael predicate and inclusive cutoff. -/
def fibre (x : ℝ) (M : ℕ) : Set ℕ :=
  {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x ∧ ArithmeticFunction.carmichael n = M}

@[simp] theorem mem_fibre {n M : ℕ} {x : ℝ} :
    n ∈ fibre x M ↔
      IsCarmichael n ∧ (n : ℝ) ≤ x ∧ ArithmeticFunction.carmichael n = M := Iff.rfl

/-- Finiteness holds at every real height, including negative heights. -/
theorem finite_fibre (x : ℝ) (M : ℕ) : (fibre x M).Finite :=
  (CarmichaelCounting.finite_counted x).subset (fun _ hn => ⟨hn.1, hn.2.1⟩)

/-- The real cardinality of the exact lambda fibre, not a certificate count. -/
noncomputable def F (x : ℝ) (M : ℕ) : ℝ := ((fibre x M).ncard : ℝ)

/-- The real cardinality of the existing, exact large-lambda tail. -/
noncomputable def tailCount (x Y : ℝ) : ℝ :=
  ((CarmichaelLambdaTail.realTail x Y).ncard : ℝ)

theorem F_nonneg (x : ℝ) (M : ℕ) : 0 ≤ F x M := Nat.cast_nonneg _

theorem tailCount_nonneg (x Y : ℝ) : 0 ≤ tailCount x Y := Nat.cast_nonneg _

/-- Every fibre is a subset of the full counted set. -/
theorem F_le_count (x : ℝ) (M : ℕ) : F x M ≤ CarmichaelCounting.count x := by
  apply Nat.cast_le.mpr
  exact Set.ncard_le_ncard (fun _ hn => ⟨hn.1, hn.2.1⟩)
    (CarmichaelCounting.finite_counted x)

theorem tailCount_le_count (x Y : ℝ) : tailCount x Y ≤ CarmichaelCounting.count x :=
  CarmichaelLambdaTail.ncard_realTail_le_count x Y

/-- No Carmichael number has label zero. -/
theorem lambda_pos {n : ℕ} (hn : IsCarmichael n) :
    0 < ArithmeticFunction.carmichael n :=
  CarmichaelProgression.carmichael_pos (Nat.zero_lt_one.trans (CarmichaelCertificates.gt_one hn))

@[simp] theorem fibre_zero (x : ℝ) : fibre x 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro n hn
  exact (lambda_pos hn.1).ne' hn.2.2

@[simp] theorem F_zero (x : ℝ) : F x 0 = 0 := by simp [F]

/-- A finset representation used only to prove the finite counting identities. -/
theorem F_eq_card_filter (x : ℝ) (M : ℕ) :
    F x M = (((CarmichaelCounting.finite_counted x).toFinset.filter
      (fun n => ArithmeticFunction.carmichael n = M)).card : ℝ) := by
  have h : (finite_fibre x M).toFinset =
      (CarmichaelCounting.finite_counted x).toFinset.filter
        (fun n => ArithmeticFunction.carmichael n = M) := by
    ext n
    simp [fibre, CarmichaelCounting.counted, and_assoc]
  rw [F, Set.ncard_eq_toFinset_card _ (finite_fibre x M), h]

/-- Exact decomposition into the positive labels at most `floor Y` and the
strict large-lambda tail. No sign assumption on the height `x` is needed. -/
theorem count_eq_sum_F_add_tail {x Y : ℝ} (hY : 0 ≤ Y) :
    CarmichaelCounting.count x =
      (∑ M ∈ Finset.Icc 1 ⌊Y⌋₊, F x M) + tailCount x Y := by
  classical
  let S := (CarmichaelCounting.finite_counted x).toFinset
  let L := Finset.Icc 1 ⌊Y⌋₊
  have htail : S.filter (fun n => ¬ ArithmeticFunction.carmichael n ∈ L) =
      (CarmichaelLambdaTail.finite_realTail x Y).toFinset := by
    ext n
    by_cases hn : IsCarmichael n
    · have hp : 1 ≤ ArithmeticFunction.carmichael n := lambda_pos hn
      simp [S, L, CarmichaelCounting.counted, hn, hp, Nat.le_floor_iff hY]
    · simp [S, CarmichaelCounting.counted, hn]
  have hcard : S.card =
      (∑ M ∈ L, (S.filter (fun n => ArithmeticFunction.carmichael n = M)).card) +
        (CarmichaelLambdaTail.realTail x Y).ncard := by
    rw [Finset.sum_card_fiberwise_eq_card_filter,
      Set.ncard_eq_toFinset_card _ (CarmichaelLambdaTail.finite_realTail x Y), ← htail]
    exact (Finset.card_filter_add_card_filter_not
      (fun n => ArithmeticFunction.carmichael n ∈ L)).symm
  rw [CarmichaelCounting.count,
    Set.ncard_eq_toFinset_card _ (CarmichaelCounting.finite_counted x)]
  simp_rw [F_eq_card_filter]
  unfold tailCount
  exact_mod_cast hcard

/-- Including the zero label gives the equivalent sum over all `M ≤ floor Y`.
Its summand at zero vanishes, rather than costing an extra pigeonhole. -/
theorem count_eq_sum_range_F_add_tail {x Y : ℝ} (hY : 0 ≤ Y) :
    CarmichaelCounting.count x =
      (∑ M ∈ Finset.range (⌊Y⌋₊ + 1), F x M) + tailCount x Y := by
  rw [count_eq_sum_F_add_tail hY]
  congr 1
  apply Finset.sum_subset
  · intro M hM
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_Icc.mp hM).2)
  · intro M hM hnot
    have hM0 : M = 0 := by
      have hMle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
      simp only [Finset.mem_Icc, not_and] at hnot
      omega
    subst M
    exact F_zero x

/-- In particular, the requested finite upper decomposition. -/
theorem count_le_sum_F_add_tail {x Y : ℝ} (hY : 0 ≤ Y) :
    CarmichaelCounting.count x ≤
      (∑ M ∈ Finset.Icc 1 ⌊Y⌋₊, F x M) + tailCount x Y :=
  (count_eq_sum_F_add_tail hY).le

/-- Finite pigeonhole with exactly `floor Y` possible positive labels. The
threshold `A` may be any real number. -/
theorem exists_F_ge_of_floor_mul_add_tail_le {x Y A : ℝ} (hY : 1 ≤ Y)
    (h : (⌊Y⌋₊ : ℝ) * A + tailCount x Y ≤ CarmichaelCounting.count x) :
    ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ Y ∧ A ≤ F x M := by
  have hfloor : 1 ≤ ⌊Y⌋₊ := (Nat.one_le_floor_iff _).2 hY
  have hne : (Finset.Icc 1 ⌊Y⌋₊).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hfloor⟩⟩
  have hsum : (∑ _M ∈ Finset.Icc 1 ⌊Y⌋₊, A) ≤
      ∑ M ∈ Finset.Icc 1 ⌊Y⌋₊, F x M := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
    have heq := count_eq_sum_F_add_tail (x := x) (zero_le_one.trans hY)
    linarith
  obtain ⟨M, hM, hAM⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨M, (Finset.mem_Icc.mp hM).1,
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hM).2).trans
      (Nat.floor_le (zero_le_one.trans hY)), hAM⟩

/-- A real-cutoff version of finite pigeonhole, using `floor Y ≤ Y`. -/
theorem exists_F_ge_of_mul_add_tail_le {x Y A : ℝ} (hY : 1 ≤ Y) (hA : 0 ≤ A)
    (h : Y * A + tailCount x Y ≤ CarmichaelCounting.count x) :
    ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ Y ∧ A ≤ F x M := by
  apply exists_F_ge_of_floor_mul_add_tail_le hY
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans hY)) hA) le_rfl).trans h

/-- Some small label carries at least the residual count divided by `Y`. -/
theorem exists_F_ge_average {x Y : ℝ} (hY : 1 ≤ Y) :
    ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ Y ∧
      (CarmichaelCounting.count x - tailCount x Y) / Y ≤ F x M := by
  apply exists_F_ge_of_mul_add_tail_le hY
  · exact div_nonneg (sub_nonneg.mpr (tailCount_le_count x Y)) (zero_le_one.trans hY)
  · rw [mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le hY))]
    exact (sub_add_cancel _ _).le

/-- The logarithmic factor is dominated by any fixed positive power gap.
This is a real-filter limit, with no number-theoretic hypothesis. -/
theorem log_mul_rpow_div_rpow_tendsto_zero {q r : ℝ} (hqr : q < r) :
    Tendsto (fun x : ℝ => (4 + Real.log x) * x ^ q / x ^ r) atTop (𝓝 0) := by
  have hc : Tendsto (fun x : ℝ => (4 : ℝ) / x ^ (r - q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (sub_pos.mpr hqr))
  have hl := (isLittleO_log_rpow_atTop (sub_pos.mpr hqr)).tendsto_div_nhds_zero
  have hsum : Tendsto (fun x : ℝ => 4 / x ^ (r - q) + Real.log x / x ^ (r - q))
      atTop (𝓝 0) := by simpa using hc.add hl
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← add_div, Real.rpow_sub hx, div_div_eq_mul_div]

/-- Unconditional decay of the actual large-lambda tail relative to any power
strictly above the optimized exponent. -/
theorem tail_div_rpow_tendsto_zero {b r : ℝ} (hb : 0 < b)
    (hqr : (1 + b) / (1 + 2 * b) < r) :
    Tendsto (fun x : ℝ => tailCount x (x ^ b) / x ^ r) atTop (𝓝 0) := by
  have ha : 0 < b / (1 + 2 * b) := div_pos hb (by linarith)
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact div_nonneg (tailCount_nonneg x (x ^ b)) (Real.rpow_nonneg hx r)
  · filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop ha).eventually_ge_atTop 2] with x hx hp
    exact div_le_div_of_nonneg_right
      (CarmichaelLambdaTail.ncard_realTail_le_optimized hx hb hp)
      (Real.rpow_nonneg (zero_le_one.trans hx) r)
  · exact log_mul_rpow_div_rpow_tendsto_zero hqr

/-- A quantitative eventual implication from just one power lower bound at
height `x`. It retains the fixed small label exponent `b` and the factor `1/2`.
The cutoff beyond which this holds depends only on `b` and `δ`, not on a
hypothesis about the full counting asymptotic. -/
theorem eventually_exists_F_ge_of_power_lower {b δ : ℝ} (hb : 0 < b)
    (hδ : δ < b / (1 + 2 * b)) :
    ∀ᶠ x : ℝ in atTop, x ^ (1 - δ) ≤ CarmichaelCounting.count x →
      ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ x ^ b ∧
        (1 / 2 : ℝ) * x ^ (1 - δ - b) ≤ F x M := by
  have hden : 0 < 1 + 2 * b := by linarith
  have hqr : (1 + b) / (1 + 2 * b) < 1 - δ := by
    apply (div_lt_iff₀ hden).2
    have hδ' := (lt_div_iff₀ hden).mp hδ
    nlinarith
  have ht := (tail_div_rpow_tendsto_zero hb hqr).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with x ht hx hcount
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have htail : tailCount x (x ^ b) ≤ (1 / 2 : ℝ) * x ^ (1 - δ) :=
    ((div_lt_iff₀ (Real.rpow_pos_of_pos hxpos _)).mp ht).le
  apply exists_F_ge_of_mul_add_tail_le (Real.one_le_rpow hx hb.le)
    (by positivity)
  have hmul : x ^ b * ((1 / 2 : ℝ) * x ^ (1 - δ - b)) =
      (1 / 2 : ℝ) * x ^ (1 - δ) := by
    calc
      x ^ b * ((1 / 2 : ℝ) * x ^ (1 - δ - b)) =
          (1 / 2 : ℝ) * (x ^ b * x ^ (1 - δ - b)) := by ring
      _ = (1 / 2 : ℝ) * x ^ (1 - δ) := by
        rw [← Real.rpow_add hxpos]
        congr 2
        ring
  rw [hmul]
  linarith

/-- Explicit sufficient power-lower hypothesis for eventual large fibres.
The inequalities on the three fixed exponents show exactly the losses from
the large-lambda tail and from pigeonhole. -/
theorem eventually_large_fibre_of_power_lower {b δ ε : ℝ}
    (hb : 0 < b) (hδpos : 0 < δ) (hδ : δ < b / (1 + 2 * b))
    (hloss : δ + b < ε)
    (hcount : ∀ᶠ x : ℝ in atTop, x ^ (1 - δ) ≤ CarmichaelCounting.count x) :
    ∀ᶠ x : ℝ in atTop, ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ x ^ ε ∧
      x ^ (1 - ε) ≤ F x M := by
  have hgap : 0 < ε - δ - b := by linarith
  filter_upwards [eventually_exists_F_ge_of_power_lower hb hδ, hcount,
    (tendsto_rpow_atTop hgap).eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℝ)] with x hfind hc hp hx
  obtain ⟨M, hMpos, hM, hF⟩ := hfind hc
  refine ⟨M, hMpos, hM.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith)), ?_⟩
  apply le_trans _ hF
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hproduct : x ^ (1 - ε) * x ^ (ε - δ - b) = x ^ (1 - δ - b) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have htwice : 2 * x ^ (1 - ε) ≤ x ^ (1 - δ - b) := by
    calc
      2 * x ^ (1 - ε) = x ^ (1 - ε) * 2 := mul_comm _ _
      _ ≤ x ^ (1 - ε) * x ^ (ε - δ - b) :=
        mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 - δ - b) := hproduct
  linarith

/-- Exact reduction of the logarithmic counting conjecture to large exact
fibres with subpower labels. Neither side is asserted unconditionally. -/
theorem count_limit_iff_eventually_large_fibre :
    Tendsto (fun x : ℝ => Real.log (CarmichaelCounting.count x) / Real.log x)
      atTop (𝓝 1) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      ∃ M : ℕ, (M : ℝ) ≤ x ^ ε ∧ x ^ (1 - ε) ≤ F x M := by
  constructor
  · intro hlimit ε hε
    let b : ℝ := ε / 2
    let a : ℝ := b / (1 + 2 * b)
    let δ : ℝ := min a b / 2
    have hb : 0 < b := by dsimp [b]; positivity
    have ha : 0 < a := by dsimp [a]; positivity
    have hδpos : 0 < δ := by dsimp [δ]; exact half_pos (lt_min ha hb)
    have hδa : δ < b / (1 + 2 * b) := by
      change δ < a
      have hmin := min_le_left a b
      dsimp [δ]
      linarith
    have hloss : δ + b < ε := by
      have hmin := min_le_right a b
      have hbε : 2 * b = ε := by dsimp [b]; ring
      dsimp [δ]
      linarith
    have hcount := (CarmichaelCounting.count_limit_iff_power_lower.mp hlimit) δ hδpos
    filter_upwards [eventually_large_fibre_of_power_lower hb hδpos hδa hloss hcount]
      with x hx
    obtain ⟨M, _, hM, hF⟩ := hx
    exact ⟨M, hM, hF⟩
  · intro hfibres
    apply CarmichaelCounting.count_limit_iff_power_lower.mpr
    intro ε hε
    filter_upwards [hfibres ε hε] with x hx
    obtain ⟨M, _, hF⟩ := hx
    exact hF.trans (F_le_count x M)

/-- A uniform strict upper bound on all small-label fibres at arbitrarily
large heights contradicts the counting limit. The upper bound is an explicit
hypothesis, not an assertion about these fibres. -/
theorem not_count_limit_of_frequently_uniform_F_lt {ε : ℝ} (hε : 0 < ε)
    (hupper : ∃ᶠ x : ℝ in atTop,
      ∀ M : ℕ, (M : ℝ) ≤ x ^ ε → F x M < x ^ (1 - ε)) :
    ¬ Tendsto (fun x : ℝ => Real.log (CarmichaelCounting.count x) / Real.log x)
      atTop (𝓝 1) := by
  intro hlimit
  have hlower := (count_limit_iff_eventually_large_fibre.mp hlimit) ε hε
  obtain ⟨x, hu, M, hM, hF⟩ := (hupper.and_eventually hlower).exists
  exact (not_lt_of_ge hF) (hu M hM)

/-- The same obstruction with “arbitrarily large” written using real cutoffs. -/
theorem not_count_limit_of_arbitrarily_large_uniform_F_lt {ε : ℝ} (hε : 0 < ε)
    (hupper : ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      ∀ M : ℕ, (M : ℝ) ≤ x ^ ε → F x M < x ^ (1 - ε)) :
    ¬ Tendsto (fun x : ℝ => Real.log (CarmichaelCounting.count x) / Real.log x)
      atTop (𝓝 1) :=
  not_count_limit_of_frequently_uniform_F_lt hε (frequently_atTop.mpr hupper)

end CarmichaelFibres
