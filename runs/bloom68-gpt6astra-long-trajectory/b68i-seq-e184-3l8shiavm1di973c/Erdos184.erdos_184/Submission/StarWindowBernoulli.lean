import Submission.StarWindowScalarAdapted

/-!
# Actual finite Bernoulli source sampling

The sample space is the full Boolean assignment to the original source
labels. Probabilities may vary and may be zero. Overlapping row counts are
linear forms in this ONE sample; they are not declared independent.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBernoulli
open FiniteLaw StarWindowFiniteKernel StarWindowScalar

/-- Real-valued selected-source indicator. -/
def bit (x : Bool) : ℝ := if x = true then 1 else 0
@[simp] lemma bit_true : bit true = 1 := by simp [bit]
@[simp] lemma bit_false : bit false = 0 := by simp [bit]
lemma bit_nonneg (x : Bool) : 0 ≤ bit x := by cases x <;> norm_num
lemma bit_le_one (x : Bool) : bit x ≤ 1 := by cases x <;> norm_num

/-- One actual Bernoulli draw, including the endpoints zero and one. -/
def bernoulli (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Distribution Bool where
  weight x := if x = true then p else 1 - p
  nonneg x := by split_ifs; exact h0; exact sub_nonneg.mpr h1
  total := by simp

lemma expect_bernoulli (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    (bernoulli p h0 h1).expectation f = p * f true + (1 - p) * f false := by
  simp [Distribution.expectation, bernoulli]

@[simp] lemma expect_bit (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulli p h0 h1).expectation bit = p := by rw [expect_bernoulli]; simp

lemma expect_exp_bit (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℝ) :
    (bernoulli p h0 h1).expectation (fun x => Real.exp (t * bit x)) =
      1 + p * (Real.exp t - 1) := by
  rw [expect_bernoulli]
  simp only [bit_true, bit_false, mul_one, mul_zero, Real.exp_zero]
  ring

section Sources
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)

/-- The original independent product sample, before any success conditioning. -/
def sample : Distribution (ι → Bool) := piLaw (fun i => bernoulli (q i) (hq0 i) (hq1 i))

/-- A deterministic weighted SOURCE sum. -/
def weighted (a : ι → ℝ) (x : ι → Bool) : ℝ := ∑ i, a i * bit (x i)

/-- Selected cardinality in a deterministic row. -/
def count (s : Finset ι) (x : ι → Bool) : ℝ := ∑ i ∈ s, bit (x i)

@[simp] lemma count_empty (x : ι → Bool) : count (∅ : Finset ι) x = 0 := by simp [count]

lemma count_nonneg (s : Finset ι) (x : ι → Bool) : 0 ≤ count s x :=
  Finset.sum_nonneg fun i _ => bit_nonneg (x i)

lemma count_le_card (s : Finset ι) (x : ι → Bool) : count s x ≤ s.card := by
  calc
    _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ => bit_le_one (x i)
    _ = _ := by simp

lemma count_eq_card (s : Finset ι) (x : ι → Bool) :
    count s x = (s.filter (fun i => x i = true)).card := by
  exact Finset.sum_boole (fun i => x i = true) s

lemma count_eq_weighted (s : Finset ι) (x : ι → Bool) :
    count s x = weighted (fun i => if i ∈ s then 1 else 0) x := by
  simp [weighted, count, ite_mul]

lemma sample_expect_bit (i : ι) : (sample q hq0 hq1).expectation (fun x => bit (x i)) = q i := by
  rw [sample, expectation_pi_coordinate, expect_bit]

lemma sample_prob_true (i : ι) : (sample q hq0 hq1).prob (fun x => x i = true) = q i := by
  rw [Distribution.prob_eq_expectation]
  calc
    _ = (sample q hq0 hq1).expectation (fun x => bit (x i)) := by
      congr 1
      funext x
      cases x i <;> simp [bit]
    _ = q i := sample_expect_bit q hq0 hq1 i

/-- A zero-probability source really is absent at every positive-support sample. -/
lemma zero_source_absent (i : ι) (hi : q i = 0) (x : ι → Bool)
    (hx : 0 < (sample q hq0 hq1).weight x) : x i = false := by
  cases he : x i with
  | false => rfl
  | true =>
    have h := (sample q hq0 hq1).weight_le_prob (fun y => y i = true) he
    rw [sample_prob_true, hi] at h
    exact False.elim (not_le_of_gt hx h)

lemma expectation_weighted (a : ι → ℝ) :
    (sample q hq0 hq1).expectation (weighted a) = ∑ i, a i * q i := by
  unfold weighted
  rw [expect_sum]
  simp only [expect_mul, sample_expect_bit]

lemma expectation_count (s : Finset ι) :
    (sample q hq0 hq1).expectation (count s) = ∑ i ∈ s, q i := by
  unfold count
  rw [expect_sum]
  simp only [sample_expect_bit]

/-- Exact factorization of the weighted-source MGF, for any real parameter. -/
lemma weighted_mgf (a : ι → ℝ) (t : ℝ) :
    (sample q hq0 hq1).expectation (fun x => Real.exp (t * weighted a x)) =
      ∏ i, (1 + q i * (Real.exp (t * a i) - 1)) := by
  simp only [sample, weighted, Finset.mul_sum, ← mul_assoc]
  rw [independent_mgf_factor (fun i => bernoulli (q i) (hq0 i) (hq1 i))
    (fun i y => (t * a i) * bit y)]
  simp only [expect_exp_bit]

lemma weighted_mgf_le (a : ι → ℝ) (t : ℝ) :
    (sample q hq0 hq1).expectation (fun x => Real.exp (t * weighted a x)) ≤
      Real.exp (∑ i, q i * (Real.exp (t * a i) - 1)) := by
  rw [weighted_mgf, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _
    have h := mul_nonneg (hq0 i) (Real.exp_pos (t * a i)).le
    linarith [hq1 i]
  · intro i _
    simpa only [add_comm] using Real.add_one_le_exp (q i * (Real.exp (t * a i) - 1))

lemma count_mgf_le (s : Finset ι) (t : ℝ) :
    (sample q hq0 hq1).expectation (fun x => Real.exp (t * count s x)) ≤
      Real.exp ((Real.exp t - 1) * ∑ i ∈ s, q i) := by
  simp_rw [count_eq_weighted]
  have h := weighted_mgf_le q hq0 hq1 (fun i => if i ∈ s then 1 else 0) t
  simpa only [mul_ite, mul_one, mul_zero, apply_ite Real.exp, Real.exp_zero, ite_sub,
    sub_self, Finset.sum_ite_mem_eq, ← Finset.sum_mul, mul_comm] using h

/-- Weighted-source Chernoff. All correlations between requests from the same
source are absorbed into its deterministic coefficient `a i`. -/
theorem weighted_source_tail (a : ι → ℝ) {b m : ℝ} (hb : 0 < b)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b) (hm : (∑ i, a i * q i) ≤ m) (s : ℝ) :
    (sample q hq0 hq1).prob (fun x => 2 * m + b * s < weighted a x) ≤ Real.exp (-s) := by
  apply independent_tail _ (fun i x => a i * bit x) hb _ _ s
  · intro i x _
    cases x with
    | false => simp only [bit_false, mul_zero]; exact ⟨le_rfl, hb.le⟩
    | true => simpa only [bit_true, mul_one] using ha i
  · simpa only [expect_mul, expect_bit] using hm

/-- Selected-cardinality upper tail with probabilities at most `p`. -/
theorem selected_upper_tail (r : Finset ι) {p : ℝ} (_hp : 0 ≤ p)
    (hqp : ∀ i ∈ r, q i ≤ p) (s : ℝ) :
    (sample q hq0 hq1).prob (fun x => 2 * (p * r.card) + s < count r x) ≤ Real.exp (-s) := by
  have h := weighted_source_tail q hq0 hq1 (fun i => if i ∈ r then 1 else 0)
    (b := 1) (m := p * r.card) (by norm_num)
    (fun i => by split_ifs <;> norm_num) (by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem_eq]
      calc
        (∑ i ∈ r, q i) ≤ ∑ _i ∈ r, p := Finset.sum_le_sum fun i hi => hqp i hi
        _ = p * r.card := by simp [mul_comm]) s
  simpa only [one_mul, ← count_eq_weighted] using h

lemma exp_neg_one_le : Real.exp (-1) ≤ (3 / 8 : ℝ) := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos 1)).2
  linarith [Real.exp_one_gt_d9]

/-- Selected-cardinality lower Chernoff, also for mixed/zero probabilities.
No conditioning on a prescribed total cardinality is used. -/
theorem selected_lower_tail (r : Finset ι) :
    (sample q hq0 hq1).prob (fun x => count r x < (∑ i ∈ r, q i) / 2) ≤
      Real.exp (-(∑ i ∈ r, q i) / 8) := by
  let m : ℝ := ∑ i ∈ r, q i
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => hq0 i
  have h := exponential_markov (sample q hq0 hq1) (fun x => -count r x)
    (t := 1) (by norm_num) (-m / 2)
  simp only [one_mul, neg_div, neg_neg, neg_lt_neg_iff] at h
  change (sample q hq0 hq1).prob (fun x => count r x < m / 2) ≤ Real.exp (-m / 8)
  calc
    _ ≤ Real.exp (m / 2) * (sample q hq0 hq1).expectation (fun x => Real.exp (-count r x)) := h
    _ ≤ Real.exp (m / 2) * Real.exp ((Real.exp (-1) - 1) * m) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa only [neg_one_mul] using count_mgf_le q hq0 hq1 r (-1)
    _ ≤ Real.exp (-m / 8) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc := mul_le_mul_of_nonneg_right exp_neg_one_le hm
      change m / 2 + (Real.exp (-1) - 1) * m ≤ -m / 8
      linarith

/-- Multiplicative selected-cardinality upper Chernoff. Unlike the additive
`+s` form, this gives an exponentially small failure probability at `2*M`. -/
theorem selected_upper_double (r : Finset ι) {M : ℝ} (hM : 0 ≤ M)
    (hmean : (∑ i ∈ r, q i) ≤ M) :
    (sample q hq0 hq1).prob (fun x => 2 * M < count r x) ≤ Real.exp (-M / 4) := by
  have ht : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hmgf := count_mgf_le q hq0 hq1 r (Real.log 2)
  rw [Real.exp_log (by norm_num)] at hmgf
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hmgf
  calc
    _ ≤ Real.exp (-(Real.log 2 * (2 * M))) *
        (sample q hq0 hq1).expectation (fun x => Real.exp (Real.log 2 * count r x)) :=
      exponential_markov _ _ ht _
    _ ≤ Real.exp (-(Real.log 2 * (2 * M))) * Real.exp M :=
      mul_le_mul_of_nonneg_left (hmgf.trans (Real.exp_le_exp.mpr hmean)) (Real.exp_pos _).le
    _ ≤ Real.exp (-M / 4) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hl : (5 / 8 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h := mul_le_mul_of_nonneg_right hl hM
      nlinarith

/-- A deterministic lower mean estimate is enough for the retirement-count test. -/
theorem selected_lower_of_mean_ge (r : Finset ι) {m : ℝ}
    (hmean : m ≤ ∑ i ∈ r, q i) :
    (sample q hq0 hq1).prob (fun x => count r x < m / 2) ≤ Real.exp (-m / 8) := by
  calc
    _ ≤ (sample q hq0 hq1).prob (fun x => count r x < (∑ i ∈ r, q i) / 2) :=
      prob_mono _ fun x hx => lt_of_lt_of_le hx (by linarith)
    _ ≤ Real.exp (-(∑ i ∈ r, q i) / 8) := selected_lower_tail q hq0 hq1 r
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Two-sided selected-cardinality control under the ORIGINAL sample. -/
theorem selected_cardinality_window (r : Finset ι) {m M : ℝ} (hM : 0 ≤ M)
    (hlo : m ≤ ∑ i ∈ r, q i) (hhi : (∑ i ∈ r, q i) ≤ M) :
    (sample q hq0 hq1).prob (fun x => count r x < m / 2 ∨ 2 * M < count r x) ≤
      Real.exp (-m / 8) + Real.exp (-M / 4) :=
  (prob_or_le _ _ _).trans (add_le_add
    (selected_lower_of_mean_ge q hq0 hq1 r hlo) (selected_upper_double q hq0 hq1 r hM hhi))

/-- Any finite row system can be regrouped by original sources. -/
lemma source_form_rearrange {R : Type*} (r : Finset R) (c : R → ι → ℝ) (w : R → ℝ)
    (x : ι → Bool) :
    (∑ j ∈ r, w j * ∑ i, c j i * bit (x i)) =
      weighted (fun i => ∑ j ∈ r, w j * c j i) x := by
  simp only [weighted, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Chernoff for possibly perfectly correlated row/request counts. Independence
is required only of the underlying product SOURCES used in `sample`. -/
theorem correlated_source_form_tail {R : Type*} (r : Finset R) (c : R → ι → ℝ) (w : R → ℝ)
    {b m : ℝ} (hb : 0 < b)
    (ha : ∀ i, 0 ≤ (∑ j ∈ r, w j * c j i) ∧ (∑ j ∈ r, w j * c j i) ≤ b)
    (hm : (∑ i, (∑ j ∈ r, w j * c j i) * q i) ≤ m) (s : ℝ) :
    (sample q hq0 hq1).prob (fun x =>
      2 * m + b * s < ∑ j ∈ r, w j * ∑ i, c j i * bit (x i)) ≤ Real.exp (-s) := by
  simp_rw [source_form_rearrange]
  exact weighted_source_tail q hq0 hq1 _ hb ha hm s

end Sources
end StarWindowBernoulli
