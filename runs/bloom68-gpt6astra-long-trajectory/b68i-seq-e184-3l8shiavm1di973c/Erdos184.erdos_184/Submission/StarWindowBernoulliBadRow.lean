import Submission.StarWindowBernoulli

/-!
# Size-biased bad-row debt at the fixed LSMW density

For `0 ≤ q_i ≤ p ≤ 2⁻⁴⁰`, the row indicators are the coordinates of the
constructed product sample. We prove `E[r 1_bad] ≤ p*k*f(k) ≤ 32*p`.
The proof splits off one selected source, then uses a proved finite exponential
bound for the other sources. The exponential parameter `36*log 2` gives the
required `2⁻ᵏ` with elementary rational slack. There is no request independence.

`bad` uses the STRICT threshold `r > k/16`; in particular `k=32,r=2` is good.
The empty row has zero debt even though it fails the deterministic size test.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBernoulli
open FiniteLaw StarWindowFiniteKernel StarWindowScalar

/-- The fixed sampling ceiling, written without negative natural powers. -/
def samplingCap : ℝ := 1 / (2 : ℝ) ^ 40
lemma samplingCap_pos : 0 < samplingCap := by norm_num [samplingCap]
lemma samplingCap_le_one : samplingCap ≤ 1 := by norm_num [samplingCap]

/-- The audited strict bad-row predicate. -/
def bad (k : ℕ) (r : ℝ) : Prop := k < 32 ∨ (k : ℝ) / 16 < r

/-- Small rows have no exponential discount; the zero row still has zero `k`. -/
def rowFactor (k : ℕ) : ℝ := if k < 32 then 1 else (1 / 2 : ℝ) ^ k

lemma rowFactor_nonneg (k : ℕ) : 0 ≤ rowFactor k := by
  unfold rowFactor
  split_ifs <;> positivity

lemma not_bad_at_threshold (k : ℕ) (hk : 32 ≤ k) : ¬bad k ((k : ℝ) / 16) := by
  simp [bad, not_lt.mpr hk]

lemma good_iff (k : ℕ) (r : ℝ) : ¬bad k r ↔ 32 ≤ k ∧ r ≤ (k : ℝ) / 16 := by
  simp only [bad, not_or, not_lt]

lemma rowFactor_budget {p : ℝ} (hp : 0 ≤ p) (k : ℕ) : p * k * rowFactor k ≤ 32 * p := by
  by_cases hk : k < 32
  · rw [rowFactor, if_pos hk, mul_one]
    have hr : (k : ℝ) ≤ 32 := by exact_mod_cast (Nat.le_of_lt hk)
    nlinarith [mul_le_mul_of_nonneg_left hr hp]
  · rw [rowFactor, if_neg hk]
    have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hkpow : (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
      calc
        _ ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    have h := mul_le_mul_of_nonneg_left hkpow hp
    nlinarith

section Sources
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)

/-- Actual selected incidence deferred by this row's failure. -/
def rowDebt (s : Finset ι) (x : ι → Bool) : ℝ :=
  count s x * if bad s.card (count s x) then 1 else 0

lemma rowDebt_nonneg (s : Finset ι) (x : ι → Bool) : 0 ≤ rowDebt s x := by
  unfold rowDebt
  split_ifs
  · simpa only [mul_one] using count_nonneg s x
  · simp

@[simp] lemma rowDebt_empty (x : ι → Bool) : rowDebt (∅ : Finset ι) x = 0 := by
  simp [rowDebt]

lemma count_insert_invariant (s : Finset ι) (i : ι) (hi : i ∉ s)
    (a b : Bool) (z : {j : ι // j ≠ i} → Bool) :
    count s (insertSource i a z) = count s (insertSource i b z) := by
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := by intro he; subst j; exact hi hj
  rw [insertSource_other i a z j hji, insertSource_other i b z j hji]

lemma count_erase (s : Finset ι) (i : ι) (hi : i ∈ s) (x : ι → Bool) :
    count s x = bit (x i) + count (s.erase i) x :=
  (Finset.add_sum_erase s (fun j => bit (x j)) hi).symm

/-- Exact size-bias identity, including a zero-probability distinguished source. -/
lemma sizebias_identity (s : Finset ι) (i : ι) (hi : i ∈ s) (f : ℝ → ℝ) :
    (sample q hq0 hq1).expectation (fun x => bit (x i) * f (count s x)) =
      q i * (sample q hq0 hq1).expectation (fun x => f (1 + count (s.erase i) x)) := by
  calc
    _ = (sample q hq0 hq1).expectation
        (fun x => bit (x i) * f (1 + count (s.erase i) x)) := by
      apply expect_congr_support
      intro x _
      cases hx : x i with
      | false => simp only [bit_false, zero_mul]
      | true => rw [count_erase s i hi]; simp only [hx, bit_true]
    _ = (bernoulli (q i) (hq0 i) (hq1 i)).expectation bit *
        (sample q hq0 hq1).expectation (fun x => f (1 + count (s.erase i) x)) := by
      apply expectation_pi_independent
      intro a b z
      rw [count_insert_invariant (s.erase i) i (by simp) a b z]
    _ = _ := by rw [expect_bit]

/-- Finite Chernoff at the size-biased threshold. The row may have fewer than
`k` entries, and any subset of its probabilities may be zero. -/
theorem sparse_count_tail (s : Finset ι) (k : ℕ) (hsk : s.card ≤ k)
    {p : ℝ} (hp : 0 ≤ p) (hpcap : p ≤ samplingCap) (hqp : ∀ i ∈ s, q i ≤ p) :
    (sample q hq0 hq1).prob (fun x => (k : ℝ) / 32 < count s x) ≤ (1 / 2 : ℝ) ^ k := by
  let t : ℝ := 36 * Real.log 2
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have het : Real.exp t = (2 : ℝ) ^ 36 := by
    change Real.exp ((36 : ℕ) * Real.log 2) = _
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hsum : (∑ i ∈ s, q i) ≤ p * k := by
    calc
      _ ≤ ∑ _i ∈ s, p := Finset.sum_le_sum fun i hi => hqp i hi
      _ = p * s.card := by simp [mul_comm]
      _ ≤ p * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hsk) hp
  have hcoeff : (Real.exp t - 1) * (∑ i ∈ s, q i) ≤ (k : ℝ) / 16 := by
    calc
      _ ≤ (Real.exp t - 1) * (p * k) :=
        mul_le_mul_of_nonneg_left hsum (by rw [het]; norm_num)
      _ ≤ _ := by
        rw [het]
        have hp' := mul_le_mul_of_nonneg_right hpcap (Nat.cast_nonneg (α := ℝ) k)
        norm_num [samplingCap] at hp' ⊢
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hmgf := (count_mgf_le q hq0 hq1 s t).trans (Real.exp_le_exp.mpr hcoeff)
  calc
    _ ≤ Real.exp (-(t * ((k : ℝ) / 32))) *
        (sample q hq0 hq1).expectation (fun x => Real.exp (t * count s x)) :=
      exponential_markov _ _ ht _
    _ ≤ Real.exp (-(t * ((k : ℝ) / 32))) * Real.exp ((k : ℝ) / 16) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(t * ((k : ℝ) / 32)) + (k : ℝ) / 16) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(Real.log 2) * k) := by
      apply Real.exp_le_exp.mpr
      have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hmul := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) k)
      dsimp [t]
      nlinarith
    _ = (1 / 2 : ℝ) ^ k := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num

lemma large_row_one_source (s : Finset ι) (hk : 32 ≤ s.card) (i : ι) (hi : i ∈ s)
    {p : ℝ} (hp : 0 ≤ p) (hpcap : p ≤ samplingCap) (hqp : ∀ j ∈ s, q j ≤ p) :
    (sample q hq0 hq1).expectation
      (fun x => bit (x i) * if bad s.card (count s x) then 1 else 0) ≤
        p * (1 / 2 : ℝ) ^ s.card := by
  have hs := sizebias_identity q hq0 hq1 s i hi (fun r => if bad s.card r then 1 else 0)
  have he : (sample q hq0 hq1).expectation
      (fun x => if bad s.card (1 + count (s.erase i) x) then 1 else 0) =
        (sample q hq0 hq1).prob (fun x => bad s.card (1 + count (s.erase i) x)) :=
    ((sample q hq0 hq1).prob_eq_expectation _).symm
  rw [he] at hs
  rw [hs]
  have htail : (sample q hq0 hq1).prob (fun x => bad s.card (1 + count (s.erase i) x)) ≤
      (1 / 2 : ℝ) ^ s.card := by
    apply (prob_mono (sample q hq0 hq1) (P := fun x => bad s.card (1 + count (s.erase i) x))
      (Q := fun x => (s.card : ℝ) / 32 < count (s.erase i) x) _).trans
      (sparse_count_tail q hq0 hq1 (s.erase i) s.card Finset.card_erase_le hp hpcap
        (fun j hj => hqp j (Finset.mem_of_mem_erase hj)))
    intro x hx
    rcases hx with hx | hx
    · exact False.elim (not_lt.mpr hk hx)
    · have hk' : (32 : ℝ) ≤ s.card := by exact_mod_cast hk
      linarith
  calc
    _ ≤ q i * (1 / 2 : ℝ) ^ s.card := mul_le_mul_of_nonneg_left htail (hq0 i)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hqp i hi) (by positivity)

/-- Main size-biased estimate for the actual mixed Bernoulli product sample. -/
theorem badrow_expectation_le (s : Finset ι) {p : ℝ} (hp : 0 ≤ p)
    (hpcap : p ≤ samplingCap) (hqp : ∀ i ∈ s, q i ≤ p) :
    (sample q hq0 hq1).expectation (rowDebt s) ≤ p * s.card * rowFactor s.card := by
  by_cases hk : s.card < 32
  · have he : rowDebt s = count s := by
      funext x
      simp only [rowDebt, bad, hk, true_or, if_true, mul_one]
    rw [he, expectation_count, rowFactor, if_pos hk, mul_one]
    calc
      _ ≤ ∑ _i ∈ s, p := Finset.sum_le_sum fun i hi => hqp i hi
      _ = _ := by simp [mul_comm]
  · have he : rowDebt s = fun x =>
        ∑ i ∈ s, bit (x i) * if bad s.card (count s x) then 1 else 0 := by
      funext x
      rw [← Finset.sum_mul]
      rfl
    rw [he, expect_sum, rowFactor, if_neg hk]
    calc
      _ ≤ ∑ _i ∈ s, p * (1 / 2 : ℝ) ^ s.card := Finset.sum_le_sum fun i hi =>
        large_row_one_source q hq0 hq1 s (Nat.le_of_not_gt hk) i hi hp hpcap hqp
      _ = _ := by simp; ring

/-- The uniform per-row debt used in normal and exceptional omission sums. -/
theorem badrow_expectation_le_32p (s : Finset ι) {p : ℝ} (hp : 0 ≤ p)
    (hpcap : p ≤ samplingCap) (hqp : ∀ i ∈ s, q i ≤ p) :
    (sample q hq0 hq1).expectation (rowDebt s) ≤ 32 * p :=
  (badrow_expectation_le q hq0 hq1 s hp hpcap hqp).trans (rowFactor_budget hp s.card)

/-- If every entry of a row has zero probability, it makes no request on support. -/
lemma count_zero_on_support (s : Finset ι) (hq : ∀ i ∈ s, q i = 0) (x : ι → Bool)
    (hx : 0 < (sample q hq0 hq1).weight x) : count s x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [zero_source_absent q hq0 hq1 i (hq i hi) x hx, bit_false]

lemma rowDebt_zero_on_support (s : Finset ι) (hq : ∀ i ∈ s, q i = 0) (x : ι → Bool)
    (hx : 0 < (sample q hq0 hq1).weight x) : rowDebt s x = 0 := by
  rw [rowDebt, count_zero_on_support q hq0 hq1 s hq x hx, zero_mul]

end Sources
end StarWindowBernoulli
