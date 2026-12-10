import Submission.BernoulliVariance

/-!
# Finite Bernoulli count concentration

Exact exponential moments and finite Markov/Chernoff inequalities for the
recursive product expectation from `BernoulliVariance`. Independence is proved
by finite recursion, never assumed. All probability inequalities include the
empty cube and both endpoints of the Bernoulli parameter.

Auxiliary support for local sampling arguments, not a solution to Erdős 184.
-/

open scoped BigOperators
open BernoulliVariance

namespace BernoulliConcentration

noncomputable section

/-- The number of true coordinates. -/
def count {n : ℕ} (w : Cube n) : ℕ :=
  ∑ i : Fin n, if w i then 1 else 0

@[simp] theorem count_zero (w : Cube 0) : count w = 0 := by
  simp [count]

@[simp] theorem count_cons_false {n : ℕ} (w : Cube n) :
    count (Fin.cons false w) = count w := by
  unfold count
  rw [Fin.sum_univ_succ]
  simp

@[simp] theorem count_cons_true {n : ℕ} (w : Cube n) :
    count (Fin.cons true w) = 1 + count w := by
  unfold count
  rw [Fin.sum_univ_succ]
  simp

/-- The exact expectation is an algebraic identity for every real parameter. -/
@[simp] theorem expect_count (q : ℝ) (n : ℕ) :
    expect q (fun w : Cube n => (count w : ℝ)) = q * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [expect_succ, count_cons_false, count_cons_true, Nat.cast_add,
        Nat.cast_one, expect_add, expect_const, ih, Nat.cast_add, Nat.cast_one]
      ring

/-- Exact count MGF, with no interval or sign restrictions on `q` or `t`. -/
theorem mgf_count (q t : ℝ) (n : ℕ) :
    expect q (fun w : Cube n => Real.exp (t * (count w : ℝ))) =
      (1 - q + q * Real.exp t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [expect_succ, count_cons_false, count_cons_true, Nat.cast_add,
        Nat.cast_one, mul_add, mul_one, Real.exp_add, expect_const_mul, ih, pow_succ]
      ring

/-- Nonnegativity of the single-coordinate MGF base, including negative `t`. -/
theorem mgf_base_nonneg (q t : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ 1 - q + q * Real.exp t :=
  add_nonneg (sub_nonneg.mpr hq1) (mul_nonneg hq0 (Real.exp_nonneg t))

/-- The standard exponential upper bound on a binomial MGF. -/
theorem mgf_count_le (q t : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    expect q (fun w : Cube n => Real.exp (t * (count w : ℝ))) ≤
      Real.exp ((q * n) * (Real.exp t - 1)) := by
  rw [mgf_count]
  calc
    (1 - q + q * Real.exp t) ^ n ≤ (Real.exp (q * (Real.exp t - 1))) ^ n := by
      apply pow_le_pow_left₀ (mgf_base_nonneg q t hq0 hq1)
      have h := Real.add_one_le_exp (q * (Real.exp t - 1))
      nlinarith only [h]
    _ = Real.exp ((q * n) * (Real.exp t - 1)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- Probability of an event is the expectation of its `0/1` indicator. -/
def prob (q : ℝ) {n : ℕ} (A : Cube n → Prop) : ℝ := by
  classical
  exact expect q (fun w => if A w then 1 else 0)

@[simp] theorem prob_false (q : ℝ) (n : ℕ) :
    prob q (fun _ : Cube n => False) = 0 := by simp [prob]

@[simp] theorem prob_true (q : ℝ) (n : ℕ) :
    prob q (fun _ : Cube n => True) = 1 := by simp [prob]

theorem prob_nonneg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (A : Cube n → Prop) : 0 ≤ prob q A := by
  apply expect_nonneg q hq0 hq1
  intro w
  split_ifs <;> norm_num

theorem prob_le_one (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (A : Cube n → Prop) : prob q A ≤ 1 := by
  classical
  change expect q (fun w => if A w then 1 else 0) ≤ 1
  rw [← expect_const q n 1]
  apply expect_mono q hq0 hq1
  intro w
  split_ifs <;> norm_num

theorem prob_mono (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} {A B : Cube n → Prop} (h : ∀ w, A w → B w) :
    prob q A ≤ prob q B := by
  apply expect_mono q hq0 hq1
  intro w
  by_cases ha : A w <;> by_cases hb : B w <;> simp_all

/-- Finite Markov inequality for an arbitrary nonnegative random variable. -/
theorem markov (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (f : Cube n → ℝ) (hf : ∀ w, 0 ≤ f w)
    (a : ℝ) (ha : 0 < a) :
    prob q (fun w => a ≤ f w) ≤ expect q f / a := by
  unfold prob
  rw [le_div_iff₀ ha, mul_comm, ← expect_const_mul]
  apply expect_mono q hq0 hq1
  intro w
  by_cases h : a ≤ f w
  · simpa only [if_pos h, mul_one] using h
  · simpa only [if_neg h, mul_zero] using hf w

/-- Upper Chernoff bound with any nonnegative exponential parameter. -/
theorem chernoff_ge (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (f : Cube n → ℝ) (a t : ℝ) (ht : 0 ≤ t) :
    prob q (fun w => a ≤ f w) ≤
      Real.exp (-t * a) * expect q (fun w => Real.exp (t * f w)) := by
  calc
    _ ≤ prob q (fun w => Real.exp (t * a) ≤ Real.exp (t * f w)) :=
      prob_mono q hq0 hq1 (fun w h => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left h ht))
    _ ≤ expect q (fun w => Real.exp (t * f w)) / Real.exp (t * a) :=
      markov q hq0 hq1 _ (fun w => Real.exp_nonneg _) _ (Real.exp_pos _)
    _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

/-- Lower Chernoff bound with any nonpositive exponential parameter. -/
theorem chernoff_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (f : Cube n → ℝ) (a t : ℝ) (ht : t ≤ 0) :
    prob q (fun w => f w ≤ a) ≤
      Real.exp (-t * a) * expect q (fun w => Real.exp (t * f w)) := by
  calc
    _ ≤ prob q (fun w => Real.exp (t * a) ≤ Real.exp (t * f w)) :=
      prob_mono q hq0 hq1 (fun w h => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left h ht))
    _ ≤ expect q (fun w => Real.exp (t * f w)) / Real.exp (t * a) :=
      markov q hq0 hq1 _ (fun w => Real.exp_nonneg _) _ (Real.exp_pos _)
    _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

/-- Count upper tail with a free nonnegative exponential parameter. -/
theorem count_ge_le_exp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (a t : ℝ) (ht : 0 ≤ t) :
    prob q (fun w : Cube n => a ≤ (count w : ℝ)) ≤
      Real.exp ((q * n) * (Real.exp t - 1) - t * a) := by
  calc
    _ ≤ Real.exp (-t * a) * expect q (fun w : Cube n =>
        Real.exp (t * (count w : ℝ))) := chernoff_ge q hq0 hq1 _ a t ht
    _ ≤ Real.exp (-t * a) * Real.exp ((q * n) * (Real.exp t - 1)) :=
      mul_le_mul_of_nonneg_left (mgf_count_le q t hq0 hq1 n) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Count lower tail with a free nonpositive exponential parameter. -/
theorem count_le_le_exp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (a t : ℝ) (ht : t ≤ 0) :
    prob q (fun w : Cube n => (count w : ℝ) ≤ a) ≤
      Real.exp ((q * n) * (Real.exp t - 1) - t * a) := by
  calc
    _ ≤ Real.exp (-t * a) * expect q (fun w : Cube n =>
        Real.exp (t * (count w : ℝ))) := chernoff_le q hq0 hq1 _ a t ht
    _ ≤ Real.exp (-t * a) * Real.exp ((q * n) * (Real.exp t - 1)) :=
      mul_le_mul_of_nonneg_left (mgf_count_le q t hq0 hq1 n) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Half-mean lower tail, valid also when the mean is zero. -/
theorem count_le_half (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    prob q (fun w : Cube n => (count w : ℝ) ≤ (q * n) / 2) ≤
      Real.exp (-(q * n) / 8) := by
  have hμ : 0 ≤ q * (n : ℝ) := mul_nonneg hq0 (Nat.cast_nonneg n)
  have hlog : Real.log 2 ≤ (3 : ℝ) / 4 := by linarith [Real.log_two_lt_d9]
  calc
    _ ≤ Real.exp ((q * n) * (Real.exp (-Real.log 2) - 1) -
        (-Real.log 2) * ((q * n) / 2)) :=
      count_le_le_exp q hq0 hq1 n _ _ (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      nlinarith [mul_le_mul_of_nonneg_right hlog hμ]

/-- Logarithmic-parameter bound; the additive offset may be any real number. -/
theorem count_ge_twice_add_log (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (a : ℝ) :
    prob q (fun w : Cube n => 2 * (q * n) + a ≤ (count w : ℝ)) ≤
      Real.exp ((1 - 2 * Real.log 2) * (q * n) - Real.log 2 * a) := by
  calc
    _ ≤ Real.exp ((q * n) * (Real.exp (Real.log 2) - 1) -
        Real.log 2 * (2 * (q * n) + a)) :=
      count_ge_le_exp q hq0 hq1 n _ _ (by positivity)
    _ = _ := by
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

/-- Simultaneous multiplicative and additive upper tail with explicit constants. -/
theorem count_ge_twice_add (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    prob q (fun w : Cube n => 2 * (q * n) + a ≤ (count w : ℝ)) ≤
      Real.exp (-(q * n) / 3 - a / 2) := by
  have hμ : 0 ≤ q * (n : ℝ) := mul_nonneg hq0 (Nat.cast_nonneg n)
  have hlog : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine (count_ge_twice_add_log q hq0 hq1 n a).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_right hlog hμ,
    mul_le_mul_of_nonneg_right hlog ha]

/-- Factor-two upper tail with the standard exponent `-μ/3`. -/
theorem count_ge_twice (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    prob q (fun w : Cube n => 2 * (q * n) ≤ (count w : ℝ)) ≤
      Real.exp (-(q * n) / 3) := by
  simpa using count_ge_twice_add q hq0 hq1 n 0 le_rfl

/-- Additive reservoir tail. No sign restriction on the offset is needed:
for negative offsets the right side is at least one. -/
theorem count_ge_twice_add_le_exp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (a : ℝ) :
    prob q (fun w : Cube n => 2 * (q * n) + a ≤ (count w : ℝ)) ≤
      Real.exp (-a / 2) := by
  by_cases ha : 0 ≤ a
  · refine (count_ge_twice_add q hq0 hq1 n a ha).trans (Real.exp_le_exp.mpr ?_)
    have hμ : 0 ≤ q * (n : ℝ) := mul_nonneg hq0 (Nat.cast_nonneg n)
    linarith
  · exact (prob_le_one q hq0 hq1 _).trans
      (Real.one_le_exp_iff.mpr (by linarith))

/-- Recursion for a count restricted by a Boolean coordinate mask. -/
theorem count_and_cons {n : ℕ} (a b : Bool) (v w : Cube n) :
    count (fun i => (Fin.cons a v : Cube (n + 1)) i &&
      (Fin.cons b w : Cube (n + 1)) i) =
      (if a && b then 1 else 0) + count (fun i => v i && w i) := by
  unfold count
  rw [Fin.sum_univ_succ]
  simp

/-- Exact law of a masked count, tested against an arbitrary real function.
This proves that ignored coordinates do not change the product distribution. -/
theorem expect_count_mask (q : ℝ) {n : ℕ} (v : Cube n) (g : ℕ → ℝ) :
    expect q (fun w : Cube n => g (count (fun i => v i && w i))) =
      expect q (fun w : Cube (count v) => g (count w)) := by
  induction n generalizing g with
  | zero =>
      rw [count_zero v]
      simp
  | succ n ih =>
      obtain ⟨a, v, rfl⟩ : ∃ (a : Bool) (v' : Cube n), v = Fin.cons a v' :=
        ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
      cases a with
      | false =>
          rw [count_cons_false, expect_succ]
          simp only [count_and_cons, Bool.false_and, Bool.false_eq_true, if_false,
            zero_add, ih]
          ring
      | true =>
          rw [count_cons_true, Nat.add_comm 1 (count v), expect_succ, expect_succ]
          simp only [count_and_cons, Bool.true_and, Bool.false_eq_true, if_false,
            if_true, zero_add, count_cons_false, count_cons_true]
          rw [ih v g, ih v (fun k => g (1 + k))]

/-- The number of selected coordinates in a prescribed finite subset. -/
def countOn {n : ℕ} (s : Finset (Fin n)) (w : Cube n) : ℕ :=
  ∑ i ∈ s, if w i then 1 else 0

@[simp] theorem countOn_empty {n : ℕ} (w : Cube n) : countOn ∅ w = 0 := by
  simp [countOn]

@[simp] theorem countOn_univ {n : ℕ} (w : Cube n) : countOn Finset.univ w = count w := rfl

/-- The sum definition agrees with the cardinality of the selected subset. -/
theorem countOn_eq_card_filter {n : ℕ} (s : Finset (Fin n)) (w : Cube n) :
    countOn s w = (s.filter (fun i => w i)).card := by
  simp [countOn]

/-- A finite-set count is a Boolean-mask count. -/
theorem countOn_eq_count_mask {n : ℕ} (s : Finset (Fin n)) (w : Cube n) :
    countOn s w = count (fun i => decide (i ∈ s) && w i) := by
  unfold countOn count
  rw [← Finset.sum_ite_mem_eq s]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi]

@[simp] theorem count_decide_mem {n : ℕ} (s : Finset (Fin n)) :
    count (fun i => decide (i ∈ s)) = s.card := by
  simp [count]

/-- Every real-valued test of the subset count has exactly the same expectation
as the corresponding count on a cube of dimension `s.card`. No independence
hypothesis or restriction on `q` is needed. -/
theorem expect_countOn_eq (q : ℝ) {n : ℕ} (s : Finset (Fin n)) (g : ℕ → ℝ) :
    expect q (fun w : Cube n => g (countOn s w)) =
      expect q (fun w : Cube s.card => g (count w)) := by
  have h := expect_count_mask q (fun i => decide (i ∈ s)) g
  rw [count_decide_mem] at h
  simpa only [← countOn_eq_count_mask] using h

@[simp] theorem expect_countOn (q : ℝ) {n : ℕ} (s : Finset (Fin n)) :
    expect q (fun w : Cube n => (countOn s w : ℝ)) = q * s.card := by
  rw [expect_countOn_eq, expect_count]

/-- Exact exponential MGF of a coordinate-subset count. -/
theorem mgf_countOn (q t : ℝ) {n : ℕ} (s : Finset (Fin n)) :
    expect q (fun w : Cube n => Real.exp (t * (countOn s w : ℝ))) =
      (1 - q + q * Real.exp t) ^ s.card := by
  rw [expect_countOn_eq q s (fun k => Real.exp (t * (k : ℝ))), mgf_count]

/-- MGF domination for a coordinate-subset count, for all real `t`. -/
theorem mgf_countOn_le (q t : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (s : Finset (Fin n)) :
    expect q (fun w : Cube n => Real.exp (t * (countOn s w : ℝ))) ≤
      Real.exp ((q * s.card) * (Real.exp t - 1)) := by
  rw [expect_countOn_eq q s (fun k => Real.exp (t * (k : ℝ)))]
  exact mgf_count_le q t hq0 hq1 s.card

/-- Event-level version of the exact subset-count law. -/
theorem prob_countOn_eq (q : ℝ) {n : ℕ} (s : Finset (Fin n)) (A : ℕ → Prop) :
    prob q (fun w : Cube n => A (countOn s w)) =
      prob q (fun w : Cube s.card => A (count w)) := by
  classical
  exact expect_countOn_eq q s (fun k => if A k then 1 else 0)

/-- Subset-count lower tail with a free nonpositive parameter. -/
theorem countOn_le_le_exp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (s : Finset (Fin n)) (a t : ℝ) (ht : t ≤ 0) :
    prob q (fun w : Cube n => (countOn s w : ℝ) ≤ a) ≤
      Real.exp ((q * s.card) * (Real.exp t - 1) - t * a) := by
  rw [prob_countOn_eq q s (fun k => (k : ℝ) ≤ a)]
  exact count_le_le_exp q hq0 hq1 s.card a t ht

/-- Subset-count upper tail with a free nonnegative parameter. -/
theorem countOn_ge_le_exp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (s : Finset (Fin n)) (a t : ℝ) (ht : 0 ≤ t) :
    prob q (fun w : Cube n => a ≤ (countOn s w : ℝ)) ≤
      Real.exp ((q * s.card) * (Real.exp t - 1) - t * a) := by
  rw [prob_countOn_eq q s (fun k => a ≤ (k : ℝ))]
  exact count_ge_le_exp q hq0 hq1 s.card a t ht

/-- The half-mean lower tail for a prescribed coordinate subset. -/
theorem countOn_le_half (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (s : Finset (Fin n)) :
    prob q (fun w : Cube n => (countOn s w : ℝ) ≤ (q * s.card) / 2) ≤
      Real.exp (-(q * s.card) / 8) := by
  rw [prob_countOn_eq q s (fun k => (k : ℝ) ≤ (q * s.card) / 2)]
  exact count_le_half q hq0 hq1 s.card

/-- The factor-two upper tail for a prescribed coordinate subset. -/
theorem countOn_ge_twice (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (s : Finset (Fin n)) :
    prob q (fun w : Cube n => 2 * (q * s.card) ≤ (countOn s w : ℝ)) ≤
      Real.exp (-(q * s.card) / 3) := by
  rw [prob_countOn_eq q s (fun k => 2 * (q * s.card) ≤ (k : ℝ))]
  exact count_ge_twice q hq0 hq1 s.card

/-- Strong additive upper tail for a prescribed coordinate subset. -/
theorem countOn_ge_twice_add (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (s : Finset (Fin n)) (a : ℝ) (ha : 0 ≤ a) :
    prob q (fun w : Cube n => 2 * (q * s.card) + a ≤ (countOn s w : ℝ)) ≤
      Real.exp (-(q * s.card) / 3 - a / 2) := by
  rw [prob_countOn_eq q s (fun k => 2 * (q * s.card) + a ≤ (k : ℝ))]
  exact count_ge_twice_add q hq0 hq1 s.card a ha

/-- Additive upper tail for a prescribed subset, valid for every real offset. -/
theorem countOn_ge_twice_add_le_exp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (s : Finset (Fin n)) (a : ℝ) :
    prob q (fun w : Cube n => 2 * (q * s.card) + a ≤ (countOn s w : ℝ)) ≤
      Real.exp (-a / 2) := by
  rw [prob_countOn_eq q s (fun k => 2 * (q * s.card) + a ≤ (k : ℝ))]
  exact count_ge_twice_add_le_exp q hq0 hq1 s.card a

end

end BernoulliConcentration
