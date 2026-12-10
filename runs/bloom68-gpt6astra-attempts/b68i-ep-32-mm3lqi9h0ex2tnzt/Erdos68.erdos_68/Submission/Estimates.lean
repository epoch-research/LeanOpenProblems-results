import FormalConjecturesUtil

/-!
# Analytic estimates for the series in Erdős Problem 68

These lemmas establish convergence and explicit, strict tail bounds. They do not
assert irrationality of the sum.
-/

namespace Erdos68

noncomputable def term (n : ℕ) : ℝ := 1 / ((n + 2).factorial - 1 : ℝ)

lemma factorial_ge_two (n : ℕ) : (2 : ℝ) ≤ (n + 2).factorial := by
  exact_mod_cast (show 2 ≤ (n + 2).factorial by
    simpa using Nat.factorial_le (show 2 ≤ n + 2 by omega))

lemma denominator_pos (n : ℕ) : (0 : ℝ) < (n + 2).factorial - 1 := by
  linarith [factorial_ge_two n]

lemma term_pos (n : ℕ) : 0 < term n :=
  one_div_pos.mpr (denominator_pos n)

lemma term_nonneg (n : ℕ) : 0 ≤ term n := (term_pos n).le

lemma term_step_lt (n : ℕ) :
    term (n + 1) < term n * (1 / ((n : ℝ) + 3)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hf := denominator_pos n
  dsimp [term]
  rw [one_div_mul_one_div]
  apply one_div_lt_one_div_of_lt (mul_pos hf hn)
  have hfac : ((n + 1 + 2).factorial : ℝ) =
      ((n : ℝ) + 3) * (n + 2).factorial := by
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.factorial_succ (n + 2)]
    push_cast
    ring
  rw [hfac]
  nlinarith

lemma term_tail_le (N k : ℕ) :
    term (N + k) ≤ term N * (1 / ((N : ℝ) + 3)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hNk : (0 : ℝ) < (N : ℝ) + 3 := by positivity
    have hrec : 1 / ((N + k : ℕ) + 3 : ℝ) ≤ 1 / ((N : ℝ) + 3) := by
      apply one_div_le_one_div_of_le hNk
      push_cast
      have : (0 : ℝ) ≤ k := by positivity
      linarith
    apply le_of_lt
    calc
      term (N + (k + 1)) < term (N + k) * (1 / ((N + k : ℕ) + 3 : ℝ)) := by
        simpa only [Nat.add_assoc] using term_step_lt (N + k)
      _ ≤ (term N * (1 / ((N : ℝ) + 3)) ^ k) * (1 / ((N : ℝ) + 3)) :=
        mul_le_mul ih hrec (by positivity) (mul_nonneg (term_nonneg N) (by positivity))
      _ = term N * (1 / ((N : ℝ) + 3)) ^ (k + 1) := by ring

lemma summable_term : Summable term := by
  have hgeom : Summable (fun n : ℕ => (1 / 3 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply hgeom.of_nonneg_of_le term_nonneg
  intro n
  have h := term_tail_le 0 n
  norm_num [term] at h ⊢
  exact h

noncomputable def value : ℝ := ∑' n : ℕ, term n
noncomputable def partialSum (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, term n
noncomputable def tail (N : ℕ) : ℝ := ∑' n : ℕ, term (N + n)

lemma summable_tail (N : ℕ) : Summable (fun n => term (N + n)) := by
  simpa only [Nat.add_comm N] using (summable_nat_add_iff N).2 summable_term

lemma value_eq_partial_add_tail (N : ℕ) : value = partialSum N + tail N := by
  simpa only [value, partialSum, tail, Nat.add_comm N] using
    (summable_term.sum_add_tsum_nat_add N).symm

lemma tail_pos (N : ℕ) : 0 < tail N := by
  exact (summable_tail N).tsum_pos (fun n => term_nonneg (N + n)) 0 (term_pos _)

lemma term_lt_tail (N : ℕ) : term N < tail N := by
  have h := (summable_tail N).tsum_eq_zero_add
  have ht : (∑' n : ℕ, term (N + (n + 1))) = tail (N + 1) := by
    simp only [tail, Nat.add_right_comm, Nat.add_assoc]
  simp only [Nat.add_zero, ht] at h
  change term N < ∑' n : ℕ, term (N + n)
  rw [h]
  linarith [tail_pos (N + 1)]

lemma tail_lt_geometric (N : ℕ) :
    tail N < term N / (1 - 1 / ((N : ℝ) + 3)) := by
  have hN : (0 : ℝ) < (N : ℝ) + 3 := by positivity
  have hr0 : (0 : ℝ) ≤ 1 / ((N : ℝ) + 3) := by positivity
  have hr1 : 1 / ((N : ℝ) + 3) < 1 := by
    apply (div_lt_one hN).2
    have : (0 : ℝ) ≤ N := by positivity
    linarith
  have hg := summable_geometric_of_lt_one hr0 hr1
  have hlt : (∑' k : ℕ, term (N + k)) <
      ∑' k : ℕ, term N * (1 / ((N : ℝ) + 3)) ^ k := by
    apply Summable.tsum_lt_tsum (fun k => term_tail_le N k)
      (i := 1) _ (summable_tail N) (hg.mul_left (term N))
    simpa using term_step_lt N
  rw [hg.tsum_mul_left (term N), tsum_geometric_of_lt_one hr0 hr1] at hlt
  simpa only [tail, div_eq_mul_inv] using hlt

lemma tail_lt_explicit (N : ℕ) :
    tail N < ((N : ℝ) + 3) /
      (((N : ℝ) + 2) * ((N + 2).factorial - 1 : ℝ)) := by
  convert tail_lt_geometric N using 1
  dsimp [term]
  have h1 : (N : ℝ) + 3 ≠ 0 := by positivity
  have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
  have hf := (denominator_pos N).ne'
  have hd : 1 - 1 / ((N : ℝ) + 3) = ((N : ℝ) + 2) / ((N : ℝ) + 3) := by
    field_simp
    ring
  rw [hd]
  field_simp

lemma partial_lt_value (N : ℕ) : partialSum N < value := by
  rw [value_eq_partial_add_tail]
  linarith [tail_pos N]

lemma tail_lt_two_div_factorial (N : ℕ) (hN : 1 ≤ N) :
    tail N < 2 / ((N + 2).factorial : ℝ) := by
  have hf : (6 : ℝ) ≤ (N + 2).factorial := by
    exact_mod_cast (show 6 ≤ (N + 2).factorial by
      simpa only [show Nat.factorial 3 = 6 from rfl] using
        Nat.factorial_le (show 3 ≤ N + 2 by omega))
  have hp : (0 : ℝ) < (N + 2).factorial := by positivity
  have hd : (0 : ℝ) < ((N : ℝ) + 2) * ((N + 2).factorial - 1 : ℝ) :=
    mul_pos (by positivity) (denominator_pos N)
  apply (tail_lt_explicit N).trans
  apply (div_lt_div_iff₀ hd hp).2
  have h0 : (0 : ℝ) ≤ N := by positivity
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hf)]

/-- A computable lower grid approximation to the finite partial sum. -/
def gridNumerator (G N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, G / ((n + 2).factorial - 1)

lemma nat_denominator_pos (n : ℕ) : 0 < (n + 2).factorial - 1 := by
  have hf : 1 < (n + 2).factorial := Nat.one_lt_factorial.mpr (by omega)
  omega

lemma term_eq_nat_denominator (n : ℕ) :
    term n = 1 / (((n + 2).factorial - 1 : ℕ) : ℝ) := by
  rw [Nat.cast_sub (Nat.factorial_pos _), Nat.cast_one]
  rfl

lemma grid_term_bounds (G n : ℕ) (hG : 0 < G) :
    ((G / ((n + 2).factorial - 1) : ℕ) : ℝ) / G ≤ term n ∧
    term n < (((G / ((n + 2).factorial - 1) : ℕ) : ℝ) + 1) / G := by
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hd : (0 : ℝ) < ((n + 2).factorial - 1 : ℕ) := by
    exact_mod_cast nat_denominator_pos n
  rw [term_eq_nat_denominator]
  constructor
  · apply (div_le_div_iff₀ hGr hd).2
    simpa using (show ((G / ((n + 2).factorial - 1) : ℕ) : ℝ) *
        (((n + 2).factorial - 1 : ℕ) : ℝ) ≤ G by
      exact_mod_cast Nat.div_mul_le_self G ((n + 2).factorial - 1))
  · apply (div_lt_div_iff₀ hd hGr).2
    have h := Nat.lt_mul_div_succ G (nat_denominator_pos n)
    exact_mod_cast (by simpa [Nat.mul_comm] using h)

lemma grid_partial_bounds (G N : ℕ) (hG : 0 < G) :
    (gridNumerator G N : ℝ) / G ≤ partialSum N ∧
    partialSum N ≤ ((gridNumerator G N : ℝ) + N) / G := by
  constructor
  · simpa [gridNumerator, partialSum, Finset.sum_div] using
      Finset.sum_le_sum (fun n (_ : n ∈ Finset.range N) => (grid_term_bounds G n hG).1)
  · have h := Finset.sum_le_sum
      (fun n (_ : n ∈ Finset.range N) => (grid_term_bounds G n hG).2.le)
    simpa [gridNumerator, partialSum, ← Finset.sum_div, Finset.sum_add_distrib] using h

/-- An exact rational enclosure using only natural-number divisions and a
factorial comparison. No computation of the infinite sum is used. -/
theorem grid_value_bounds (G N : ℕ) (hG : 0 < G) (hN : 1 ≤ N)
    (hF : 2 * G ≤ (N + 2).factorial) :
    (gridNumerator G N : ℝ) / G < value ∧
    value < ((gridNumerator G N : ℝ) + N + 1) / G := by
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hp : (0 : ℝ) < (N + 2).factorial := by positivity
  have ht : tail N < 1 / (G : ℝ) := by
    apply (tail_lt_two_div_factorial N hN).trans_le
    apply (div_le_div_iff₀ hp hGr).2
    exact_mod_cast (by simpa using hF)
  have hb := grid_partial_bounds G N hG
  constructor
  · exact hb.1.trans_lt (partial_lt_value N)
  · rw [value_eq_partial_add_tail]
    have he : ((gridNumerator G N : ℝ) + N + 1) / G =
        ((gridNumerator G N : ℝ) + N) / G + 1 / G := add_div _ _ _
    rw [he]
    exact add_lt_add_of_le_of_lt hb.2 ht

/-- Every strictly positive integer linear form bounds any possible rational
    denominator. This is only an exclusion lemma, not an irrationality claim. -/
theorem rat_den_gt_of_positive_form (x : ℝ) (p q : ℤ) (B : ℕ)
    (hB : 0 < B) (hpos : 0 < (q : ℝ) * x - p)
    (hsmall : (q : ℝ) * x - p < 1 / (B : ℝ))
    (r : ℚ) (hr : x = r) : B < r.den := by
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  let z : ℤ := q * r.num - p * r.den
  have hz : (z : ℝ) = (r.den : ℝ) * ((q : ℝ) * x - p) := by
    rw [hr, Rat.cast_def]
    dsimp [z]
    push_cast
    field_simp
  have hzpos : (0 : ℤ) < z := by
    have : (0 : ℝ) < z := hz ▸ mul_pos hd hpos
    exact_mod_cast this
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  have hlow : 1 / (r.den : ℝ) ≤ (q : ℝ) * x - p := by
    apply (div_le_iff₀ hd).2
    nlinarith [hz1]
  have hcmp : (B : ℝ) < r.den := by
    have h := (div_lt_div_iff₀ hd hBr).1 (hlow.trans_lt hsmall)
    simpa using h
  exact_mod_cast hcmp

/-- The missing arithmetic step may be supplied as nonzero positive integer
forms of arbitrarily small size. -/
theorem irrational_of_positive_forms (x : ℝ)
    (h : ∀ B : ℕ, 0 < B → ∃ p q : ℤ,
      0 < (q : ℝ) * x - p ∧ (q : ℝ) * x - p < 1 / (B : ℝ)) :
    Irrational x := by
  rintro ⟨r, hr⟩
  obtain ⟨p, q, hp, hq⟩ := h r.den r.pos
  exact (lt_irrefl r.den) (rat_den_gt_of_positive_form x p q r.den r.pos hp hq r hr.symm)

end Erdos68
