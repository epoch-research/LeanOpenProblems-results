import Mathlib

/-! # Finite arithmetic reductions for Erdős Problem 68

The lemmas here do not assume the conjecture. The index `n` in `finiteSum n` is
its length: it contains the terms for `2, …, n + 1`.

The remaining arithmetic statement in `spec_iff_frequently_not_dvd_bucket` is
not proved here. `bucket_eq_int_div` makes its modular test explicit using
integer division on the numerator and denominator of the rational prefix.
-/

open Filter Topology

namespace Erdos68Reduction

/-- Term of the series in `Submission/Spec.lean`. -/
noncomputable def term (n : ℕ) : ℝ := 1 / ((n + 2).factorial - 1 : ℝ)

noncomputable def series : ℝ := ∑' n : ℕ, term n

/-- The `n`-term prefix, computed in `ℚ`. -/
def finiteSum (n : ℕ) : ℚ := ∑ j ∈ Finset.range n, 1 / ((j + 2).factorial - 1 : ℚ)

/-- The factorial used to test the prefix of length `n`. -/
def weight (n : ℕ) : ℕ := (n + 1).factorial

def scaledPrefix (n : ℕ) : ℚ := (weight n : ℚ) * finiteSum n

private lemma two_le_factorial (n : ℕ) : 2 ≤ (n + 2).factorial := by
  simpa using Nat.factorial_le (show 2 ≤ n + 2 by omega)

private lemma denom_pos (n : ℕ) : 0 < ((n + 2).factorial : ℝ) - 1 := by
  have h : (2 : ℝ) ≤ (n + 2).factorial := by exact_mod_cast two_le_factorial n
  linarith

lemma term_pos (n : ℕ) : 0 < term n := one_div_pos.mpr (denom_pos n)

lemma term_succ_lt (n : ℕ) : term (n + 1) < (1 / (n + 3 : ℝ)) * term n := by
  unfold term
  rw [div_mul_div_comm, one_mul]
  refine one_div_lt_one_div_of_lt (mul_pos (by positivity) (denom_pos n)) ?_
  rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.factorial_succ (n + 2)]
  push_cast
  nlinarith

lemma term_shift_le_geometric (n j : ℕ) :
    term (j + n) ≤ term n * (1 / (n + 3 : ℝ)) ^ j := by
  induction j with
  | zero => simp
  | succ j hj =>
    rw [show j + 1 + n = (j + n) + 1 by omega]
    have hratio : (1 / ((j + n : ℕ) + 3 : ℝ)) ≤ 1 / (n + 3 : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    calc
      term ((j + n) + 1) ≤ (1 / ((j + n : ℕ) + 3 : ℝ)) * term (j + n) :=
        (term_succ_lt (j + n)).le
      _ ≤ (1 / (n + 3 : ℝ)) * (term n * (1 / (n + 3 : ℝ)) ^ j) :=
        mul_le_mul hratio hj (term_pos _).le (by positivity)
      _ = _ := by rw [pow_succ]; ring

private lemma ratio_lt_one (n : ℕ) : (1 / (n + 3 : ℝ)) < 1 := by
  rw [div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma summable_term : Summable term := by
  refine Summable.of_nonneg_of_le (fun j => (term_pos j).le) ?_
    ((summable_geometric_of_lt_one (by positivity) (ratio_lt_one 0)).mul_left (term 0))
  simpa using term_shift_le_geometric 0

lemma shift_tsum_le_geometric (n : ℕ) :
    (∑' j : ℕ, term (j + n)) ≤ term n * (1 - 1 / (n + 3 : ℝ))⁻¹ := by
  have hg := summable_geometric_of_lt_one (by positivity) (ratio_lt_one n)
  calc
    _ ≤ ∑' j : ℕ, term n * (1 / (n + 3 : ℝ)) ^ j :=
      Summable.tsum_le_tsum (term_shift_le_geometric n)
        ((summable_nat_add_iff n).2 summable_term) (hg.mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (ratio_lt_one n)]

lemma cast_prefix (n : ℕ) : (finiteSum n : ℝ) = ∑ j ∈ Finset.range n, term j := by
  simp [finiteSum, term]

lemma remainder_eq (n : ℕ) : series - (finiteSum n : ℝ) = ∑' j : ℕ, term (j + n) := by
  rw [cast_prefix, sub_eq_iff_eq_add', series]
  exact (summable_term.sum_add_tsum_nat_add n).symm

private lemma factorial_weight_succ (n : ℕ) :
    weight (n + 1) = (n + 2) * weight n := by
  unfold weight
  exact Nat.factorial_succ (n + 1)

private lemma weight_pos (n : ℕ) : 0 < (weight n : ℝ) := by
  exact_mod_cast Nat.factorial_pos (n + 1)

private lemma cast_weight_succ (n : ℕ) :
    (weight (n + 1) : ℝ) = (n + 2 : ℝ) * (weight n : ℝ) := by
  rw [factorial_weight_succ]
  push_cast
  rfl

/-- A tight factorial-scaled tail estimate, with no unproved arithmetic hypotheses. -/
lemma tail_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 / (n + 2 : ℝ) < (weight n : ℝ) * (series - (finiteSum n : ℝ)) ∧
    (weight n : ℝ) * (series - (finiteSum n : ℝ)) < 1 / (n + 1 : ℝ) := by
  rw [remainder_eq]
  have hw := weight_pos n
  have hfac : ((n + 2).factorial : ℝ) = (n + 2 : ℝ) * (weight n : ℝ) := cast_weight_succ n
  constructor
  · have hfirst : term n ≤ ∑' j : ℕ, term (j + n) := by
      simpa using ((summable_nat_add_iff n).2 summable_term).le_tsum 0
        (fun j _ => (term_pos (j + n)).le)
    calc
      _ = (weight n : ℝ) * (1 / ((n + 2).factorial : ℝ)) := by
        rw [hfac]
        field_simp [hw.ne']
      _ < (weight n : ℝ) * term n := by
        exact mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt (denom_pos n) (by linarith)) hw
      _ ≤ _ := mul_le_mul_of_nonneg_left hfirst hw.le
  · have hnf : 2 ≤ n.factorial := by
      simpa using Nat.factorial_le hn
    have hnf' : (2 : ℝ) ≤ n.factorial := by exact_mod_cast hnf
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hwgt : (n + 2 : ℝ) < weight n := by
      unfold weight
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      nlinarith
    calc
      _ ≤ (weight n : ℝ) * (term n * (1 - 1 / (n + 3 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left (shift_tsum_le_geometric n) hw.le
      _ = ((weight n : ℝ) * (n + 3 : ℝ)) / ((((n + 2).factorial : ℝ) - 1) * (n + 2 : ℝ)) := by
        unfold term
        have hratio : (1 - 1 / (n + 3 : ℝ)) = (n + 2 : ℝ) / (n + 3 : ℝ) := by
          field_simp
          ring
        rw [hratio, inv_div]
        field_simp [(denom_pos n).ne']
      _ < _ := by
        apply (div_lt_div_iff₀ (mul_pos (denom_pos n) (by positivity)) (by positivity)).2
        rw [hfac]
        nlinarith only [hwgt]

/-- An exactly computable rational test with an interval of width `1 / ((n + 1) * (n + 2))`. -/
def thinStrip (n : ℕ) : Prop :=
  1 - 1 / (n + 1 : ℚ) < Int.fract (scaledPrefix n) ∧
  Int.fract (scaledPrefix n) < 1 - 1 / (n + 2 : ℚ)

/-- The first integer strictly above the scaled prefix (even at an integer input). -/
def bucket (n : ℕ) : ℤ := ⌊scaledPrefix n⌋ + 1

lemma cast_scaledPrefix (n : ℕ) : (scaledPrefix n : ℝ) = (weight n : ℝ) * finiteSum n := by
  simp [scaledPrefix]

private lemma eventually_weight_integral {x : ℝ} (h : ¬Irrational x) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ z : ℤ, (weight n : ℝ) * x = (z : ℝ) := by
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational h
  refine ⟨q.den, fun n hn => ?_⟩
  obtain ⟨d, hd⟩ := Nat.dvd_factorial q.den_pos (show q.den ≤ n + 1 by omega)
  refine ⟨(d : ℤ) * q.num, ?_⟩
  unfold weight
  rw [hd, Rat.cast_def]
  push_cast
  have hb : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  field_simp [hb.ne']

private lemma bucket_of_integral {n : ℕ} (hn : 2 ≤ n) {z : ℤ}
    (hz : (weight n : ℝ) * series = z) : bucket n = z := by
  have hr := tail_bounds n hn
  have hr1 : 1 / (n + 1 : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  suffices ⌊scaledPrefix n⌋ = z - 1 by simp [bucket, this]
  rw [← Rat.floor_cast (α := ℝ)]
  apply Int.floor_eq_iff.2
  rw [cast_scaledPrefix]
  push_cast
  constructor <;> linarith [show 0 < 1 / (n + 2 : ℝ) by positivity]

private lemma scaled_error (n : ℕ) :
    (weight n : ℝ) * series - (bucket n : ℝ) =
      ((Int.fract (scaledPrefix n) : ℚ) : ℝ) + (weight n : ℝ) * (series - finiteSum n) - 1 := by
  unfold bucket Int.fract
  push_cast
  rw [cast_scaledPrefix]
  ring

lemma eventually_thin_of_not_irrational (h : ¬Irrational series) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → thinStrip n := by
  obtain ⟨N, hN⟩ := eventually_weight_integral h
  refine ⟨max N 2, fun n hn => ?_⟩
  have h2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  obtain ⟨z, hz⟩ := hN n (le_trans (le_max_left N 2) hn)
  have hb := bucket_of_integral h2 hz
  have he := scaled_error n
  rw [hb, hz, sub_self] at he
  obtain ⟨hl, hu⟩ := tail_bounds n h2
  have hf : (1 - 1 / (n + 1 : ℝ) < ((Int.fract (scaledPrefix n) : ℚ) : ℝ)) ∧
      (((Int.fract (scaledPrefix n) : ℚ) : ℝ) < 1 - 1 / (n + 2 : ℝ)) := by
    constructor <;> linarith
  unfold thinStrip
  constructor
  · apply (Rat.cast_lt (K := ℝ)).1
    simpa using hf.1
  · apply (Rat.cast_lt (K := ℝ)).1
    simpa using hf.2

private lemma thin_error_lt_half (n : ℕ) (hn : 2 ≤ n) (h : thinStrip n) :
    |(weight n : ℝ) * series - (bucket n : ℝ)| * (n + 2 : ℝ) < 1 / 2 := by
  obtain ⟨hl, hu⟩ := tail_bounds n hn
  have hfl : 1 - 1 / (n + 1 : ℝ) < ((Int.fract (scaledPrefix n) : ℚ) : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).2 h.1
  have hfu : ((Int.fract (scaledPrefix n) : ℚ) : ℝ) < 1 - 1 / (n + 2 : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).2 h.2
  have ha : |(weight n : ℝ) * series - (bucket n : ℝ)| <
      1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ) := by
    rw [scaled_error, abs_lt]
    constructor <;> linarith
  calc
    _ < (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) * (n + 2 : ℝ) :=
      mul_lt_mul_of_pos_right ha (by positivity)
    _ = 1 / (n + 1 : ℝ) := by
      field_simp
      ring
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)

private lemma bucket_step_of_thin (n : ℕ) (hn : 2 ≤ n) (h₀ : thinStrip n)
    (h₁ : thinStrip (n + 1)) : bucket (n + 1) = (n + 2 : ℤ) * bucket n := by
  let err (i : ℕ) : ℝ := (weight i : ℝ) * series - (bucket i : ℝ)
  have h₀' : |err n| * (n + 2 : ℝ) < 1 / 2 := thin_error_lt_half n hn h₀
  have h₁' : |err (n + 1)| * (↑(n + 1) + 2 : ℝ) < 1 / 2 :=
    thin_error_lt_half (n + 1) (by omega) h₁
  have h₁'' : |err (n + 1)| < 1 / 2 := by
    have hfactor : (1 : ℝ) ≤ ↑(n + 1) + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
    linarith [mul_le_mul_of_nonneg_left hfactor (abs_nonneg (err (n + 1)))]
  let z := bucket (n + 1) - (n + 2 : ℤ) * bucket n
  have hz : (z : ℝ) = (n + 2 : ℝ) * err n - err (n + 1) := by
    dsimp [z, err]
    push_cast
    rw [cast_weight_succ]
    ring
  have hsmall : |(z : ℝ)| < 1 := by
    calc
      _ ≤ |(n + 2 : ℝ) * err n| + |err (n + 1)| := by rw [hz]; exact abs_sub _ _
      _ < _ := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ n + 2 by positivity), mul_comm]
        linarith
  have hz0 : z = 0 := by
    have hi : |z| < 1 := by exact_mod_cast hsmall
    exact Int.eq_zero_of_abs_lt_dvd (one_dvd _) hi
  exact sub_eq_zero.mp hz0

private lemma bucket_diff_bounds (n : ℕ) :
    0 < (bucket n : ℚ) - scaledPrefix n ∧ (bucket n : ℚ) - scaledPrefix n ≤ 1 := by
  simp only [bucket, Int.cast_add, Int.cast_one]
  exact ⟨sub_pos.mpr (Int.lt_floor_add_one _), by linarith [Int.floor_le (scaledPrefix n)]⟩

private lemma not_irrational_of_eventually_bucket_step
    (h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → bucket (n + 1) = (n + 2 : ℤ) * bucket n) :
    ¬Irrational series := by
  obtain ⟨N, hN⟩ := h
  let q := (bucket N : ℚ) / (weight N : ℚ)
  have hrat (n : ℕ) (hn : N ≤ n) : (bucket n : ℚ) / (weight n : ℚ) = q := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [hN n hn, factorial_weight_succ]
      push_cast
      rw [mul_div_mul_left _ _ (by positivity), ih]
  have hdiff : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((q : ℝ) - (finiteSum n : ℝ)) ∧
      ((q : ℝ) - (finiteSum n : ℝ)) ≤ 1 / (weight n : ℝ) := by
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hq : (bucket n : ℚ) = (weight n : ℚ) * q := by
      rw [mul_comm]
      exact (div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero (n + 1))).mp (hrat n hn)
    have he : (bucket n : ℚ) - scaledPrefix n = (weight n : ℚ) * (q - finiteSum n) := by
      rw [hq, scaledPrefix]
      ring
    obtain ⟨hl, hu⟩ := bucket_diff_bounds n
    rw [he] at hl hu
    have hl' : (0 : ℝ) < (weight n : ℝ) * ((q : ℝ) - finiteSum n) := by exact_mod_cast hl
    have hu' : (weight n : ℝ) * ((q : ℝ) - finiteSum n) ≤ 1 := by exact_mod_cast hu
    refine ⟨(pos_of_mul_pos_right hl' (weight_pos n).le).le, ?_⟩
    exact (le_div_iff₀' (weight_pos n)).2 hu'
  have hlim : Tendsto (fun n : ℕ => (finiteSum n : ℝ)) atTop (𝓝 series) := by
    simpa only [cast_prefix, series] using summable_term.tendsto_sum_tsum_nat
  have hwlim : Tendsto (fun n : ℕ => (weight n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (factorial_tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have hinvlim : Tendsto (fun n : ℕ => 1 / (weight n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hwlim)
  have hlim' := (tendsto_const_nhds (x := (q : ℝ))).sub hlim
  have hq0 : (q : ℝ) - series = 0 := le_antisymm
    (le_of_tendsto_of_tendsto hlim' hinvlim (hdiff.mono fun _ h => h.2))
    (ge_of_tendsto hlim' (hdiff.mono fun _ h => h.1))
  rw [← sub_eq_zero.mp hq0]
  exact q.not_irrational

/-- An equivalence entirely in terms of finite rational computations and a tail quantifier. -/
theorem not_irrational_iff_eventually_thin :
    ¬Irrational series ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → thinStrip n := by
  refine ⟨eventually_thin_of_not_irrational, fun ⟨N, hN⟩ => ?_⟩
  apply not_irrational_of_eventually_bucket_step
  refine ⟨max N 2, fun n hn => ?_⟩
  have hNn := le_trans (le_max_left N 2) hn
  exact bucket_step_of_thin n (le_trans (le_max_right N 2) hn)
    (hN n hNn) (hN (n + 1) (by omega))

theorem irrational_iff_frequently_outside_thin :
    Irrational series ↔ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ¬thinStrip n := by
  rw [← not_not (a := Irrational series), not_irrational_iff_eventually_thin]
  push Not
  rfl

lemma scaledPrefix_succ (n : ℕ) : scaledPrefix (n + 1) =
    (n + 2 : ℚ) * scaledPrefix n + (weight (n + 1) : ℚ) / ((weight (n + 1) : ℚ) - 1) := by
  have hf : finiteSum (n + 1) = finiteSum n + 1 / ((weight (n + 1) : ℚ) - 1) :=
    Finset.sum_range_succ _ _
  simp only [scaledPrefix, hf, mul_add, mul_one_div]
  congr 1
  rw [factorial_weight_succ n]
  push_cast
  ring

private lemma step_fraction_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 < (weight (n + 1) : ℚ) / ((weight (n + 1) : ℚ) - 1) ∧
    (weight (n + 1) : ℚ) / ((weight (n + 1) : ℚ) - 1) < 2 := by
  have hw : (3 : ℚ) ≤ weight (n + 1) := by
    exact_mod_cast (show 3 ≤ (n + 2).factorial from
      (by decide : 3 ≤ (3 : ℕ).factorial).trans (Nat.factorial_le (by omega)))
  have hpos : 0 < (weight (n + 1) : ℚ) - 1 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

private lemma bucket_step_of_dvd (n : ℕ) (hn : 1 ≤ n) (h : (n + 2 : ℤ) ∣ bucket (n + 1)) :
    bucket (n + 1) = (n + 2 : ℤ) * bucket n := by
  obtain ⟨z, hz⟩ := h
  have hz' : (bucket (n + 1) : ℚ) = (n + 2 : ℚ) * (z : ℚ) := by exact_mod_cast hz
  obtain ⟨hl, hu⟩ := bucket_diff_bounds (n + 1)
  rw [scaledPrefix_succ, hz'] at hl hu
  obtain ⟨hl', hu'⟩ := step_fraction_bounds n hn
  have hbase : (3 : ℚ) ≤ n + 2 := by exact_mod_cast (show 3 ≤ n + 2 by omega)
  have hlo : (n + 2 : ℚ) * scaledPrefix n < (n + 2 : ℚ) * (z : ℚ) := by linarith
  have hhi : (n + 2 : ℚ) * (z : ℚ) < (n + 2 : ℚ) * (scaledPrefix n + 1) := by linarith
  have hpos : 0 < (n + 2 : ℚ) := by positivity
  have hfloor : ⌊scaledPrefix n⌋ = z - 1 := Int.floor_eq_iff.2 (by
    push_cast
    refine ⟨?_, ?_⟩
    · linarith [(mul_lt_mul_iff_of_pos_left hpos).1 hhi]
    · simpa using (mul_lt_mul_iff_of_pos_left hpos).1 hlo)
  rw [hz]
  simp [bucket, hfloor]

/-- Equivalent integer-divisibility test, where the moduli are just `n + 2`. -/
theorem not_irrational_iff_eventually_dvd_bucket :
    ¬Irrational series ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n + 2 : ℤ) ∣ bucket (n + 1) := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := eventually_weight_integral h
    refine ⟨max N 1, fun n hn => ?_⟩
    obtain ⟨z, hz⟩ := hN n (le_trans (le_max_left N 1) hn)
    have h₂ : 2 ≤ n + 1 := Nat.succ_le_succ (le_trans (le_max_right N 1) hn)
    have hz₂ : (weight (n + 1) : ℝ) * series = (Int.cast ((n + 2 : ℤ) * z) : ℝ) := by
      rw [cast_weight_succ, mul_assoc, hz]
      simp
    exact ⟨z, bucket_of_integral h₂ hz₂⟩
  · rintro ⟨N, hN⟩
    apply not_irrational_of_eventually_bucket_step
    exact ⟨max N 1, fun n hn => bucket_step_of_dvd n (le_trans (le_max_right N 1) hn)
      (hN n (le_trans (le_max_left N 1) hn))⟩

theorem irrational_iff_frequently_not_dvd_bucket :
    Irrational series ↔ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ¬ (n + 2 : ℤ) ∣ bucket (n + 1) := by
  rw [← not_not (a := Irrational series), not_irrational_iff_eventually_dvd_bucket]
  push Not
  rfl

lemma bucket_eq_int_div (n : ℕ) : bucket n =
    ((weight n : ℤ) * (finiteSum n).num) / ((finiteSum n).den : ℤ) + 1 := by
  have hf : scaledPrefix n =
      (((weight n : ℤ) * (finiteSum n).num : ℤ) : ℚ) / ((finiteSum n).den : ℚ) := by
    push_cast
    rw [scaledPrefix, mul_div_assoc, Rat.num_div_den]
  rw [bucket, hf, Rat.floor_intCast_div_natCast]

/-- The power `(k + 1)` appearing in the geometric expansion of term `n`. -/
noncomputable def geometricTerm (k n : ℕ) : ℝ := (1 / ((n + 2).factorial : ℝ)) ^ (k + 1)

private lemma factorial_cast_pos (n : ℕ) : (0 : ℝ) < n.factorial := by
  exact_mod_cast Nat.factorial_pos n

private lemma base_lt_one (n : ℕ) : 1 / ((n + 2).factorial : ℝ) < 1 := by
  have h : (2 : ℝ) ≤ (n + 2).factorial := by exact_mod_cast two_le_factorial n
  rw [div_lt_iff₀ (factorial_cast_pos _), one_mul]
  linarith

lemma geometric_row_summable (n : ℕ) : Summable (fun k => geometricTerm k n) := by
  simp only [geometricTerm, pow_succ]
  exact (summable_geometric_of_lt_one (by positivity) (base_lt_one n)).mul_right _

lemma geometric_row_tsum (n : ℕ) : (∑' k : ℕ, geometricTerm k n) = term n := by
  simp only [geometricTerm, pow_succ, tsum_mul_right, term]
  rw [tsum_geometric_of_lt_one (by positivity) (base_lt_one n)]
  have hf : (1 - 1 / ((n + 2).factorial : ℝ)) =
      (((n + 2).factorial : ℝ) - 1) / ((n + 2).factorial : ℝ) := by
    field_simp
  rw [hf, inv_div]
  field_simp [(denom_pos n).ne']

/-- The two summations can be exchanged; this equality by itself gives no irrationality. -/
theorem series_eq_geometric_tsum : series = ∑' k : ℕ, ∑' n : ℕ, geometricTerm k n := by
  let f (p : ℕ × ℕ) : ℝ := geometricTerm p.2 p.1
  have hnonneg : 0 ≤ f := by
    intro p
    dsimp [f, geometricTerm]
    positivity
  have hs : Summable f := (summable_prod_of_nonneg hnonneg).2
    ⟨geometric_row_summable, by simpa [f, geometric_row_tsum] using summable_term⟩
  let e := Equiv.prodComm ℕ ℕ
  have hs' : Summable (fun p => f (e p)) := e.summable_iff.2 hs
  calc
    series = ∑' p : ℕ × ℕ, f p := by rw [hs.tsum_prod]; simp [f, geometric_row_tsum, series]
    _ = ∑' p : ℕ × ℕ, f (e p) := (e.tsum_eq f).symm
    _ = _ := hs'.tsum_prod

lemma first_geometric_power_tsum : (∑' n : ℕ, geometricTerm 0 n) = Real.exp 1 - 2 := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h := (Real.summable_pow_div_factorial 1).sum_add_tsum_nat_add 2
  have h0 : (∑ i ∈ Finset.range 2, (1 : ℝ) ^ i / i.factorial) = 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [h0] at h
  simp only [geometricTerm, zero_add, pow_one, one_pow] at h ⊢
  linarith

/-- The second-order correction after subtracting the factorial series for `exp 1 - 2`. -/
noncomputable def correctionTerm (n : ℕ) : ℝ :=
  1 / (((n + 2).factorial : ℝ) * (((n + 2).factorial : ℝ) - 1))

lemma term_eq_base_add_correction (n : ℕ) : term n = geometricTerm 0 n + correctionTerm n := by
  simp only [term, geometricTerm, zero_add, pow_one, correctionTerm]
  field_simp [(denom_pos n).ne']
  ring

lemma geometric_column_summable (k : ℕ) : Summable (geometricTerm k) := by
  apply Summable.of_nonneg_of_le (f := term) (fun n => by unfold geometricTerm; positivity) ?_
    summable_term
  intro n
  have hbase : geometricTerm k n ≤ geometricTerm 0 n :=
    pow_le_pow_of_le_one (by positivity) (base_lt_one n).le (Nat.succ_le_succ (Nat.zero_le k))
  exact hbase.trans (by
    rw [term_eq_base_add_correction n]
    exact le_add_of_nonneg_right
      (one_div_pos.mpr (mul_pos (factorial_cast_pos (n + 2)) (denom_pos n))).le)

lemma summable_correction : Summable correctionTerm := by
  apply Summable.of_nonneg_of_le (f := term)
    (fun n => (one_div_pos.mpr (mul_pos (factorial_cast_pos _) (denom_pos n))).le) ?_
    summable_term
  intro n
  rw [term_eq_base_add_correction]
  exact le_add_of_nonneg_left (by unfold geometricTerm; positivity)

theorem series_eq_e_add_correction : series = Real.exp 1 - 2 + ∑' n : ℕ, correctionTerm n := by
  unfold series
  simp_rw [term_eq_base_add_correction]
  rw [(geometric_column_summable 0).tsum_add summable_correction, first_geometric_power_tsum]

/-- Each separate power series is irrational by the classical factorial-denominator argument. -/
theorem geometric_power_tsum_irrational (k : ℕ) :
    Irrational (∑' n : ℕ, geometricTerm k n) := by
  by_contra h
  obtain ⟨N, hN⟩ := eventually_weight_integral h
  let n := max N 2
  have hn : 2 ≤ n := le_max_right N 2
  obtain ⟨z, hz⟩ := hN n (le_max_left N 2)
  let W : ℝ := weight n
  let c : ℤ := (weight n : ℤ) ^ k * z
  have hc : W ^ (k + 1) * (∑' i : ℕ, geometricTerm k i) = (c : ℝ) := by
    rw [pow_succ, mul_assoc, show W * (∑' i : ℕ, geometricTerm k i) = (z : ℝ) from hz]
    simp [c, W]
  let b : ℤ := ∑ i ∈ Finset.range n,
    ((weight n / (i + 2).factorial : ℕ) : ℤ) ^ (k + 1)
  have hb : W ^ (k + 1) * (∑ i ∈ Finset.range n, geometricTerm k i) = (b : ℝ) := by
    dsimp [b]
    rw [Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hd : (i + 2).factorial ∣ weight n := Nat.factorial_dvd_factorial (by omega)
    rw [Int.cast_pow]
    change _ = (↑(weight n / (i + 2).factorial : ℕ) : ℝ) ^ (k + 1)
    rw [Nat.cast_div hd (factorial_cast_pos (i + 2)).ne',
      geometricTerm, ← mul_pow, mul_one_div]
  have hshift := (summable_nat_add_iff n).2 (geometric_column_summable k)
  have hsum := (geometric_column_summable k).sum_add_tsum_nat_add n
  have hZ : ((c - b : ℤ) : ℝ) = W ^ (k + 1) * (∑' j : ℕ, geometricTerm k (j + n)) := by
    rw [Int.cast_sub, ← hc, ← hb, ← hsum, mul_add, add_sub_cancel_left]
  have hp : 0 < (∑' j : ℕ, geometricTerm k (j + n)) := by
    have hf := hshift.le_tsum 0 (fun j _ => by unfold geometricTerm; positivity)
    exact lt_of_lt_of_le (by unfold geometricTerm; positivity) hf
  have hpt : (0 : ℝ) < ((c - b : ℤ) : ℝ) := by
    rw [hZ]
    exact mul_pos (pow_pos (weight_pos n) _) hp
  have hg₁ (j : ℕ) : W ^ (k + 1) * geometricTerm k (j + n) ≤ W * term (j + n) := by
    rw [geometricTerm, ← mul_pow]
    have hle : W * (1 / (((j + n) + 2).factorial : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one (factorial_cast_pos _)]
      change ((n + 1).factorial : ℝ) ≤ _
      exact_mod_cast (Nat.factorial_le (show n + 1 ≤ (j + n) + 2 by omega))
    calc
      _ ≤ (W * (1 / (((j + n) + 2).factorial : ℝ))) ^ 1 :=
        pow_le_pow_of_le_one (mul_nonneg (weight_pos n).le (by positivity)) hle (by omega)
      _ ≤ _ := by
        rw [pow_one, term]
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (denom_pos (j + n)) (sub_le_self _ (by norm_num)))
          (weight_pos n).le
  have hg₂ : W ^ (k + 1) * (∑' j : ℕ, geometricTerm k (j + n)) ≤
      W * (∑' j : ℕ, term (j + n)) := by
    simpa only [tsum_mul_left] using Summable.tsum_le_tsum hg₁ (hshift.mul_left _)
      (((summable_nat_add_iff n).2 summable_term).mul_left _)
  have hlt : W * (∑' j : ℕ, term (j + n)) < 1 / (n + 1 : ℝ) := by
    rw [← remainder_eq]
    exact (tail_bounds n hn).2
  have h1 : 1 / (n + 1 : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb1 : ((c - b : ℤ) : ℝ) < 1 := by rw [hZ]; exact (hg₂.trans_lt hlt).trans_le h1
  have hposInt : (0 : ℤ) < c - b := by exact_mod_cast hpt
  have hltInt : c - b < 1 := by exact_mod_cast hb1
  omega

/-- The exact expression in the problem is equivalent to an unbounded family of modular tests. -/
theorem spec_iff_frequently_not_dvd_bucket :
    Irrational (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) ↔
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ¬ (n + 2 : ℤ) ∣ bucket (n + 1) :=
  irrational_iff_frequently_not_dvd_bucket

end Erdos68Reduction
