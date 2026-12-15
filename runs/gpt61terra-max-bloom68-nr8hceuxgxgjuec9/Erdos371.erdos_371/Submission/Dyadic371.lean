import Submission.Elementary371

/-!
# Exact dyadic reduction for Erdős problem 371

This file studies the ordinary signed comparison sum and the orientation of
three pairwise distinct greatest prime factors. The exact identities are
unconditional. Ordinary density one half is equivalent to cancellation of
the normalized orientation sum, but that cancellation is not proved here.
-/

namespace Erdos371Dyadic

/-- The sign of an ordered comparison, with the value `-1` on a tie. -/
def comparison (a b : ℕ) : ℤ := if a < b then 1 else -1

/-- The signed comparison of consecutive greatest prime factors. -/
def sign (n : ℕ) : ℤ := comparison (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))

/--
The orientation of `(P(m), P(2m+1), P(m+1))`.  Differences and the
product are formed in `ℤ`, so no natural-number subtraction is involved.
-/
def orientation (m : ℕ) : ℤ :=
  Int.sign (((Nat.maxPrimeFac (2 * m + 1) : ℤ) - Nat.maxPrimeFac m) *
    ((Nat.maxPrimeFac (m + 1) : ℤ) - Nat.maxPrimeFac (2 * m + 1)) *
    ((Nat.maxPrimeFac (m + 1) : ℤ) - Nat.maxPrimeFac m))

/-- Signed sum over `1 ≤ n < N`. -/
def signSum (N : ℕ) : ℤ := ∑ n ∈ Finset.Ico 1 N, sign n

/-- Orientation sum over `1 ≤ m < M`. -/
def orientationSum (M : ℕ) : ℤ := ∑ m ∈ Finset.Ico 1 M, orientation m

/-- The two linear forms `m` and `2m+1` are coprime. -/
lemma coprime_middle_left (m : ℕ) : Nat.Coprime m (2 * m + 1) := by
  have h := (Nat.coprime_add_mul_right_right m 1 2).2 (Nat.coprime_one_right m)
  rw [Nat.add_comm]
  exact h

/-- The two linear forms `m+1` and `2m+1` are coprime. -/
lemma coprime_middle_right (m : ℕ) : Nat.Coprime (m + 1) (2 * m + 1) := by
  have h : Nat.Coprime (m + 1) m := by
    rw [Nat.coprime_comm, show m + 1 = 1 + m by omega, Nat.coprime_add_self_right]
    exact Nat.coprime_one_right m
  have h' := (Nat.coprime_add_self_right (m := m + 1) (n := m)).2 h
  convert h' using 1; omega

/-- The three arguments appearing in the orientation are pairwise coprime. -/
lemma forms_pairwise_coprime (m : ℕ) :
    Nat.Coprime m (m + 1) ∧ Nat.Coprime m (2 * m + 1) ∧
      Nat.Coprime (m + 1) (2 * m + 1) := by
  refine ⟨?_, coprime_middle_left m, coprime_middle_right m⟩
  rw [show m + 1 = 1 + m by omega, Nat.coprime_add_self_right]
  exact Nat.coprime_one_right m

/-- A prime greatest factor cannot also be the greatest factor of a coprime number. -/
lemma maxPrimeFac_ne_of_coprime {a b : ℕ} (ha : 1 < a) (h : Nat.Coprime a b) :
    Nat.maxPrimeFac a ≠ Nat.maxPrimeFac b := by
  intro heq
  have hp := Nat.prime_maxPrimeFac_of_one_lt a ha
  have hb : Nat.maxPrimeFac a ∣ b := by
    rw [heq]
    exact Nat.maxPrimeFac_dvd
  have h1 := Nat.eq_one_of_dvd_coprimes h (Nat.maxPrimeFac_dvd : Nat.maxPrimeFac a ∣ a) hb
  exact hp.ne_one h1

/-- All three greatest prime factors in the orientation are distinct for `m ≥ 1`. -/
lemma orientation_distinct (m : ℕ) (hm : 1 ≤ m) :
    Nat.maxPrimeFac m ≠ Nat.maxPrimeFac (2 * m + 1) ∧
    Nat.maxPrimeFac (2 * m + 1) ≠ Nat.maxPrimeFac (m + 1) ∧
    Nat.maxPrimeFac m ≠ Nat.maxPrimeFac (m + 1) := by
  refine ⟨?_, ?_, Ne.symm (Erdos371Aux.maxPrimeFac_succ_ne m)⟩
  · exact Ne.symm (maxPrimeFac_ne_of_coprime (by omega) (coprime_middle_left m).symm)
  · exact maxPrimeFac_ne_of_coprime (by omega) (coprime_middle_right m).symm

/-- Multiplying an integer `m > 1` by two does not change its largest prime factor. -/
lemma maxPrimeFac_two_mul (m : ℕ) (hm : 2 ≤ m) :
    Nat.maxPrimeFac (2 * m) = Nat.maxPrimeFac m := by
  rw [Nat.maxPrimeFac_mul (by omega) (by omega)]
  have hp := Nat.prime_maxPrimeFac_of_one_lt m (by omega)
  have htwo : Nat.maxPrimeFac 2 = 2 := Nat.prime_two.maxPrimeFac_eq_self
  rw [htwo, max_eq_right hp.two_le]

/-- For unequal naturals, signed comparison is the integer sign of the difference. -/
lemma sign_sub_eq_comparison {a b : ℕ} (hab : a ≠ b) :
    Int.sign ((b : ℤ) - (a : ℤ)) = comparison a b := by
  by_cases h : a < b
  · have hz : 0 < (b : ℤ) - (a : ℤ) := by omega
    simp [comparison, h, Int.sign_eq_one_of_pos hz]
  · have hz : (b : ℤ) - (a : ℤ) < 0 := by omega
    simp [comparison, h, Int.sign_eq_neg_one_of_neg hz]

/-- The algebraic three-comparison identity for any three distinct ranks. -/
lemma comparison_cycle (a b c : ℕ) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    comparison a b + comparison b c = comparison a c +
      Int.sign (((b : ℤ) - a) * ((c : ℤ) - b) * ((c : ℤ) - a)) := by
  rw [Int.sign_mul, Int.sign_mul, sign_sub_eq_comparison hab,
    sign_sub_eq_comparison hbc, sign_sub_eq_comparison hac]
  unfold comparison
  by_cases h₁ : a < b <;> by_cases h₂ : b < c <;> by_cases h₃ : a < c <;>
    simp [h₁, h₂, h₃] <;> omega

/-- The orientation is always `1` or `-1` for `m ≥ 1`. -/
lemma orientation_eq_one_or_neg_one (m : ℕ) (hm : 1 ≤ m) :
    orientation m = 1 ∨ orientation m = -1 := by
  obtain ⟨hab, hbc, hac⟩ := orientation_distinct m hm
  unfold orientation
  rw [Int.sign_mul, Int.sign_mul, sign_sub_eq_comparison hab,
    sign_sub_eq_comparison hbc, sign_sub_eq_comparison hac]
  unfold comparison
  split_ifs <;> simp

/-- Positive orientation corresponds to the three cyclic orderings. -/
lemma orientation_eq_one_iff_cyclic (m : ℕ) (hm : 1 ≤ m) :
    orientation m = 1 ↔
      (Nat.maxPrimeFac m < Nat.maxPrimeFac (2 * m + 1) ∧
       Nat.maxPrimeFac (2 * m + 1) < Nat.maxPrimeFac (m + 1)) ∨
      (Nat.maxPrimeFac (2 * m + 1) < Nat.maxPrimeFac (m + 1) ∧
       Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac m) ∨
      (Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac m ∧
       Nat.maxPrimeFac m < Nat.maxPrimeFac (2 * m + 1)) := by
  obtain ⟨hab, hbc, hac⟩ := orientation_distinct m hm
  unfold orientation
  rw [Int.sign_mul, Int.sign_mul, sign_sub_eq_comparison hab,
    sign_sub_eq_comparison hbc, sign_sub_eq_comparison hac]
  unfold comparison
  by_cases h₁ : Nat.maxPrimeFac m < Nat.maxPrimeFac (2 * m + 1) <;>
    by_cases h₂ : Nat.maxPrimeFac (2 * m + 1) < Nat.maxPrimeFac (m + 1) <;>
    by_cases h₃ : Nat.maxPrimeFac m < Nat.maxPrimeFac (m + 1) <;>
    simp [h₁, h₂, h₃] <;> omega

/-- Negative orientation corresponds to the other three orderings. -/
lemma orientation_eq_neg_one_iff_cyclic (m : ℕ) (hm : 1 ≤ m) :
    orientation m = -1 ↔
      (Nat.maxPrimeFac m < Nat.maxPrimeFac (m + 1) ∧
       Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac (2 * m + 1)) ∨
      (Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac (2 * m + 1) ∧
       Nat.maxPrimeFac (2 * m + 1) < Nat.maxPrimeFac m) ∨
      (Nat.maxPrimeFac (2 * m + 1) < Nat.maxPrimeFac m ∧
       Nat.maxPrimeFac m < Nat.maxPrimeFac (m + 1)) := by
  obtain ⟨hab, hbc, hac⟩ := orientation_distinct m hm
  unfold orientation
  rw [Int.sign_mul, Int.sign_mul, sign_sub_eq_comparison hab,
    sign_sub_eq_comparison hbc, sign_sub_eq_comparison hac]
  unfold comparison
  by_cases h₁ : Nat.maxPrimeFac m < Nat.maxPrimeFac (2 * m + 1) <;>
    by_cases h₂ : Nat.maxPrimeFac (2 * m + 1) < Nat.maxPrimeFac (m + 1) <;>
    by_cases h₃ : Nat.maxPrimeFac m < Nat.maxPrimeFac (m + 1) <;>
    simp [h₁, h₂, h₃] <;> omega

/-- The exact pointwise dyadic reduction, including the exceptional case `m = 1`. -/
theorem dyadic_sign_identity (m : ℕ) (hm : 1 ≤ m) :
    sign (2 * m) + sign (2 * m + 1) = sign m + orientation m := by
  by_cases h : m = 1
  · subst m
    have hp2 : Nat.maxPrimeFac 2 = 2 := Nat.prime_two.maxPrimeFac_eq_self
    have hp3 : Nat.maxPrimeFac 3 = 3 := Nat.prime_three.maxPrimeFac_eq_self
    have hp4 : Nat.maxPrimeFac 4 = 2 := by
      simpa [hp2] using maxPrimeFac_two_mul 2 (by omega)
    norm_num [sign, comparison, orientation, hp2, hp3, hp4, Int.sign]; rfl
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨hab, hbc, hac⟩ := orientation_distinct m hm
    have hcycle := comparison_cycle (Nat.maxPrimeFac m)
      (Nat.maxPrimeFac (2 * m + 1)) (Nat.maxPrimeFac (m + 1)) hab hbc hac
    have htwo := maxPrimeFac_two_mul m hm2
    unfold sign orientation
    rw [htwo]
    have heq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [heq, maxPrimeFac_two_mul (m + 1) (by omega)]
    exact hcycle

@[simp] lemma signSum_one : signSum 1 = 0 := by simp [signSum]
@[simp] lemma orientationSum_one : orientationSum 1 = 0 := by simp [orientationSum]

lemma signSum_succ (N : ℕ) (hN : 1 ≤ N) :
    signSum (N + 1) = signSum N + sign N := by
  exact Finset.sum_Ico_succ_top hN sign

lemma orientationSum_succ (N : ℕ) (hN : 1 ≤ N) :
    orientationSum (N + 1) = orientationSum N + orientation N := by
  exact Finset.sum_Ico_succ_top hN orientation

/-- The exact summatory dyadic identity for all positive `M`. -/
theorem dyadic_sum_identity (M : ℕ) (hM : 1 ≤ M) :
    signSum (2 * M) - signSum M = 1 + orientationSum M := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst M
      have hp2 : Nat.maxPrimeFac 2 = 2 := Nat.prime_two.maxPrimeFac_eq_self
      rw [show 2 * (0 + 1) = 1 + 1 by omega, signSum_succ 1 (by omega)]
      norm_num [sign, comparison, hp2]
    · have hM1 : 1 ≤ M := by omega
      have hs2 : signSum (2 * (M + 1)) =
          signSum (2 * M) + sign (2 * M) + sign (2 * M + 1) := by
        rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
          signSum_succ (2 * M + 1) (by omega), signSum_succ (2 * M) (by omega)]
      have hs1 := signSum_succ M hM1
      have hc1 := orientationSum_succ M hM1
      have hp := dyadic_sign_identity M hM1
      have hi := ih hM1
      rw [hs2, hs1, hc1]
      omega

lemma sign_abs_eq_one (n : ℕ) : |sign n| = 1 := by
  unfold sign comparison
  split_ifs <;> norm_num

lemma signSum_abs_le (N : ℕ) : |signSum N| ≤ (N : ℤ) := by
  calc
    |signSum N| ≤ ∑ n ∈ Finset.Ico 1 N, |sign n| := Finset.abs_sum_le_sum_abs sign _
    _ = ((N - 1 : ℕ) : ℤ) := by simp [sign_abs_eq_one, Nat.card_Ico]
    _ ≤ (N : ℤ) := by exact_mod_cast Nat.sub_le N 1

lemma signSum_abs_le_real (N : ℕ) : |(signSum N : ℝ)| ≤ (N : ℝ) := by
  exact_mod_cast signSum_abs_le N

lemma signSum_step_abs_le (N : ℕ) :
    |(signSum (N + 1) : ℝ) - (signSum N : ℝ)| ≤ 1 := by
  by_cases h : N = 0
  · subst N
    simp [signSum]
  · have hh : |(sign N : ℝ)| = 1 := by exact_mod_cast sign_abs_eq_one N
    simpa only [signSum_succ N (by omega), Int.cast_add, add_sub_cancel_left] using hh.le

lemma sign_real (n : ℕ) :
    (sign n : ℝ) =
      (if Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) then (1 : ℝ) else 0) -
      (if Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n then (1 : ℝ) else 0) := by
  have hn := Erdos371Aux.maxPrimeFac_succ_ne n
  by_cases h : Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)
  · have hr : ¬ Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n := by omega
    simp [sign, comparison, h, hr]
  · have hr : Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n := by omega
    simp [sign, comparison, h, hr]

lemma sign_sum_range_real (N : ℕ) :
    (∑ n ∈ Finset.range N, (sign n : ℝ)) = Erdos371Aux.rise N - Erdos371Aux.fall N := by
  simp only [sign_real, Finset.sum_sub_distrib, Erdos371Aux.rise, Erdos371Aux.fall,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma signSum_eq_bias (N : ℕ) (hN : 1 ≤ N) :
    (signSum N : ℝ) = Erdos371Aux.rise N - Erdos371Aux.fall N - 1 := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun n => (sign n : ℝ)) hN
  have hcast : (∑ n ∈ Finset.Ico 1 N, (sign n : ℝ)) = (signSum N : ℝ) := by simp [signSum]
  have h0 : (sign 0 : ℝ) = 1 := by norm_num [sign, comparison]
  simp only [Finset.sum_range_one, h0, hcast, sign_sum_range_real] at hsplit
  linarith

lemma zero_bias_of_hasDensity
    (h : {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2)) :
    Filter.Tendsto (fun N : ℕ => (Erdos371Aux.rise N - Erdos371Aux.fall N) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hcard (N : ℕ) :
      (({n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)} ∩ Set.Iio N).ncard : ℝ) =
        Erdos371Aux.rise N := by
    unfold Erdos371Aux.rise
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  have hrise : Filter.Tendsto (fun N : ℕ => Erdos371Aux.rise N / (N : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / 2)) := by
    unfold Set.HasDensity Set.partialDensity at h
    simpa only [Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, hcard] using h
  have hh : Filter.Tendsto (fun N : ℕ => 2 * (Erdos371Aux.rise N / (N : ℝ)) - 1)
      Filter.atTop (nhds (0 : ℝ)) := by
    convert (hrise.const_mul 2).sub (show Filter.Tendsto (fun _ : ℕ => (1 : ℝ))
      Filter.atTop (nhds 1) from tendsto_const_nhds) using 1; norm_num
  apply hh.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hc := Erdos371Aux.rises_add_falls N
  field_simp
  linarith

lemma sign_mean_iff_zero_bias :
    Filter.Tendsto (fun N : ℕ => (signSum N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun N : ℕ => (Erdos371Aux.rise N - Erdos371Aux.fall N) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  constructor
  · intro h
    have hh : Filter.Tendsto (fun N : ℕ => (signSum N : ℝ) / (N : ℝ) + 1 / (N : ℝ))
        Filter.atTop (nhds (0 : ℝ)) := by
      simpa using h.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    apply hh.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    rw [signSum_eq_bias N hN]
    ring
  · intro h
    have hh : Filter.Tendsto (fun N : ℕ =>
        (Erdos371Aux.rise N - Erdos371Aux.fall N) / (N : ℝ) - 1 / (N : ℝ))
        Filter.atTop (nhds (0 : ℝ)) := by
      simpa using h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    apply hh.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    rw [signSum_eq_bias N hN]
    ring

/-- The ordinary density statement is exactly the vanishing of the sign mean. -/
theorem hasDensity_iff_sign_mean :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) ↔
      Filter.Tendsto (fun N : ℕ => (signSum N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  constructor
  · intro h
    exact sign_mean_iff_zero_bias.mpr (zero_bias_of_hasDensity h)
  · intro h
    exact Erdos371Aux.hasDensity_of_zero_bias (sign_mean_iff_zero_bias.mp h)

/-- A halving recurrence with bounded increments: vanishing dyadic block sums
force the normalized full sums to vanish, including at odd arguments. -/
theorem tendsto_of_halving_delta (a : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, |a n| ≤ B * (n : ℝ))
    (hstep : ∀ n, |a (n + 1) - a n| ≤ B)
    (hdelta : Filter.Tendsto (fun m : ℕ => (a (2 * m) - a m) / (m : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ => a n / (n : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd := (Metric.tendsto_nhds.mp hdelta) (ε / 4) (by positivity)
  have hb := (Metric.tendsto_nhds.mp (tendsto_const_div_atTop_nhds_zero_nat B))
    (ε / 4) (by positivity)
  -- Both the dyadic increment and one bounded odd step are small compared to m.
  have hall : ∀ᶠ m : ℕ in Filter.atTop,
      1 ≤ m ∧ |a (2 * m) - a m| ≤ (ε / 4) * (m : ℝ) ∧
        B ≤ (ε / 4) * (m : ℝ) := by
    filter_upwards [hd, hb, Filter.eventually_ge_atTop (1 : ℕ)] with m hdm hbm hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hd' : |a (2 * m) - a m| / (m : ℝ) < ε / 4 := by
      simpa only [Real.dist_eq, sub_zero, abs_div, abs_of_pos hmpos] using hdm
    have hb' : B / (m : ℝ) < ε / 4 := by
      have hnonneg : 0 ≤ B / (m : ℝ) := div_nonneg hB hmpos.le
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hbm
    exact ⟨hm, le_of_lt ((div_lt_iff₀ hmpos).mp hd'),
      le_of_lt ((div_lt_iff₀ hmpos).mp hb')⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hall
  -- Below 2K use the linear bound; above it, induct using m = floor(n/2).
  have hstrong : ∀ n : ℕ,
      |a n| ≤ (ε / 2) * (n : ℝ) + B * ((2 * K : ℕ) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let m := n / 2
      by_cases hmk : m < K
      · have hnK : n ≤ 2 * K := by dsimp [m] at hmk; omega
        have hnKr : (n : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by exact_mod_cast hnK
        have hs := mul_le_mul_of_nonneg_left hnKr hB
        have he : 0 ≤ (ε / 2) * (n : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg n)
        exact le_trans (hbound n) (by linarith)
      · have hmK : K ≤ m := by omega
        obtain ⟨hmpos, hdiff, hsmallB⟩ := hK m hmK
        have hmn : m < n := by
          dsimp [m]
          exact Nat.div_lt_self (by omega) (by omega)
        have hi := ih m hmn
        have hnform : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
        have hdiffn : |a n - a m| ≤ (ε / 4) * (m : ℝ) + B := by
          rcases hnform with hn | hn
          · rw [hn]
            linarith
          · rw [hn]
            calc
              |a (2 * m + 1) - a m| =
                  |(a (2 * m + 1) - a (2 * m)) + (a (2 * m) - a m)| := by congr 1; ring
              _ ≤ |a (2 * m + 1) - a (2 * m)| + |a (2 * m) - a m| := abs_add_le _ _
              _ ≤ (ε / 4) * (m : ℝ) + B := by linarith [hstep (2 * m)]
        have hhalf_nat : 2 * m ≤ n := by dsimp [m]; omega
        have hhalf : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhalf_nat
        have hscaled := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ ε / 2 by positivity)
        have htri : |a n| ≤ |a m| + |a n - a m| := by
          calc
            |a n| = |a m + (a n - a m)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        nlinarith
  -- The additive constant in the bound disappears after division by n.
  have hc := (Metric.tendsto_nhds.mp
    (tendsto_const_div_atTop_nhds_zero_nat (B * ((2 * K : ℕ) : ℝ))))
      (ε / 2) (by positivity)
  filter_upwards [hc, Filter.eventually_ge_atTop (1 : ℕ)] with n hcn hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc' : B * ((2 * K : ℕ) : ℝ) / (n : ℝ) < ε / 2 := by
    have hx : |B * ((2 * K : ℕ) : ℝ) / (n : ℝ)| < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hcn
    exact lt_of_le_of_lt (le_abs_self _) hx
  have hq : |a n / (n : ℝ)| ≤ ε / 2 + B * ((2 * K : ℕ) : ℝ) / (n : ℝ) := by
    rw [abs_div, abs_of_pos hnpos]
    calc
      _ ≤ ((ε / 2) * (n : ℝ) + B * ((2 * K : ℕ) : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (hstrong n) hnpos.le
      _ = _ := by field_simp
  simpa only [Real.dist_eq, sub_zero] using (show |a n / (n : ℝ)| < ε by linarith)

/-- A vanishing normalized sequence has vanishing normalized dyadic increments. -/
lemma tendsto_halving_delta_of_mean (a : ℕ → ℝ)
    (h : Filter.Tendsto (fun n : ℕ => a n / (n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m : ℕ => (a (2 * m) - a m) / (m : ℝ))
      Filter.atTop (nhds 0) := by
  have hdouble : Filter.Tendsto (fun m : ℕ => 2 * m) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * m by omega)
    exact Filter.tendsto_id
  have ha := h.comp hdouble
  have hh : Filter.Tendsto (fun m : ℕ =>
      2 * (a (2 * m) / ((2 * m : ℕ) : ℝ)) - a m / (m : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [Function.comp_def, mul_zero, sub_self] using (ha.const_mul 2).sub h
  apply hh.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  push_cast
  field_simp

/-- Generic equivalence between a full mean and its dyadic block increment. -/
theorem mean_iff_halving_delta (a : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n, |a n| ≤ B * (n : ℝ))
    (hstep : ∀ n, |a (n + 1) - a n| ≤ B) :
    Filter.Tendsto (fun n : ℕ => a n / (n : ℝ)) Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun m : ℕ => (a (2 * m) - a m) / (m : ℝ))
      Filter.atTop (nhds 0) := by
  constructor
  · exact tendsto_halving_delta_of_mean a
  · exact tendsto_of_halving_delta a B hB hbound hstep

lemma dyadic_sum_identity_real (M : ℕ) (hM : 1 ≤ M) :
    (signSum (2 * M) : ℝ) - (signSum M : ℝ) = 1 + (orientationSum M : ℝ) := by
  exact_mod_cast dyadic_sum_identity M hM

/-- The exact integer identity identifies the normalized block increment with
    the normalized orientation sum, up to the vanishing `1/M` term. -/
lemma halving_delta_iff_orientation_mean :
    Filter.Tendsto (fun M : ℕ => ((signSum (2 * M) : ℝ) - (signSum M : ℝ)) / (M : ℝ))
        Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun M : ℕ => (orientationSum M : ℝ) / (M : ℝ))
        Filter.atTop (nhds 0) := by
  constructor
  · intro h
    have hh : Filter.Tendsto (fun M : ℕ =>
        ((signSum (2 * M) : ℝ) - (signSum M : ℝ)) / (M : ℝ) - 1 / (M : ℝ))
        Filter.atTop (nhds (0 : ℝ)) := by
      simpa using h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    apply hh.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
    rw [dyadic_sum_identity_real M hM]
    ring
  · intro h
    have hh : Filter.Tendsto (fun M : ℕ => (orientationSum M : ℝ) / (M : ℝ) + 1 / (M : ℝ))
        Filter.atTop (nhds (0 : ℝ)) := by
      simpa using h.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    apply hh.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
    rw [dyadic_sum_identity_real M hM]
    ring

/-- The conjectured ordinary density holds if and only if the normalized
orientation sum tends to zero. No such cancellation is proved here. -/
theorem hasDensity_iff_orientation_mean :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) ↔
      Filter.Tendsto (fun M : ℕ => (orientationSum M : ℝ) / (M : ℝ))
        Filter.atTop (nhds 0) := by
  have hmean := mean_iff_halving_delta (fun n => (signSum n : ℝ)) 1 (by norm_num)
    (by intro n; simpa using signSum_abs_le_real n) signSum_step_abs_le
  exact hasDensity_iff_sign_mean.trans (hmean.trans halving_delta_iff_orientation_mean)

/-- A precise sufficient hypothesis for the desired ordinary density. -/
theorem hasDensity_of_orientation_mean_zero
    (h : Filter.Tendsto (fun M : ℕ => (orientationSum M : ℝ) / (M : ℝ))
      Filter.atTop (nhds 0)) :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) :=
  hasDensity_iff_orientation_mean.mpr h

@[simp] lemma orientation_zero : orientation 0 = 0 := by
  simp [orientation]

/-- The number of indices below `N` with positive orientation. -/
noncomputable def positiveOrientationCount (N : ℕ) : ℝ :=
  ((Finset.range N).filter fun m => orientation m = 1).card

lemma orientation_indicator (m : ℕ) (hm : 1 ≤ m) :
    (orientation m : ℝ) = 2 * (if orientation m = 1 then (1 : ℝ) else 0) - 1 := by
  rcases orientation_eq_one_or_neg_one m hm with h | h <;> norm_num [h]

lemma sum_orientation_indicators (N : ℕ) :
    (∑ m ∈ Finset.Ico 1 N, if orientation m = 1 then (1 : ℝ) else 0) =
      positiveOrientationCount N := by
  have hs : (Finset.range N).filter (fun m => orientation m = 1) =
      (Finset.Ico 1 N).filter (fun m => orientation m = 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hmN, hm⟩
      have hm0 : m ≠ 0 := by
        intro h
        subst m
        simp at hm
      exact ⟨⟨by omega, hmN⟩, hm⟩
    · rintro ⟨⟨_, hmN⟩, hm⟩
      exact ⟨hmN, hm⟩
  unfold positiveOrientationCount
  rw [hs]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- For positive `N`, the orientation sum is twice the positive-orientation
count, minus the total number of eligible indices. -/
lemma orientationSum_eq_positive_count (N : ℕ) (hN : 1 ≤ N) :
    (orientationSum N : ℝ) = 2 * positiveOrientationCount N - (N : ℝ) + 1 := by
  calc
    (orientationSum N : ℝ) = ∑ m ∈ Finset.Ico 1 N, (orientation m : ℝ) := by
      simp [orientationSum]
    _ = ∑ m ∈ Finset.Ico 1 N, (2 * (if orientation m = 1 then (1 : ℝ) else 0) - 1) := by
      apply Finset.sum_congr rfl
      intro m hm
      exact orientation_indicator m (Finset.mem_Ico.mp hm).1
    _ = 2 * positiveOrientationCount N - (N : ℝ) + 1 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_orientation_indicators]
      simp [Nat.card_Ico, Nat.cast_sub hN]; ring

lemma positive_orientation_hasDensity_iff_mean :
    {m : ℕ | orientation m = 1}.HasDensity (1 / 2) ↔
      Filter.Tendsto (fun N : ℕ => (orientationSum N : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := by
  have hcard (N : ℕ) :
      (({m : ℕ | orientation m = 1} ∩ Set.Iio N).ncard : ℝ) = positiveOrientationCount N := by
    unfold positiveOrientationCount
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  have hden : {m : ℕ | orientation m = 1}.HasDensity (1 / 2) ↔
      Filter.Tendsto (fun N : ℕ => positiveOrientationCount N / (N : ℝ))
        Filter.atTop (nhds ((1 : ℝ) / 2)) := by
    unfold Set.HasDensity Set.partialDensity
    simp only [Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, hcard]
  rw [hden]
  constructor
  · intro h
    have hh : Filter.Tendsto (fun N : ℕ =>
        2 * (positiveOrientationCount N / (N : ℝ)) - 1 + 1 / (N : ℝ))
        Filter.atTop (nhds (0 : ℝ)) := by
      convert ((h.const_mul 2).sub_const 1).add
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) using 1; norm_num
    apply hh.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [orientationSum_eq_positive_count N hN]
    field_simp
  · intro h
    have hh : Filter.Tendsto (fun N : ℕ =>
        ((orientationSum N : ℝ) / (N : ℝ) + 1 - 1 / (N : ℝ)) / 2)
        Filter.atTop (nhds ((1 : ℝ) / 2)) := by
      convert ((h.add_const 1).sub
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).div_const 2 using 1; norm_num
    apply hh.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [orientationSum_eq_positive_count N hN]
    field_simp; ring

/-- The target density is equivalent to density one half for positive orientation. -/
theorem hasDensity_iff_positive_orientation_density :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) ↔
      {m : ℕ | orientation m = 1}.HasDensity (1 / 2) :=
  hasDensity_iff_orientation_mean.trans positive_orientation_hasDensity_iff_mean.symm

/-- On all natural indices (including zero), the positive orientation set is
    precisely the union of the three cyclic orderings. -/
lemma positive_orientation_set_eq_cyclic :
    {m : ℕ | orientation m = 1} =
      {m : ℕ |
        (Nat.maxPrimeFac m < Nat.maxPrimeFac (2 * m + 1) ∧
         Nat.maxPrimeFac (2 * m + 1) < Nat.maxPrimeFac (m + 1)) ∨
        (Nat.maxPrimeFac (2 * m + 1) < Nat.maxPrimeFac (m + 1) ∧
         Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac m) ∨
        (Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac m ∧
         Nat.maxPrimeFac m < Nat.maxPrimeFac (2 * m + 1))} := by
  ext m
  change orientation m = 1 ↔ _
  by_cases hm : m = 0
  · subst m
    simp
  · exact orientation_eq_one_iff_cyclic m (by omega)

/-- The conjectured density is equivalent to density one half of the union of
    the three positive cyclic orders; neither density is established here. -/
theorem hasDensity_iff_cyclic_density :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) ↔
      {m : ℕ |
        (Nat.maxPrimeFac m < Nat.maxPrimeFac (2 * m + 1) ∧
         Nat.maxPrimeFac (2 * m + 1) < Nat.maxPrimeFac (m + 1)) ∨
        (Nat.maxPrimeFac (2 * m + 1) < Nat.maxPrimeFac (m + 1) ∧
         Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac m) ∨
        (Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac m ∧
         Nat.maxPrimeFac m < Nat.maxPrimeFac (2 * m + 1))}.HasDensity (1 / 2) := by
  rw [← positive_orientation_set_eq_cyclic]
  exact hasDensity_iff_positive_orientation_density

end Erdos371Dyadic

-- These checks expose the transitive axiom dependencies of the key results.
#print axioms Erdos371Dyadic.orientation_distinct
#print axioms Erdos371Dyadic.orientation_eq_one_iff_cyclic
#print axioms Erdos371Dyadic.orientation_eq_neg_one_iff_cyclic
#print axioms Erdos371Dyadic.dyadic_sign_identity
#print axioms Erdos371Dyadic.dyadic_sum_identity
#print axioms Erdos371Dyadic.mean_iff_halving_delta
#print axioms Erdos371Dyadic.hasDensity_iff_orientation_mean
#print axioms Erdos371Dyadic.orientationSum_eq_positive_count
#print axioms Erdos371Dyadic.hasDensity_iff_cyclic_density
#print axioms Erdos371Dyadic.hasDensity_of_orientation_mean_zero
