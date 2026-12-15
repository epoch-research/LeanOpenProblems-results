import Submission.Necessary

/-!
# Counting consequences for Erdős Problem 66

The arguments here only use the definition of the ordered representation
function.  The existence or non-existence of a set with the Erdős 66
asymptotic is not assumed.
-/

namespace Erdos66

open Filter AdditiveCombinatorics
open scoped Topology BigOperators

/-- The elements of `A` not exceeding `N`. -/
noncomputable def elementsUpTo (A : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (fun n ↦ n ∈ A)

/-- The counting function `#(A ∩ [0,N])`. -/
noncomputable def count (A : Set ℕ) (N : ℕ) : ℕ := (elementsUpTo A N).card

@[simp] theorem mem_elementsUpTo (A : Set ℕ) (N n : ℕ) :
    n ∈ elementsUpTo A N ↔ n ≤ N ∧ n ∈ A := by
  classical
  simp [elementsUpTo]

open scoped Classical in
/-- The counting function is the cardinality of the required filtered range. -/
theorem count_def (A : Set ℕ) (N : ℕ) :
    count A N = ((Finset.range (N + 1)).filter (fun n ↦ n ∈ A)).card := by
  classical
  rfl

/-- Summing `sumRep` through `N` counts pairs in `A` with sum at most `N`. -/
theorem sum_sumRep_eq_card_pairs (A : Set ℕ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), sumRep A n) =
      (((elementsUpTo A N).product (elementsUpTo A N)).filter
        (fun p ↦ p.1 + p.2 ≤ N)).card := by
  classical
  let s := elementsUpTo A N
  let t := s.product s
  have hfiber (n : ℕ) (hn : n ∈ Finset.range (N + 1)) :
      (t.filter (fun p ↦ p.1 + p.2 = n)).card = sumRep A n := by
    rw [sumRep_def]
    congr 1
    ext ⟨a, b⟩
    have hn' : n ≤ N := by simpa using hn
    simp only [t, s, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      mem_elementsUpTo, Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨⟨⟨_, ha⟩, _, hb⟩, hs⟩
      exact ⟨hs, ha, hb⟩
    · rintro ⟨hs, ha, hb⟩
      exact ⟨⟨⟨by omega, ha⟩, by omega, hb⟩, hs⟩
  calc
    (∑ n ∈ Finset.range (N + 1), sumRep A n) =
        ∑ n ∈ Finset.range (N + 1), (t.filter (fun p ↦ p.1 + p.2 = n)).card := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (hfiber n hn).symm
    _ = (t.filter (fun p ↦ p.1 + p.2 ≤ N)).card := by
      simpa only [Finset.mem_range, Nat.lt_succ_iff] using
        Finset.sum_card_fiberwise_eq_card_filter t (Finset.range (N + 1))
          (fun p ↦ p.1 + p.2)

/-- Every representation of a number at most `N` gives a pair counted in
`count A N ^ 2`. -/
theorem sum_sumRep_le_count_sq (A : Set ℕ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), sumRep A n) ≤ count A N ^ 2 := by
  classical
  rw [sum_sumRep_eq_card_pairs]
  simpa [count, pow_two, Finset.card_product] using
    Finset.card_filter_le ((elementsUpTo A N).product (elementsUpTo A N))
      (fun p ↦ p.1 + p.2 ≤ N)

/-- Every ordered pair counted by `count A N ^ 2` has sum at most `2N`. -/
theorem count_sq_le_sum_sumRep (A : Set ℕ) (N : ℕ) :
    count A N ^ 2 ≤ ∑ n ∈ Finset.range (2 * N + 1), sumRep A n := by
  classical
  rw [sum_sumRep_eq_card_pairs]
  have hsub : (elementsUpTo A N).product (elementsUpTo A N) ⊆
      (((elementsUpTo A (2 * N)).product (elementsUpTo A (2 * N))).filter
        (fun p ↦ p.1 + p.2 ≤ 2 * N)) := by
    intro ⟨a, b⟩ hp
    simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_filter,
      mem_elementsUpTo] at hp ⊢
    rcases hp with ⟨⟨ha, hA⟩, hb, hB⟩
    exact ⟨⟨⟨by omega, hA⟩, by omega, hB⟩, by omega⟩
  simpa [count, pow_two, Finset.card_product] using Finset.card_le_card hsub

/-- The trivial antidiagonal bound, useful for finitely many exceptional indices. -/
theorem sumRep_le_succ (A : Set ℕ) (n : ℕ) : sumRep A n ≤ n + 1 := by
  classical
  rw [sumRep_def]
  simpa using Finset.card_filter_le (Finset.HasAntidiagonal.antidiagonal n)
    (fun p : ℕ × ℕ ↦ p.1 ∈ A ∧ p.2 ∈ A)

/-- `log` is monotone on natural numbers, including the convention `log 0 = 0`. -/
theorem log_nat_mono {m n : ℕ} (hmn : m ≤ n) : Real.log m ≤ Real.log n := by
  by_cases hm : m = 0
  · subst m
    simpa using Real.log_natCast_nonneg n
  · apply Real.log_le_log
    · exact_mod_cast (Nat.pos_of_ne_zero hm)
    · exact_mod_cast hmn

/-- The logarithm of a natural number tends to infinity. -/
theorem tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- A positive asymptotic gives eventual upper and lower pointwise estimates. -/
theorem sumRep_eventually_bounds (A : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, (c / 2) * Real.log n ≤ (sumRep A n : ℝ) ∧
      (sumRep A n : ℝ) ≤ (2 * c) * Real.log n := by
  have hleft : c / 2 < c := by linarith
  have hright : c < 2 * c := by linarith
  filter_upwards [h.eventually (Ioo_mem_nhds hleft hright),
    eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  exact ⟨(le_div_iff₀ hlog).mp hn.1.le, (div_le_iff₀ hlog).mp hn.2.le⟩

/-- If `n ≤ 2N`, then `log n ≤ 2 log N`, provided `N ≥ 2`. -/
theorem log_le_two_log_of_le_two_mul {N n : ℕ} (hN : 2 ≤ N) (hn : n ≤ 2 * N) :
    Real.log n ≤ 2 * Real.log N := by
  have hN0 : (N : ℝ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have htwo : Real.log (2 : ℝ) ≤ Real.log N := by
    simpa using log_nat_mono hN
  have h := log_nat_mono hn
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hN0] at h
  linarith

/-- A number in the upper half of a sufficiently large interval has logarithm
at least half the logarithm of the right endpoint. -/
theorem log_half_interval_lower {N n : ℕ} (hN : 2 ≤ N) (hn : N / 2 ≤ n)
    (hlog : 2 * Real.log 4 ≤ Real.log N) : Real.log N / 2 ≤ Real.log n := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have hrel : N ≤ 4 * n := by omega
  have h := log_nat_mono hrel
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hn0] at h
  linarith

/-- At least half of the indices from `0` to `N` lie in the upper half. -/
theorem half_le_card_upper_half (N : ℕ) :
    (N : ℝ) / 2 ≤ ((Finset.Ico (N / 2) (N + 1)).card : ℝ) := by
  have hnat : N ≤ 2 * (Finset.Ico (N / 2) (N + 1)).card := by
    rw [Nat.card_Ico]
    omega
  have hreal : (N : ℝ) ≤ 2 * ((Finset.Ico (N / 2) (N + 1)).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- An explicit eventual upper bound for the square of the counting function. -/
theorem count_sq_eventually_le (A : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ N : ℕ in atTop,
      (count A N : ℝ) ^ 2 ≤ (15 * c) * (N : ℝ) * Real.log N := by
  classical
  obtain ⟨K, hK⟩ := (sumRep_eventually_bounds A c hc h).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    tendsto_log_nat_atTop.eventually_ge_atTop (((K + 1 : ℕ) : ℝ) / c)] with N hN hlarge
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hKlog : ((K + 1 : ℕ) : ℝ) ≤ c * Real.log N := by
    have h' := (div_le_iff₀ hc).mp hlarge
    nlinarith
  have hpoint : ∀ n ∈ Finset.range (2 * N + 1),
      (sumRep A n : ℝ) ≤ 5 * c * Real.log N := by
    intro n hn
    have hnle : n ≤ 2 * N := by simpa using hn
    by_cases hnk : K ≤ n
    · have hrep := (hK n hnk).2
      have hlog' := log_le_two_log_of_le_two_mul hN hnle
      have hmul := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 2 * c by positivity)
      have hnonneg : 0 ≤ c * Real.log N := mul_nonneg hc.le hlog
      nlinarith
    · have hnat : sumRep A n ≤ K + 1 := by
        have hrep := sumRep_le_succ A n
        omega
      have hrep : (sumRep A n : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hnonneg : 0 ≤ c * Real.log N := mul_nonneg hc.le hlog
      nlinarith
  have hsum : (∑ n ∈ Finset.range (2 * N + 1), (sumRep A n : ℝ)) ≤
      (2 * (N : ℝ) + 1) * (5 * c * Real.log N) := by
    simpa [nsmul_eq_mul] using
      Finset.sum_le_card_nsmul (Finset.range (2 * N + 1))
        (fun n ↦ (sumRep A n : ℝ)) (5 * c * Real.log N) hpoint
  have hpair : (count A N : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.range (2 * N + 1), (sumRep A n : ℝ) := by
    exact_mod_cast count_sq_le_sum_sumRep A N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hmul : (2 * (N : ℝ) + 1) * (5 * c * Real.log N) ≤
      (3 * (N : ℝ)) * (5 * c * Real.log N) := by
    apply mul_le_mul_of_nonneg_right (by linarith)
    positivity
  calc
    (count A N : ℝ) ^ 2 ≤ ∑ n ∈ Finset.range (2 * N + 1), (sumRep A n : ℝ) := hpair
    _ ≤ (2 * (N : ℝ) + 1) * (5 * c * Real.log N) := hsum
    _ ≤ (3 * (N : ℝ)) * (5 * c * Real.log N) := hmul
    _ = (15 * c) * (N : ℝ) * Real.log N := by ring

/-- An explicit eventual lower bound for the square of the counting function. -/
theorem count_sq_eventually_ge (A : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ N : ℕ in atTop,
      (c / 8) * (N : ℝ) * Real.log N ≤ (count A N : ℝ) ^ 2 := by
  classical
  obtain ⟨K, hK⟩ := (sumRep_eventually_bounds A c hc h).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (2 * K + 2),
    tendsto_log_nat_atTop.eventually_ge_atTop (2 * Real.log 4)] with N hN hlog
  have hN2 : 2 ≤ N := by omega
  have hpoint : ∀ n ∈ Finset.Ico (N / 2) (N + 1),
      (c / 4) * Real.log N ≤ (sumRep A n : ℝ) := by
    intro n hn
    have hnge : N / 2 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnK : K ≤ n := by omega
    have hrep := (hK n hnK).1
    have hlog' := log_half_interval_lower hN2 hnge hlog
    have hmul := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ c / 2 by positivity)
    nlinarith
  have hsum : ((Finset.Ico (N / 2) (N + 1)).card : ℝ) * ((c / 4) * Real.log N) ≤
      ∑ n ∈ Finset.Ico (N / 2) (N + 1), (sumRep A n : ℝ) := by
    simpa [nsmul_eq_mul] using
      Finset.card_nsmul_le_sum (Finset.Ico (N / 2) (N + 1))
        (fun n ↦ (sumRep A n : ℝ)) ((c / 4) * Real.log N) hpoint
  have hsub : Finset.Ico (N / 2) (N + 1) ⊆ Finset.range (N + 1) := by
    intro n hn
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
  have hsum_le : (∑ n ∈ Finset.Ico (N / 2) (N + 1), (sumRep A n : ℝ)) ≤
      ∑ n ∈ Finset.range (N + 1), (sumRep A n : ℝ) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have hpair : (∑ n ∈ Finset.range (N + 1), (sumRep A n : ℝ)) ≤
      (count A N : ℝ) ^ 2 := by
    exact_mod_cast sum_sumRep_le_count_sq A N
  have hbase : (c / 8) * (N : ℝ) * Real.log N ≤
      ((Finset.Ico (N / 2) (N + 1)).card : ℝ) * ((c / 4) * Real.log N) := by
    calc
      (c / 8) * (N : ℝ) * Real.log N =
          ((N : ℝ) / 2) * ((c / 4) * Real.log N) := by ring
      _ ≤ ((Finset.Ico (N / 2) (N + 1)).card : ℝ) * ((c / 4) * Real.log N) := by
        apply mul_le_mul_of_nonneg_right (half_le_card_upper_half N)
        exact mul_nonneg (by positivity) (Real.log_natCast_nonneg N)
  exact hbase.trans (hsum.trans (hsum_le.trans hpair))

/-- The Erdős 66 asymptotic implies two-sided bounds with explicit constants. -/
theorem count_sq_eventually_between (A : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ N : ℕ in atTop,
      (c / 8) * (N : ℝ) * Real.log N ≤ (count A N : ℝ) ^ 2 ∧
      (count A N : ℝ) ^ 2 ≤ (15 * c) * (N : ℝ) * Real.log N :=
  (count_sq_eventually_ge A c hc h).and (count_sq_eventually_le A c hc h)

/-- The same explicit bounds follow from the original nonzero-limit form of
Erdős 66, since such a limit is necessarily positive. -/
theorem count_sq_eventually_between_of_ne_zero (A : Set ℕ) (c : ℝ) (hc : c ≠ 0)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ N : ℕ in atTop,
      (c / 8) * (N : ℝ) * Real.log N ≤ (count A N : ℝ) ^ 2 ∧
      (count A N : ℝ) ^ 2 ≤ (15 * c) * (N : ℝ) * Real.log N :=
  count_sq_eventually_between A c (sumRep_limit_pos A c hc h) h

/-- There are positive constants and a natural threshold for the desired
upper and lower density bounds. -/
theorem exists_count_sq_bounds (A : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧ ∃ N0 : ℕ, ∀ N ≥ N0,
      C1 * (N : ℝ) * Real.log N ≤ (count A N : ℝ) ^ 2 ∧
      (count A N : ℝ) ^ 2 ≤ C2 * (N : ℝ) * Real.log N := by
  refine ⟨c / 8, 15 * c, by positivity, by positivity, ?_⟩
  exact (count_sq_eventually_between A c hc h).exists_forall_of_atTop

/-- The same two-sided estimate in square-root form. -/
theorem count_eventually_sqrt_bounds (A : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ N : ℕ in atTop,
      Real.sqrt ((c / 8) * (N : ℝ) * Real.log N) ≤ (count A N : ℝ) ∧
      (count A N : ℝ) ≤ Real.sqrt ((15 * c) * (N : ℝ) * Real.log N) := by
  filter_upwards [count_sq_eventually_between A c hc h] with N hN
  constructor
  · have hs := Real.sqrt_le_sqrt hN.1
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg (count A N) :
      (0 : ℝ) ≤ count A N)] using hs
  · have hs := Real.sqrt_le_sqrt hN.2
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg (count A N) :
      (0 : ℝ) ≤ count A N)] using hs

/-- Any set with the hypothesized positive representation asymptotic has
ordinary natural density zero. -/
theorem count_div_tendsto_zero (A : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ (count A N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hlogdiv : Tendsto (fun N : ℕ ↦ Real.log N / (N : ℝ)) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using ht
  have hmain : Tendsto (fun N : ℕ ↦ (15 * c) * Real.log N / (N : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using hlogdiv.const_mul (15 * c)
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt ((15 * c) * Real.log N / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hmain
  have hbound : ∀ᶠ N : ℕ in atTop,
      (count A N : ℝ) / (N : ℝ) ≤ Real.sqrt ((15 * c) * Real.log N / (N : ℝ)) := by
    filter_upwards [count_sq_eventually_le A c hc h, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hdiv := div_le_div_of_nonneg_right hN (sq_nonneg (N : ℝ))
    have heq : (15 * c * (N : ℝ) * Real.log N) / (N : ℝ) ^ 2 =
        (15 * c) * Real.log N / (N : ℝ) := by
      field_simp
    have hsq : ((count A N : ℝ) / (N : ℝ)) ^ 2 ≤
        (15 * c) * Real.log N / (N : ℝ) := by
      simpa only [div_pow, heq] using hdiv
    have hnonneg : 0 ≤ (count A N : ℝ) / (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hnonneg] using Real.sqrt_le_sqrt hsq
  exact squeeze_zero' (Eventually.of_forall fun N ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbound hsqrt

open scoped Classical in
/-- The conventional proportion in `[0,N)` also tends to zero. -/
theorem natural_density_zero (A : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter (fun n ↦ n ∈ A)).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  classical
  apply squeeze_zero (fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ?_ (count_div_tendsto_zero A c hc h)
  intro N
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hbound : ((Finset.range N).filter (fun n ↦ n ∈ A)).card ≤ count A N := by
    apply Finset.card_le_card
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    exact (mem_elementsUpTo A N n).mpr ⟨Nat.le_of_lt (Finset.mem_range.mp hn'.1), hn'.2⟩
  exact_mod_cast hbound

/-- The counting function of a set satisfying the positive asymptotic is
unbounded, in fact it tends to infinity. -/
theorem count_tendsto_atTop (A : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    Tendsto (count A) atTop atTop := by
  have hc8 : 0 < c / 8 := by positivity
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [count_sq_eventually_ge A c hc h,
    tendsto_log_nat_atTop.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (((m : ℝ) ^ 2) / (c / 8))]
    with N hsq hlog hN
  have hbase : (m : ℝ) ^ 2 ≤ (c / 8) * (N : ℝ) := by
    have h' := (div_le_iff₀ hc8).mp hN
    nlinarith
  have hlogmul : (c / 8) * (N : ℝ) ≤ (c / 8) * (N : ℝ) * Real.log N :=
    le_mul_of_one_le_right (by positivity) hlog
  have hsq' : (m : ℝ) ^ 2 ≤ (count A N : ℝ) ^ 2 := hbase.trans (hlogmul.trans hsq)
  have hm : (m : ℝ) ≤ (count A N : ℝ) :=
    (sq_le_sq₀ (Nat.cast_nonneg m) (Nat.cast_nonneg (count A N))).mp hsq'
  exact_mod_cast hm

/-- In particular the set must be infinite (while still having density zero). -/
theorem infinite_of_sumRep_asymptotic (A : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    A.Infinite := by
  classical
  intro hfin
  have hbounded (N : ℕ) : count A N ≤ hfin.toFinset.card := by
    apply Finset.card_le_card
    intro n hn
    exact hfin.mem_toFinset.mpr ((mem_elementsUpTo A N n).mp hn).2
  obtain ⟨N, hN⟩ := ((count_tendsto_atTop A c hc h).eventually_gt_atTop
    hfin.toFinset.card).exists
  exact (not_lt_of_ge (hbounded N)) hN

end Erdos66
