import FormalConjecturesUtil

/-!
# An exact conditional balanced-divisor reduction for Erdős 975

This independent file uses the source sum literally, but does not import or use
`Submission.Spec` or its conjecture. The original proposition is copied only as
`SourceStatement`, a definition. All results below are unconditional except for
explicit limit hypotheses.

For degree at least three and eventual positivity we prove that `n^2 < f(n)`
eventually. Thus the small-factor regions are disjoint, and the source sum is
`2 * smallSum + balancedSum` up to an eventually fixed finite prefix. Assuming
only `smallSum / (N log N) → A`, the original real-variable limit at `c` is
therefore equivalent to `balancedSum / (N log N) → c - 2*A`. If `A > 0`, existence
of a positive original limit is equivalent to existence of any finite balanced
limit. That balanced limit is automatically nonnegative.

A fully proved monotone Riesz transfer is also included: convergence of
`balancedRiesz / (N^2 log N)` to `k` implies convergence of
`balancedSum / (N log N)` to `2*k`.

The small-divisor asymptotic and existence of either balanced limit are NOT proved
here. In particular this file does not prove the original conjecture.

The source/floor and partition proofs adapt the independent files
`Semantic975CrossCheck.lean` and `AnalyticRoute975Spec.lean`.
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Balanced975Reduction

/-- The exact source expression, including its truncation of negative values. -/
noncomputable def Erdos975Sum (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ n ≤ ⌊x⌋₊, σ 0 ⌊f.eval ↑n⌋₊

/-- A copy of the source proposition, not an asserted theorem. -/
def SourceStatement : Prop :=
  ∀ f : ℤ[X], f.natDegree ≠ 0 → Irreducible f →
    (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) →
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)

/-- Counts natural divisors of the absolute value; `Nat.divisors 0 = ∅`. -/
noncomputable def divisorSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ((f.eval (n : ℤ)).natAbs.divisors.card : ℝ)

noncomputable def truncatedSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ((f.eval (n : ℤ)).toNat.divisors.card : ℝ)

/-- The small-divisor cutoff is the individual index `n`, not the outer `N`. -/
noncomputable def smallAt (f : ℤ[X]) (n : ℕ) : ℕ :=
  ((f.eval (n : ℤ)).natAbs.divisors.filter (fun u ↦ u ≤ n)).card

noncomputable def smallSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (smallAt f n : ℝ)

/-- Ordered balanced factorizations: both factors exceed the individual `n`.
Absolute value is harmless on the eventually positive tail. -/
noncomputable def balancedAt (f : ℤ[X]) (n : ℕ) : ℕ :=
  ((f.eval (n : ℤ)).natAbs.divisors.filter
    (fun u ↦ n < u ∧ n < (f.eval (n : ℤ)).natAbs / u)).card

noncomputable def balancedSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (balancedAt f n : ℝ)

theorem positivity_iff_natural (f : ℤ[X]) :
    (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) ↔
      (∀ᶠ n : ℕ in atTop, 1 ≤ f.eval (n : ℤ)) := by
  constructor
  · exact tendsto_natCast_atTop_atTop.eventually
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    apply eventually_atTop.mpr
    refine ⟨(N : ℤ), fun n hn ↦ ?_⟩
    have hn0 : 0 ≤ n := le_trans (Int.natCast_nonneg N) hn
    have hNn : N ≤ n.toNat := by omega
    simpa only [Int.toNat_of_nonneg hn0] using hN n.toNat hNn

theorem real_eval (f : ℤ[X]) (n : ℤ) :
    (f.map (Int.castRingHom ℝ)).eval (n : ℝ) = ((f.eval n : ℤ) : ℝ) := by
  rw [eval_map]
  exact eval₂_at_apply (Int.castRingHom ℝ) n

/-- For a nonconstant integer polynomial, the sign condition is exactly the
one in the source statement, not an extra analytic hypothesis. -/
theorem leadingCoeff_pos_iff_eventual (f : ℤ[X]) (hd : 0 < f.natDegree) :
    0 < f.leadingCoeff ↔ (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) := by
  let P : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hdP : 0 < P.degree := by
    dsimp [P]
    rw [degree_map_eq_of_injective (Int.cast_injective (α := ℝ))]
    exact natDegree_pos_iff_degree_pos.mp hd
  have hlc : P.leadingCoeff = (f.leadingCoeff : ℝ) := by
    exact leadingCoeff_map_of_injective (Int.cast_injective (α := ℝ)) f
  constructor
  · intro hpos
    have hp : 0 ≤ P.leadingCoeff := by rw [hlc]; exact_mod_cast hpos.le
    have hlim := (P.tendsto_atTop_of_leadingCoeff_nonneg hdP hp).comp
      (tendsto_intCast_atTop_atTop (R := ℝ))
    filter_upwards [hlim.eventually_ge_atTop 1] with n hn
    change 1 ≤ (f.map (Int.castRingHom ℝ)).eval (n : ℝ) at hn
    rw [real_eval] at hn
    exact_mod_cast hn
  · intro hev
    by_contra hnpos
    have hp : P.leadingCoeff ≤ 0 := by
      rw [hlc]
      exact_mod_cast (le_of_not_gt hnpos)
    have hlim := (P.tendsto_atBot_of_leadingCoeff_nonpos hdP hp).comp
      (tendsto_intCast_atTop_atTop (R := ℝ))
    obtain ⟨n, hn, hn'⟩ := (hev.and (hlim.eventually_le_atBot 0)).exists
    change (f.map (Int.castRingHom ℝ)).eval (n : ℝ) ≤ 0 at hn'
    rw [real_eval] at hn'
    have hz : f.eval n ≤ 0 := by exact_mod_cast hn'
    omega

/-- A positive polynomial eventually exceeds every lower-degree monomial.
This is a polynomial growth fact, not an analytic number theory hypothesis. -/
theorem eventually_pow_lt_eval (f : ℤ[X]) (k : ℕ) (hd : k < f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∀ᶠ n : ℤ in atTop, n ^ k < f.eval n := by
  have hdeg : (X ^ k : ℤ[X]).natDegree < f.natDegree := by simpa using hd
  have hsubdeg : (f - X ^ k).natDegree = f.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt hdeg
  have hsubpos : 0 < (f - X ^ k).leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hdeg)]
    exact (leadingCoeff_pos_iff_eventual f (by omega)).mpr hpos
  have hev := (leadingCoeff_pos_iff_eventual (f - X ^ k)
    (by rw [hsubdeg]; omega)).mp hsubpos
  filter_upwards [hev] with n hn
  simp only [eval_sub, eval_pow, eval_X] at hn
  omega

/-- In particular, no growth hypothesis has to be added to the reduction. -/
theorem eventually_sq_lt_eval (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∀ᶠ n : ℕ in atTop, (n : ℤ) ^ 2 < f.eval (n : ℤ) :=
  (tendsto_natCast_atTop_atTop (R := ℤ)).eventually
    (eventually_pow_lt_eval f 2 (by omega) hpos)

theorem eventually_sq_lt_natAbs_eval (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∀ᶠ n : ℕ in atTop, n * n < (f.eval (n : ℤ)).natAbs := by
  filter_upwards [eventually_sq_lt_eval f hd hpos] with n hn
  have hz : 0 ≤ f.eval (n : ℤ) := (sq_nonneg (n : ℤ)).trans hn.le
  have hcast : ((n * n : ℕ) : ℤ) < ((f.eval (n : ℤ)).natAbs : ℤ) := by
    rw [Int.natAbs_of_nonneg hz]
    simpa only [Nat.cast_mul, pow_two] using hn
  exact_mod_cast hcast

/-- The factor 2 is exact when the two small-factor regions are disjoint. -/
theorem exact_balanced_partition (m N : ℕ) (hm : N * N < m) :
    m.divisors.card = 2 * (m.divisors.filter (fun u ↦ u ≤ N)).card +
      (m.divisors.filter (fun u ↦ N < u ∧ N < m / u)).card := by
  have hpoint : ∀ u ∈ m.divisors,
      (1 : ℕ) = (if u ≤ N then 1 else 0) +
        (if m / u ≤ N then 1 else 0) +
        (if N < u ∧ N < m / u then 1 else 0) := by
    intro u hu
    have hprod : u * (m / u) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)
    have hnot : ¬ (u ≤ N ∧ m / u ≤ N) := by
      rintro ⟨h₁, h₂⟩
      have hle : m ≤ N * N := by
        rw [← hprod]
        exact Nat.mul_le_mul h₁ h₂
      omega
    split_ifs <;> omega
  have hs := Finset.sum_congr rfl hpoint
  simp only [Finset.sum_add_distrib] at hs
  rw [Nat.sum_div_divisors m (fun u ↦ if u ≤ N then (1 : ℕ) else 0)] at hs
  simpa only [Finset.sum_const, Finset.sum_boole,
    smul_eq_mul, mul_one, two_mul, Nat.cast_id] using hs

/-- Exact termwise decomposition, once the polynomial exceeds the square. -/
theorem eventually_divisor_partition (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∀ᶠ n : ℕ in atTop,
      (f.eval (n : ℤ)).natAbs.divisors.card = 2 * smallAt f n + balancedAt f n := by
  filter_upwards [eventually_sq_lt_natAbs_eval f hd hpos] with n hn
  exact exact_balanced_partition _ n hn

theorem source_sum_exact (f : ℤ[X]) (x : ℝ) :
    Erdos975Sum f x = truncatedSum f ⌊x⌋₊ := by
  simp only [Erdos975Sum, truncatedSum, Nat.floor_int,
    ArithmeticFunction.sigma_zero_apply, ← Nat.range_succ_eq_Iic]

theorem truncation_eventually_same_summand (f : ℤ[X])
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∀ᶠ n : ℕ in atTop, (f.eval (n : ℤ)).toNat = (f.eval (n : ℤ)).natAbs := by
  filter_upwards [(positivity_iff_natural f).mp hpos] with n hn
  have hz : 0 ≤ f.eval (n : ℤ) := by omega
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg hz, Int.natAbs_of_nonneg hz]

-- An eventually zero sequence has eventually constant partial sums.
theorem eventually_equal_partial_sums (a b : ℕ → ℝ)
    (h : a =ᶠ[atTop] b) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.range (N + 1), a n) -
        (∑ n ∈ Finset.range (N + 1), b n) = K := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine ⟨∑ n ∈ Finset.range M, (a n - b n), ?_⟩
  filter_upwards [eventually_ge_atTop M] with N hN
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_range_add_sum_Ico (fun n ↦ a n - b n) (by omega : M ≤ N + 1)]
  have hz : ∑ n ∈ Finset.Ico M (N + 1), (a n - b n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact sub_eq_zero.mpr (hM n (Finset.mem_Ico.mp hn).1)
  rw [hz, add_zero]

/-- An explicit finite prefix contains the entire error in the absolute-value sum. -/
theorem divisorSum_fixed_prefix (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop,
      divisorSum f N - (2 * smallSum f N + balancedSum f N) = K := by
  have hev : (fun n : ℕ ↦ ((f.eval (n : ℤ)).natAbs.divisors.card : ℝ)) =ᶠ[atTop]
      (fun n ↦ 2 * (smallAt f n : ℝ) + (balancedAt f n : ℝ)) := by
    filter_upwards [eventually_divisor_partition f hd hpos] with n hn
    exact_mod_cast hn
  obtain ⟨K, hK⟩ := eventually_equal_partial_sums _ _ hev
  refine ⟨K, ?_⟩
  simpa only [divisorSum, smallSum, balancedSum, Finset.sum_add_distrib,
    ← Finset.mul_sum] using hK

/-- This incorporates BOTH exceptional small indices and the source's truncation
of negative polynomial values. No positivity at the initial indices is assumed. -/
theorem source_fixed_prefix (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop,
      truncatedSum f N - (2 * smallSum f N + balancedSum f N) = K := by
  have hev : (fun n : ℕ ↦ ((f.eval (n : ℤ)).toNat.divisors.card : ℝ)) =ᶠ[atTop]
      (fun n ↦ 2 * (smallAt f n : ℝ) + (balancedAt f n : ℝ)) := by
    filter_upwards [truncation_eventually_same_summand f hpos,
      eventually_divisor_partition f hd hpos] with n hn hp
    rw [hn]
    exact_mod_cast hp
  obtain ⟨K, hK⟩ := eventually_equal_partial_sums _ _ hev
  refine ⟨K, ?_⟩
  simpa only [truncatedSum, smallSum, balancedSum, Finset.sum_add_distrib,
    ← Finset.mul_sum] using hK

/-- The global identity for the literal real-variable source sum. -/
theorem source_eventual_sum_identity (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ K : ℝ, ∀ᶠ x : ℝ in atTop,
      Erdos975Sum f x = 2 * smallSum f ⌊x⌋₊ + balancedSum f ⌊x⌋₊ + K := by
  obtain ⟨K, hK⟩ := source_fixed_prefix f hd hpos
  refine ⟨K, ?_⟩
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually hK] with x hx
  rw [source_sum_exact]
  linarith

theorem denominator_positive : ∀ᶠ x : ℝ in atTop, 0 < x * log x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact mul_pos (lt_trans zero_lt_one hx) (Real.log_pos hx)

theorem denominator_diverges :
    Tendsto (fun x : ℝ ↦ x * log x) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop

theorem fixed_prefix_vanishes (K : ℝ) :
    Tendsto (fun x : ℝ ↦ K / (x * log x)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop denominator_diverges

theorem floored_denominator_ratio :
    Tendsto (fun x : ℝ ↦
      ((⌊x⌋₊ : ℝ) * log (⌊x⌋₊ : ℝ)) / (x * log x)) atTop (𝓝 1) := by
  have hf := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  have hm := hf.mul (hf.log tendsto_id)
  exact (Asymptotics.isEquivalent_iff_tendsto_one
    (denominator_positive.mono fun _ h ↦ ne_of_gt h)).mp hm

-- No regularity or monotonicity assumption on the summatory sequence is needed.
theorem real_limit_iff_natural_limit (A : ℕ → ℝ) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ A ⌊x⌋₊ / (x * log x)) atTop (𝓝 c) ↔
    Tendsto (fun n : ℕ ↦ A n / ((n : ℝ) * log (n : ℝ))) atTop (𝓝 c) := by
  constructor
  · intro h
    simpa only [Function.comp_def, Nat.floor_natCast] using
      h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  · intro h
    have h₁ := h.comp (tendsto_nat_floor_atTop (α := ℝ))
    have h₂ := h₁.mul floored_denominator_ratio
    simp only [mul_one] at h₂
    apply h₂.congr'
    have hn : ∀ᶠ x : ℝ in atTop,
        (⌊x⌋₊ : ℝ) * log (⌊x⌋₊ : ℝ) ≠ 0 :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (tendsto_nat_floor_atTop (α := ℝ))).eventually
          (denominator_positive.mono fun _ h ↦ ne_of_gt h)
    filter_upwards [hn] with x hx
    dsimp
    rw [← mul_div_assoc, div_mul_cancel₀ _ hx]

theorem balancedSum_nonneg (f : ℤ[X]) (N : ℕ) : 0 ≤ balancedSum f N := by
  exact Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)

theorem balancedSum_monotone (f : ℤ[X]) : Monotone (balancedSum f) := by
  intro M N hMN
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hMN 1))
    (fun _ _ _ ↦ Nat.cast_nonneg _)

/-- A fixed prefix disappears after normalization by `N log N`. -/
theorem source_error_tendsto_zero (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    Tendsto (fun N : ℕ ↦
      (truncatedSum f N - (2 * smallSum f N + balancedSum f N)) /
        ((N : ℝ) * log (N : ℝ))) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := source_fixed_prefix f hd hpos
  apply ((fixed_prefix_vanishes K).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [hK] with N hN
  dsimp
  rw [hN]

/-- This is the ONLY analytic premise needed for the limit equivalences below. -/
def SmallDivisorAsymptotic (f : ℤ[X]) (A : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ smallSum f N / ((N : ℝ) * log (N : ℝ))) atTop (𝓝 A)

/-- The small-factor contribution has limit `2*A`, including the finite prefix. -/
theorem source_minus_balanced_limit (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A : ℝ)
    (hsmall : SmallDivisorAsymptotic f A) :
    Tendsto (fun N : ℕ ↦ (truncatedSum f N - balancedSum f N) /
      ((N : ℝ) * log (N : ℝ))) atTop (𝓝 (2 * A)) := by
  have h := (hsmall.const_mul 2).add (source_error_tendsto_zero f hd hpos)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [] with N
  ring

/-- Exact equivalence for the literal real-variable source limit. There is no
assumption that either side converges, nor any assumed balanced asymptotic. -/
theorem source_limit_iff_balanced_shift (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A c : ℝ)
    (hsmall : SmallDivisorAsymptotic f A) :
    Tendsto (fun x : ℝ ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) ↔
      Tendsto (fun N : ℕ ↦ balancedSum f N / ((N : ℝ) * log (N : ℝ)))
        atTop (𝓝 (c - 2 * A)) := by
  simp only [source_sum_exact]
  rw [real_limit_iff_natural_limit]
  have hdelta := source_minus_balanced_limit f hd hpos A hsmall
  constructor
  · intro h
    simpa only [sub_div, sub_sub_cancel] using h.sub hdelta
  · intro h
    have hc : 2 * A + (c - 2 * A) = c := by ring
    simpa only [sub_div, sub_add_cancel, hc] using hdelta.add h

/-- The constants are related by `c = 2*A + r`, with the exact source sum. -/
theorem source_limit_iff_balanced (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A r : ℝ)
    (hsmall : SmallDivisorAsymptotic f A) :
    Tendsto (fun x : ℝ ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 (2 * A + r)) ↔
      Tendsto (fun N : ℕ ↦ balancedSum f N / ((N : ℝ) * log (N : ℝ)))
        atTop (𝓝 r) := by
  simpa only [add_sub_cancel_left] using
    source_limit_iff_balanced_shift f hd hpos A (2 * A + r) hsmall

/-- Nonnegativity of a finite balanced limit is automatic, not an extra input. -/
theorem balanced_limit_nonneg (f : ℤ[X]) (r : ℝ)
    (hr : Tendsto (fun N : ℕ ↦ balancedSum f N / ((N : ℝ) * log (N : ℝ)))
      atTop (𝓝 r)) : 0 ≤ r := by
  apply ge_of_tendsto hr
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    denominator_positive] with N hN
  exact div_nonneg (balancedSum_nonneg f N) hN.le

/-- For degree at least three, conditional ONLY on the positive small-divisor
asymptotic, the requested positive source limit exists iff a finite balanced
limit exists. Irreducibility is not needed for this reduction. -/
theorem exists_pos_source_limit_iff_exists_balanced_limit
    (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A : ℝ) (hA : 0 < A)
    (hsmall : SmallDivisorAsymptotic f A) :
    (∃ c : ℝ, 0 < c ∧
      Tendsto (fun x : ℝ ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)) ↔
    (∃ r : ℝ, Tendsto
      (fun N : ℕ ↦ balancedSum f N / ((N : ℝ) * log (N : ℝ))) atTop (𝓝 r)) := by
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨c - 2 * A, (source_limit_iff_balanced_shift f hd hpos A c hsmall).mp hc⟩
  · rintro ⟨r, hr⟩
    have hr0 := balanced_limit_nonneg f r hr
    exact ⟨2 * A + r, by linarith,
      (source_limit_iff_balanced f hd hpos A r hsmall).mpr hr⟩

/-- Equivalent formulation displaying the automatically nonnegative remainder. -/
theorem exists_pos_source_limit_iff_exists_nonneg_balanced_limit
    (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A : ℝ) (hA : 0 < A)
    (hsmall : SmallDivisorAsymptotic f A) :
    (∃ c : ℝ, 0 < c ∧
      Tendsto (fun x : ℝ ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)) ↔
    (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun N : ℕ ↦ balancedSum f N / ((N : ℝ) * log (N : ℝ))) atTop (𝓝 r)) := by
  rw [exists_pos_source_limit_iff_exists_balanced_limit f hd hpos A hA hsmall]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, balanced_limit_nonneg f r hr, hr⟩
  · rintro ⟨r, _, hr⟩
    exact ⟨r, hr⟩

/-- Any two limit witnesses necessarily obey the advertised constant formula. -/
theorem source_constant_eq (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A c r : ℝ)
    (hsmall : SmallDivisorAsymptotic f A)
    (hc : Tendsto (fun x : ℝ ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c))
    (hr : Tendsto (fun N : ℕ ↦ balancedSum f N / ((N : ℝ) * log (N : ℝ)))
      atTop (𝓝 r)) : c = 2 * A + r :=
  tendsto_nhds_unique hc ((source_limit_iff_balanced f hd hpos A r hsmall).mpr hr)

/- Optional monotone Riesz transfer. -/

namespace RieszTransfer

noncomputable def scaleIndex (a : ℝ) (N : ℕ) : ℕ := ⌊a * (N : ℝ)⌋₊

lemma scaleIndex_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (scaleIndex a) atTop atTop :=
  (tendsto_nat_floor_atTop (α := ℝ)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha)

lemma scaleIndex_ratio (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦ (scaleIndex a N : ℝ) / (N : ℝ)) atTop (𝓝 a) := by
  have h := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha)).mul_const a
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  dsimp [scaleIndex]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

lemma scaleIndex_log_ratio (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦ log (scaleIndex a N : ℝ) / log (N : ℝ)) atTop (𝓝 1) := by
  have h := (((scaleIndex_ratio a ha).log ha.ne').div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).add_const 1
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [(scaleIndex_tendsto a ha).eventually_gt_atTop 0,
    eventually_gt_atTop (1 : ℕ)] with N hidx hN
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hidx0 : (scaleIndex a N : ℝ) ≠ 0 := by exact_mod_cast hidx.ne'
  simp only [Function.comp_def, log_div hidx0 (zero_lt_one.trans hn).ne']
  field_simp [(log_pos hn).ne']
  ring

lemma quadratic_normalizer_scale (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦
      ((scaleIndex a N : ℝ)^2 * log (scaleIndex a N : ℝ)) /
        ((N : ℝ)^2 * log (N : ℝ))) atTop (𝓝 (a^2)) := by
  have h := ((scaleIndex_ratio a ha).pow 2).mul (scaleIndex_log_ratio a ha)
  simpa only [mul_one, div_pow, div_mul_div_comm] using h

lemma scaled_limit (T : ℕ → ℝ) (k a : ℝ) (ha : 0 < a)
    (hT : Tendsto (fun N : ℕ ↦ T N / ((N : ℝ)^2 * log (N : ℝ))) atTop (𝓝 k)) :
    Tendsto (fun N : ℕ ↦ T (scaleIndex a N) / ((N : ℝ)^2 * log (N : ℝ)))
      atTop (𝓝 (k * a^2)) := by
  have h := (hT.comp (scaleIndex_tendsto a ha)).mul (quadratic_normalizer_scale a ha)
  apply h.congr'
  filter_upwards [(scaleIndex_tendsto a ha).eventually_gt_atTop 1] with N hN
  have hn : (1 : ℝ) < scaleIndex a N := by exact_mod_cast hN
  have hne : (scaleIndex a N : ℝ)^2 * log (scaleIndex a N : ℝ) ≠ 0 :=
    ne_of_gt (mul_pos (sq_pos_of_pos (zero_lt_one.trans hn)) (log_pos hn))
  dsimp
  rw [← mul_div_assoc, div_mul_cancel₀ _ hne]

noncomputable def partialSum (S : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, S n

lemma partialSum_bounds (S : ℕ → ℝ) (hmono : Monotone S) (M N : ℕ) (hMN : M ≤ N) :
    ((N : ℝ) - M) * S M ≤ partialSum S N - partialSum S M ∧
      partialSum S N - partialSum S M ≤ ((N : ℝ) - M) * S N := by
  simp only [partialSum, ← Finset.sum_Ico_eq_sub _ hMN]
  constructor
  · have h : (∑ i ∈ Finset.Ico M N, S M) ≤ ∑ i ∈ Finset.Ico M N, S i := by
      apply Finset.sum_le_sum
      intro i hi
      exact hmono (Finset.mem_Ico.mp hi).1
    simpa only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hMN] using h
  · have h : (∑ i ∈ Finset.Ico M N, S i) ≤ ∑ i ∈ Finset.Ico M N, S N := by
      apply Finset.sum_le_sum
      intro i hi
      exact hmono (Finset.mem_Ico.mp hi).2.le
    simpa only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hMN] using h

noncomputable def upperSecant (T : ℕ → ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  (T (scaleIndex a N) / ((N : ℝ)^2 * log (N : ℝ)) -
    T N / ((N : ℝ)^2 * log (N : ℝ))) / ((scaleIndex a N : ℝ) / N - 1)

noncomputable def lowerSecant (T : ℕ → ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  (T N / ((N : ℝ)^2 * log (N : ℝ)) -
    T (scaleIndex a N) / ((N : ℝ)^2 * log (N : ℝ))) / (1 - (scaleIndex a N : ℝ) / N)

lemma upperSecant_limit (T : ℕ → ℝ) (k a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1)
    (hT : Tendsto (fun N : ℕ ↦ T N / ((N : ℝ)^2 * log (N : ℝ))) atTop (𝓝 k)) :
    Tendsto (upperSecant T a) atTop (𝓝 (k * (a + 1))) := by
  have h := ((scaled_limit T k a ha hT).sub hT).div
    ((scaleIndex_ratio a ha).sub_const 1) (sub_ne_zero.mpr ha1)
  have heq : (k * a^2 - k) / (a - 1) = k * (a + 1) := by
    field_simp
    ring
  rw [heq] at h
  exact h

lemma lowerSecant_limit (T : ℕ → ℝ) (k a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1)
    (hT : Tendsto (fun N : ℕ ↦ T N / ((N : ℝ)^2 * log (N : ℝ))) atTop (𝓝 k)) :
    Tendsto (lowerSecant T a) atTop (𝓝 (k * (1 + a))) := by
  have hden : Tendsto (fun N : ℕ ↦ 1 - (scaleIndex a N : ℝ) / N) atTop (𝓝 (1 - a)) :=
    tendsto_const_nhds.sub (scaleIndex_ratio a ha)
  have h := (hT.sub (scaled_limit T k a ha hT)).div hden (sub_ne_zero.mpr ha1.symm)
  have heq : (k - k * a^2) / (1 - a) = k * (1 + a) := by
    field_simp
    ring
  rw [heq] at h
  exact h

lemma upperSecant_bound (S : ℕ → ℝ) (hmono : Monotone S) (a : ℝ) (ha : 1 < a) :
    ∀ᶠ N : ℕ in atTop,
      S N / ((N : ℝ) * log (N : ℝ)) ≤ upperSecant (partialSum S) a N := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  filter_upwards [(scaleIndex_ratio a ha0).eventually (eventually_gt_nhds ha),
    eventually_gt_atTop (1 : ℕ)] with N hratio hN
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans hn
  have hlog := log_pos hn
  have hMN : N ≤ scaleIndex a N := by
    apply Nat.le_floor
    nlinarith
  have hbound := (partialSum_bounds S hmono N (scaleIndex a N) hMN).1
  rw [upperSecant, le_div_iff₀ (sub_pos.mpr hratio)]
  calc
    S N / ((N : ℝ) * log (N : ℝ)) * ((scaleIndex a N : ℝ) / N - 1) =
        (((scaleIndex a N : ℝ) - N) * S N) / ((N : ℝ)^2 * log (N : ℝ)) := by
      field_simp
    _ ≤ (partialSum S (scaleIndex a N) - partialSum S N) /
        ((N : ℝ)^2 * log (N : ℝ)) :=
      div_le_div_of_nonneg_right hbound (mul_nonneg (sq_nonneg _) hlog.le)
    _ = _ := sub_div _ _ _

lemma lowerSecant_bound (S : ℕ → ℝ) (hmono : Monotone S) (a : ℝ)
    (ha : 0 < a) (ha1 : a < 1) :
    ∀ᶠ N : ℕ in atTop,
      lowerSecant (partialSum S) a N ≤ S N / ((N : ℝ) * log (N : ℝ)) := by
  filter_upwards [(scaleIndex_ratio a ha).eventually (eventually_lt_nhds ha1),
    eventually_gt_atTop (1 : ℕ)] with N hratio hN
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans hn
  have hlog := log_pos hn
  have hMN : scaleIndex a N ≤ N := by
    have hle : (scaleIndex a N : ℝ) ≤ N := calc
      _ ≤ a * (N : ℝ) := Nat.floor_le (mul_nonneg ha.le hn0.le)
      _ ≤ N := by nlinarith
    exact_mod_cast hle
  have hbound := (partialSum_bounds S hmono (scaleIndex a N) N hMN).2
  rw [lowerSecant, div_le_iff₀ (sub_pos.mpr hratio)]
  calc
    partialSum S N / ((N : ℝ)^2 * log (N : ℝ)) -
        partialSum S (scaleIndex a N) / ((N : ℝ)^2 * log (N : ℝ)) =
      (partialSum S N - partialSum S (scaleIndex a N)) /
        ((N : ℝ)^2 * log (N : ℝ)) := (sub_div _ _ _).symm
    _ ≤ (((N : ℝ) - scaleIndex a N) * S N) / ((N : ℝ)^2 * log (N : ℝ)) :=
      div_le_div_of_nonneg_right hbound (mul_nonneg (sq_nonneg _) hlog.le)
    _ = S N / ((N : ℝ) * log (N : ℝ)) * (1 - (scaleIndex a N : ℝ) / N) := by
      field_simp

/-- The elementary monotone-density theorem for the `N^2 log N` normalization.
The secant bounds use `⌊a*N⌋`, first with `a < 1` and then with `a > 1`.
Letting `a` tend to one squeezes the normalized sequence to `2*k`. -/
theorem monotone_partialSum_limit (S : ℕ → ℝ) (hmono : Monotone S) (k : ℝ)
    (hT : Tendsto (fun N : ℕ ↦ partialSum S N / ((N : ℝ)^2 * log (N : ℝ)))
      atTop (𝓝 k)) :
    Tendsto (fun N : ℕ ↦ S N / ((N : ℝ) * log (N : ℝ))) atTop (𝓝 (2 * k)) := by
  refine tendsto_order.2 ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · have hcont : ContinuousAt (fun a : ℝ ↦ k * (1 + a)) 1 := by fun_prop
    have heq : k * (1 + (1 : ℝ)) = 2 * k := by ring
    have hnear : Tendsto (fun a : ℝ ↦ k * (1 + a)) (𝓝[<] 1) (𝓝 (2 * k)) := by
      simpa only [heq] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hgt : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a :=
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨a, hda, ha0, ha1⟩ :=
      ((hnear.eventually (eventually_gt_nhds hd)).and
        (hgt.and self_mem_nhdsWithin)).exists
    filter_upwards [(lowerSecant_limit (partialSum S) k a ha0 ha1.ne hT).eventually
      (eventually_gt_nhds hda), lowerSecant_bound S hmono a ha0 ha1] with N hN hbound
    exact hN.trans_le hbound
  · have hcont : ContinuousAt (fun a : ℝ ↦ k * (a + 1)) 1 := by fun_prop
    have heq : k * ((1 : ℝ) + 1) = 2 * k := by ring
    have hnear : Tendsto (fun a : ℝ ↦ k * (a + 1)) (𝓝[>] 1) (𝓝 (2 * k)) := by
      simpa only [heq] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨a, had, ha1⟩ :=
      ((hnear.eventually (eventually_lt_nhds hd)).and self_mem_nhdsWithin).exists
    filter_upwards [(upperSecant_limit (partialSum S) k a
      (zero_lt_one.trans ha1) ha1.ne' hT).eventually (eventually_lt_nhds had),
      upperSecant_bound S hmono a ha1] with N hN hbound
    exact hbound.trans_lt hN

end RieszTransfer

/-- First discrete Riesz mean of the nonnegative balanced counts. -/
noncomputable def balancedRiesz (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ((N : ℝ) - (n : ℝ)) * (balancedAt f n : ℝ)

lemma balancedRiesz_succ (f : ℤ[X]) (N : ℕ) :
    balancedRiesz f (N + 1) = balancedRiesz f N + balancedSum f N := by
  simp only [balancedRiesz, balancedSum]
  rw [Finset.sum_range_succ]
  simp only [sub_self, zero_mul, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  push_cast
  ring

/-- The Riesz mean is exactly the partial sum of the monotone summatory sequence. -/
theorem balancedRiesz_eq_partialSum (f : ℤ[X]) (N : ℕ) :
    balancedRiesz f N = RieszTransfer.partialSum (balancedSum f) N := by
  induction N with
  | zero => simp [balancedRiesz, RieszTransfer.partialSum]
  | succ N ih =>
    rw [balancedRiesz_succ, ih]
    exact (Finset.sum_range_succ (fun n ↦ balancedSum f n) N).symm

/-- A full monotone Riesz transfer. The balanced limit is `2*k`; no
irreducibility, degree bound, or polynomial positivity is needed for this step. -/
theorem balancedRiesz_to_balancedSum (f : ℤ[X]) (k : ℝ)
    (hR : Tendsto (fun N : ℕ ↦ balancedRiesz f N / ((N : ℝ)^2 * log (N : ℝ)))
      atTop (𝓝 k)) :
    Tendsto (fun N : ℕ ↦ balancedSum f N / ((N : ℝ) * log (N : ℝ)))
      atTop (𝓝 (2 * k)) := by
  apply RieszTransfer.monotone_partialSum_limit (balancedSum f) (balancedSum_monotone f) k
  simpa only [balancedRiesz_eq_partialSum] using hR

theorem balancedRiesz_limit_nonneg (f : ℤ[X]) (k : ℝ)
    (hR : Tendsto (fun N : ℕ ↦ balancedRiesz f N / ((N : ℝ)^2 * log (N : ℝ)))
      atTop (𝓝 k)) : 0 ≤ k := by
  have h := balanced_limit_nonneg f (2 * k) (balancedRiesz_to_balancedSum f k hR)
  linarith

/-- Optional sufficient analytic input: a finite Riesz limit, combined with the
small-divisor asymptotic, gives the source constant `2*A + 2*k > 0`.
The Riesz asymptotic itself is NOT asserted. -/
theorem source_limit_of_balancedRiesz (f : ℤ[X]) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A k : ℝ) (hA : 0 < A)
    (hsmall : SmallDivisorAsymptotic f A)
    (hR : Tendsto (fun N : ℕ ↦ balancedRiesz f N / ((N : ℝ)^2 * log (N : ℝ)))
      atTop (𝓝 k)) :
    0 < 2 * A + 2 * k ∧ Tendsto
      (fun x : ℝ ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 (2 * A + 2 * k)) := by
  have hk := balancedRiesz_limit_nonneg f k hR
  exact ⟨by linarith,
    (source_limit_iff_balanced f hd hpos A (2 * k) hsmall).mpr
      (balancedRiesz_to_balancedSum f k hR)⟩

end Balanced975Reduction
