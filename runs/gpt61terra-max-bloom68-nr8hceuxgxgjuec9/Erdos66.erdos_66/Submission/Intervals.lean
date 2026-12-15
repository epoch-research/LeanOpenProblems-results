import Submission.Necessary

/-!
# Intervals and the representation function

These are conditional, elementary consequences of the definition of the
ordered representation function; no existence statement is assumed.
-/

namespace Erdos66

open Filter AdditiveCombinatorics
open scoped Topology

/-- An interval of length `k` in `A` gives `k` distinct ordered
representations of its midpoint sum.  This includes the empty interval. -/
theorem interval_sumRep_lower (A : Set ℕ) (m k : ℕ)
    (hA : Set.Ico m (m + k) ⊆ A) :
    k ≤ sumRep A (2 * m + k - 1) := by
  classical
  -- Pair each offset with its reflection across the interval.
  have hcard : (Finset.range k).card ≤
      ((Finset.HasAntidiagonal.antidiagonal (2 * m + k - 1)).filter
        (fun p : ℕ × ℕ ↦ p.1 ∈ A ∧ p.2 ∈ A)).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ ↦ (m + i, m + (k - 1 - i)))
    · intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, ?_, ?_⟩
      · omega
      · apply hA
        simp only [Set.mem_Ico]
        omega
      · apply hA
        simp only [Set.mem_Ico]
        omega
    · intro i _ j _ hij
      have hfst : m + i = m + j := congrArg Prod.fst hij
      exact Nat.add_left_cancel hfst
  rw [sumRep_def]
  simpa only [Finset.card_range] using hcard

/-- If `A` is contained in an interval of length `k`, then no number has more
than `k` ordered representations. -/
theorem sumRep_le_of_subset_interval (A : Set ℕ) (n m k : ℕ)
    (hA : A ⊆ Set.Ico m (m + k)) : sumRep A n ≤ k := by
  classical
  rw [sumRep_def]
  have hcard : ((Finset.HasAntidiagonal.antidiagonal n).filter
        (fun p : ℕ × ℕ ↦ p.1 ∈ A ∧ p.2 ∈ A)).card ≤
      (Finset.Ico m (m + k)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter,
        Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hpfirst := hA hp.2.1
      simpa only [Finset.mem_coe, Finset.mem_Ico, Set.mem_Ico] using hpfirst
    · intro ⟨a, b⟩ hp ⟨x, y⟩ hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter,
        Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
      apply Prod.ext hpq
      omega
  simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using hcard

/-- The lower bound is sharp: for an interval itself, the midpoint sum has
exactly one representation for each of the `k` possible first elements. -/
theorem interval_sumRep_eq (m k : ℕ) :
    sumRep (Set.Ico m (m + k)) (2 * m + k - 1) = k := by
  apply le_antisymm
  · exact sumRep_le_of_subset_interval _ _ m k Set.Subset.rfl
  · exact interval_sumRep_lower _ m k Set.Subset.rfl

/-- Any eventual pointwise upper bound on `sumRep` uniformly bounds the length
of every interval starting sufficiently far out.  The bound is evaluated at
the midpoint sum. -/
theorem interval_bound_of_eventual_sumRep_upper (A : Set ℕ) (U : ℕ → ℝ)
    (hU : ∀ᶠ n : ℕ in atTop, (sumRep A n : ℝ) ≤ U n) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, Set.Ico m (m + k) ⊆ A →
      (k : ℝ) ≤ U (2 * m + k - 1) := by
  obtain ⟨N, hN⟩ := hU.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N] with m hm k hA
  have hn : N ≤ 2 * m + k - 1 := by omega
  have hlower : (k : ℝ) ≤ (sumRep A (2 * m + k - 1) : ℝ) := by
    exact_mod_cast interval_sumRep_lower A m k hA
  exact hlower.trans (hN _ hn)

/-- For every coefficient `C` strictly above the limit, interval lengths are
uniformly bounded by `C` times the logarithm of the midpoint sum. -/
theorem interval_bound_of_sumRep_limit (A : Set ℕ) (c C : ℝ)
    (hC : c < C)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, Set.Ico m (m + k) ⊆ A →
      (k : ℝ) ≤ C * Real.log ((2 * m + k - 1 : ℕ) : ℝ) := by
  apply interval_bound_of_eventual_sumRep_upper A (fun n ↦ C * Real.log n)
  filter_upwards [h.eventually (Iio_mem_nhds hC), eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  exact (div_le_iff₀ hlog).mp hn.le

/-- The same bound with the simpler, one-larger logarithm argument. -/
theorem interval_bound_of_sumRep_limit_succ (A : Set ℕ) (c C : ℝ)
    (hC : c < C)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, Set.Ico m (m + k) ⊆ A →
      (k : ℝ) ≤ C * Real.log ((2 * m + k : ℕ) : ℝ) := by
  have hC0 : 0 ≤ C := (sumRep_limit_nonneg A c h).trans hC.le
  filter_upwards [interval_bound_of_sumRep_limit A c C hC h,
    eventually_ge_atTop (1 : ℕ)] with m hm hm1 k hA
  have hpos : (0 : ℝ) < ((2 * m + k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * m + k - 1 by omega)
  have hle : ((2 * m + k - 1 : ℕ) : ℝ) ≤ ((2 * m + k : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * m + k - 1 ≤ 2 * m + k by omega)
  exact (hm k hA).trans (mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) hC0)

/-- A nonzero logarithmic limit gives the explicit constant `2 * c`.  The
threshold is uniform in the interval length `k`. -/
theorem interval_bound_of_nonzero_sumRep_limit (A : Set ℕ) (c : ℝ)
    (hc : c ≠ 0)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, Set.Ico m (m + k) ⊆ A →
      (k : ℝ) ≤ (2 * c) * Real.log ((2 * m + k : ℕ) : ℝ) := by
  apply interval_bound_of_sumRep_limit_succ A c (2 * c) ?_ h
  have hcpos := sumRep_limit_pos A c hc h
  linarith

/-- The assumed logarithmic asymptotic also implies that the representation
function is sublinear. -/
theorem sumRep_over_nat_tendsto_zero (A : Set ℕ) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hlogdiv : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using ht
  have hmul := h.mul hlogdiv
  have heq : ∀ᶠ n : ℕ in atTop,
      ((sumRep A n : ℝ) / Real.log n) * (Real.log n / (n : ℝ)) =
        (sumRep A n : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hlogne : Real.log n ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hn))
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  simpa only [mul_zero] using hmul.congr' heq

/-- Every interval starting sufficiently far out has length at most its start.
The threshold works for all interval lengths simultaneously. -/
theorem interval_length_eventually_le_start (A : Set ℕ) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, Set.Ico m (m + k) ⊆ A → k ≤ m := by
  -- A sublinear upper bound at the midpoint rules out intervals longer than m.
  have hlin : ∀ᶠ n : ℕ in atTop, (sumRep A n : ℝ) ≤ (n : ℝ) / 4 := by
    filter_upwards [(sumRep_over_nat_tendsto_zero A c h).eventually
      (Iio_mem_nhds (show (0 : ℝ) < (1 : ℝ) / 4 by norm_num)),
      eventually_ge_atTop (1 : ℕ)] with n hbound hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpoint := (div_le_iff₀ hnpos).mp hbound.le
    linarith
  filter_upwards [interval_bound_of_eventual_sumRep_upper A (fun n ↦ (n : ℝ) / 4) hlin]
    with m hm k hA
  have hrep := hm k hA
  have hncast : ((2 * m + k - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) + (k : ℝ) := by
    exact_mod_cast (show 2 * m + k - 1 ≤ 2 * m + k by omega)
  have hmreal : (k : ℝ) ≤ (m : ℝ) := by linarith
  exact_mod_cast hmreal

/-- Uniformly for all intervals starting at sufficiently large `m`, the length
is at most `C * log m`, for any `C` strictly greater than the limit `c`.
Unlike the midpoint estimate, the logarithm does not depend on `k`. -/
theorem interval_length_eventually_le_log_start (A : Set ℕ) (c C : ℝ)
    (hC : c < C)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, Set.Ico m (m + k) ⊆ A →
      (k : ℝ) ≤ C * Real.log (m : ℝ) := by
  -- Use a coefficient between c and C, then absorb the additive log 3.
  have hc0 := sumRep_limit_nonneg A c h
  let D : ℝ := (c + C) / 2
  have hcD : c < D := by dsimp [D]; linarith
  have hDpos : 0 < D := by dsimp [D]; linarith
  have hgap : 0 < C - D := by dsimp [D]; linarith
  have hloggrow : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ m : ℕ in atTop, D * Real.log 3 ≤ (C - D) * Real.log m := by
    filter_upwards [hloggrow.eventually_ge_atTop ((D * Real.log 3) / (C - D))] with m hm
    have ht := (div_le_iff₀ hgap).mp hm
    nlinarith
  filter_upwards [interval_bound_of_sumRep_limit_succ A c D hcD h,
    interval_length_eventually_le_start A c h, hevent,
    eventually_ge_atTop (1 : ℕ)] with m hmid hsmall hlarge hmpos k hA
  have hk : k ≤ m := hsmall k hA
  have hpos : (0 : ℝ) < ((2 * m + k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * m + k by omega)
  have hle : ((2 * m + k : ℕ) : ℝ) ≤ ((3 * m : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * m + k ≤ 3 * m by omega)
  have hlogle := Real.log_le_log hpos hle
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hlog3m : Real.log ((3 * m : ℕ) : ℝ) = Real.log 3 + Real.log (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hmne]
  calc
    (k : ℝ) ≤ D * Real.log ((2 * m + k : ℕ) : ℝ) := hmid k hA
    _ ≤ D * Real.log ((3 * m : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hlogle hDpos.le
    _ = D * Real.log 3 + D * Real.log (m : ℝ) := by rw [hlog3m, mul_add]
    _ ≤ C * Real.log (m : ℝ) := by nlinarith [hlarge]

/-- In particular, a nonzero limit gives the explicit bound `2 * c * log m`. -/
theorem interval_length_eventually_le_two_mul_log_start (A : Set ℕ) (c : ℝ)
    (hc : c ≠ 0)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, Set.Ico m (m + k) ⊆ A →
      (k : ℝ) ≤ (2 * c) * Real.log (m : ℝ) := by
  apply interval_length_eventually_le_log_start A c (2 * c) ?_ h
  have hcpos := sumRep_limit_pos A c hc h
  linarith

end Erdos66
