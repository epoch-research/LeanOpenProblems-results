import Submission.ErdosUpperBound
import Submission.BalancedCriterion

/-!
# Boundedness and positive subsequential limits

The all-degree upper bound and the positive small-divisor mean imply a positive
subsequential limit for every admissible polynomial. This is deliberately a
subsequence theorem: uniqueness of the limiting value, and hence convergence
of the full sequence in degree at least three, is not asserted.
-/

open Filter Finset Real
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975.BoundedLimits

open DivisorReduction

/-- Include the input zero exactly, at any real endpoint. -/
theorem divisorSum_eq_tauSum_floor (v : ℕ → ℕ) (x : ℝ) :
    LinearCase.divisorSum v x = tauSum v ⌊x⌋₊ + (σ 0 (v 0) : ℝ) := by
  simpa only [LinearCase.divisorSum, Nat.floor_natCast] using
    BalancedCriterion.divisorSum_nat v ⌊x⌋₊

/-- The actual normalized real-endpoint sum is eventually bounded above.
No eventual-positivity hypothesis is needed for this upper bound. -/
theorem polynomialSum_eventually_bounded (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ x : ℝ in atTop,
      LinearCase.polynomialSum f x / (x * Real.log x) ≤ U := by
  obtain ⟨U, hU, hbound⟩ := DivisorSieve.erdos_upper_bound_toNat f hf hdeg
  let v : ℕ → ℕ := fun n => (f.eval (n : ℤ)).toNat
  have hden : Tendsto (fun x : ℝ => x * Real.log x) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hz : Tendsto (fun x : ℝ => (σ 0 (v 0) : ℝ) / (x * Real.log x))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  refine ⟨U + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hz.eventually_le_const (show (0 : ℝ) < 1 by norm_num)]
    with x hx hz
  have hx0 : 0 ≤ x := by linarith
  have hN : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hN0 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hN
  have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hdenpos : 0 < x * Real.log x := mul_pos (by linarith) hxlog
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hN0 hNx
  have ht : tauSum v ⌊x⌋₊ / (x * Real.log x) ≤ U := by
    apply (div_le_iff₀ hdenpos).mpr
    calc
      tauSum v ⌊x⌋₊ ≤ U * (⌊x⌋₊ : ℝ) * Real.log ⌊x⌋₊ := hbound _ hN
      _ ≤ U * x * Real.log x := by gcongr
      _ = U * (x * Real.log x) := by ring
  change LinearCase.divisorSum v x / (x * Real.log x) ≤ U + 1
  rw [divisorSum_eq_tauSum_floor, add_div]
  linarith

/-- A positive small-divisor density supplies a uniform positive lower bound
at all sufficiently large integer endpoints. -/
theorem polynomialSum_eventually_pos_lower (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ N : ℕ in atTop,
      l ≤ LinearCase.polynomialSum f (N : ℝ) / ((N : ℝ) * Real.log N) := by
  obtain ⟨κ, hκ, hmean⟩ :=
    PolynomialRootMean.exists_pos_rootMean_of_irreducible f hf hdeg
  have hpos' : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ) := by
    filter_upwards [hpos.natCast_atTop] with n hn
    omega
  have hs := RootMean.smallSum_tendsto_of_rootMean f κ hpos' hmean
  refine ⟨κ / 2, by positivity, ?_⟩
  have hl : ∀ᶠ N : ℕ in atTop,
      κ / 2 ≤ smallSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log N) := hs.eventually_const_le (by linarith)
  filter_upwards [hl, eventually_ge_atTop (2 : ℕ)] with N hsmall hN
  have hden : 0 ≤ (N : ℝ) * Real.log N :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  apply hsmall.trans
  apply div_le_div_of_nonneg_right _ hden
  let v : ℕ → ℕ := fun n => (f.eval (n : ℤ)).toNat
  change smallSum v N ≤ LinearCase.divisorSum v (N : ℝ)
  rw [BalancedCriterion.divisorSum_nat]
  have ht : smallSum v N ≤ tauSum v N := by
    unfold smallSum tauSum
    apply sum_le_sum
    intro n hn
    rw [ArithmeticFunction.sigma_zero_apply]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun d => d ≤ N) (v n).divisors)
  exact ht.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- Every admissible polynomial has a positive finite subsequential limit.
This does not claim that all subsequences have the same limit. -/
theorem polynomialSum_exists_positive_subsequence (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : 0 < f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c : ℝ, 0 < c ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => LinearCase.polynomialSum f (φ n : ℝ) /
        ((φ n : ℝ) * Real.log (φ n))) atTop (𝓝 c) := by
  obtain ⟨U, _, hU⟩ := polynomialSum_eventually_bounded f hf hdeg
  obtain ⟨l, hl, hlow⟩ := polynomialSum_eventually_pos_lower f hf hdeg hpos
  have hu : ∀ᶠ N : ℕ in atTop,
      LinearCase.polynomialSum f (N : ℝ) / ((N : ℝ) * Real.log N) ≤ U :=
    hU.natCast_atTop
  have hmem : ∀ᶠ N : ℕ in atTop,
      LinearCase.polynomialSum f (N : ℝ) / ((N : ℝ) * Real.log N) ∈ Set.Icc l U := by
    filter_upwards [hlow, hu] with N h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨c, hc, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' hmem.frequently
  exact ⟨c, hl.trans_le hc.1, φ, hφ, hlim⟩

end Erdos975.BoundedLimits
