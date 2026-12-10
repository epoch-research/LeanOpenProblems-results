import Submission.DenseAlphabet
import Submission.RoughPredecessor

/-!
# A necessary smooth-predecessor prime supply

The counting limit would force exponent-one counts, at arbitrarily large
heights, of primes whose predecessors have arbitrarily small relative prime
factors. This implication uses only the proved exact-fibre, Rankin, and rough
factor estimates. Its hypothesis is not asserted, and the conclusion is not
proved unconditionally.
-/

namespace CarmichaelSmoothNecessity

open Filter CarmichaelPrimeAlphabet CarmichaelRoughPredecessor
open scoped BigOperators Topology

/-- Primes below the inclusive real cutoff whose predecessor prime factors
are bounded relative to the prime itself. -/
noncomputable def shiftedSmoothPrimes (w ε : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊w⌋₊ + 1)).filter (fun p => p.Prime ∧
    ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (p : ℝ) ^ ε)

@[simp] theorem mem_shiftedSmoothPrimes {p : ℕ} {w ε : ℝ} (hw : 0 ≤ w) :
    p ∈ shiftedSmoothPrimes w ε ↔ p.Prime ∧ (p : ℝ) ≤ w ∧
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (p : ℝ) ^ ε := by
  classical
  simp [shiftedSmoothPrimes, Nat.le_floor_iff hw, and_left_comm]

/-- The eligible smooth primes are actual primes in the unrestricted count. -/
theorem smoothPrimesAbove_subset {M : ℕ} {w a ε : ℝ} (hw : 0 ≤ w) :
    smoothPrimesAbove M w a ε ⊆ shiftedSmoothPrimes w ε := by
  intro p hp
  obtain ⟨hpE, _, hpw, hps⟩ := mem_smoothPrimesAbove.mp hp
  exact (mem_shiftedSmoothPrimes hw).mpr ⟨prime_of_mem_E hpE, hpw, hps⟩

/-- Necessary prime supply with all quantifiers explicit. The height is
arbitrarily large, not asserted to range over every sufficiently large real.
The smoothness bound is intrinsic, `q ≤ p^ε`, rather than `q ≤ w^ε`. -/
theorem smooth_prime_counts_of_count_limit
    (hlimit : Tendsto (fun x : ℝ =>
      Real.log (CarmichaelCounting.count x) / Real.log x) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ W : ℝ,
      ∃ w : ℝ, W ≤ w ∧ 1 ≤ w ∧
        w ^ (1 - δ) ≤ ((shiftedSmoothPrimes w ε).card : ℝ) := by
  intro ε hε δ hδ W
  let θ : ℝ := min (ε / 2) 1
  let η : ℝ := min (θ / 8) (δ / 4)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθ1 : θ ≤ 1 := min_le_right _ _
  have hθε : θ ≤ ε / 2 := min_le_left _ _
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηθ : η ≤ θ / 8 := min_le_left _ _
  have hηδ : η ≤ δ / 4 := min_le_right _ _
  have hηhalf : η < (1 / 2 : ℝ) := by linarith
  have hη1 : η < 1 := by linarith
  have hsep : 2 * η < θ := by linarith
  have hscale : θ / (1 - 2 * η) ≤ ε := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - 2 * η)).mpr
    have hc : (1 / 2 : ℝ) ≤ 1 - 2 * η := by linarith
    have hm := mul_le_mul_of_nonneg_left hc hε.le
    nlinarith
  have hK : 0 < 2 / θ := div_pos (by norm_num) hθ
  have hKη : (2 / θ) * (η / 2) < 1 := by
    calc
      (2 / θ) * (η / 2) = η / θ := by ring
      _ < 1 := (div_lt_one hθ).mpr (by linarith)
  have hd := CarmichaelDenseAlphabet.eventually_dense_of_count_limit
    hη hη1 hK hKη hlimit
  have he := eventually_dense_smooth_extraction hη hηhalf hsep hscale
  have hheight : Tendsto (fun x : ℝ => (Real.log x) ^ (2 / θ)) atTop atTop :=
    (tendsto_rpow_atTop hK).comp Real.tendsto_log_atTop
  obtain ⟨x, hdx, hex, hlarge⟩ :=
    (hd.and (he.and (hheight.eventually_ge_atTop (max W 1)))).exists
  obtain ⟨M, hM, hMx, w, hw, hdense⟩ := hdx
  have hw1 : 1 ≤ w := (le_max_right W 1).trans (hlarge.trans hw)
  have hsub : (E M).filter (fun p : ℕ =>
      (Real.log x) ^ (2 / θ) < (p : ℝ) ∧ (p : ℝ) ≤ w) ⊆ boundedPrimes M w := by
    intro p hp
    obtain ⟨hpE, _, hpw⟩ := Finset.mem_filter.mp hp
    exact mem_boundedPrimes.mpr ⟨hpE, hpw⟩
  have hdense' : w ^ (1 - η) < ((boundedPrimes M w).card : ℝ) :=
    hdense.trans_le (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hsmooth := hex M hM hMx w hw hdense'
  refine ⟨w, (le_max_left W 1).trans (hlarge.trans hw), hw1, ?_⟩
  calc
    w ^ (1 - δ) ≤ w ^ (1 - 2 * η) :=
      Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
    _ ≤ ((smoothPrimesAbove M w (1 - 2 * η) ε).card : ℝ) := hsmooth.le
    _ ≤ ((shiftedSmoothPrimes w ε).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (smoothPrimesAbove_subset (zero_le_one.trans hw1)))

/-- An eventual fixed-power deficit for these shifted primes would disprove
the counting limit. The deficit is an explicit, unproved hypothesis. -/
theorem not_count_limit_of_eventually_sparse_shifted_primes {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hsparse : ∀ᶠ w : ℝ in atTop,
      ((shiftedSmoothPrimes w ε).card : ℝ) < w ^ (1 - δ)) :
    ¬ Tendsto (fun x : ℝ =>
      Real.log (CarmichaelCounting.count x) / Real.log x) atTop (𝓝 1) := by
  intro hlimit
  obtain ⟨W, hW⟩ := eventually_atTop.mp hsparse
  obtain ⟨w, hw, _, hcount⟩ := smooth_prime_counts_of_count_limit hlimit ε hε δ hδ W
  exact (not_lt_of_ge hcount) (hW w hw)

end CarmichaelSmoothNecessity
