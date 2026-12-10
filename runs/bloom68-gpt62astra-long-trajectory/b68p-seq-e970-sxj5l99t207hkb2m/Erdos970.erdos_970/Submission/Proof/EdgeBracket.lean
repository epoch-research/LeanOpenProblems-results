import Submission.Proof.EdgeBracketFinite
import Submission.Proof.EdgePrime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # High-seed comparison against an unsigned interval

Put `L = log T`, `ℓ = log L`. Sieve any subset of the primes through
`T^(1/(256*ℓ))`. With `t = ⌈50*ℓ⌉`, the adjacent degrees are `2*t, 2*t+1`.
Their moduli on the row are at most `d * √T`; it is the *extra factor*
`denom A` that must be at most `√T` in the row-data hypothesis.

`high_seed_compare` is uniform in both intervals, both coprime row divisors,
the prime subset, and the nonnegative weight. It is conditional on estimates
of unsieved simultaneous intersections, not on any sifted estimate.
-/

namespace Erdos970.Research.Brun.Edge
open Finset Filter Real
noncomputable section

/-- Real endpoint; the sieve set may omit the endpoint or any other prime. -/
def bracketCutoff (T : ℝ) : ℝ := T ^ (1 / (256 * log (log T)))

/-- Half the even stopping degree. The odd degree is one larger. -/
def bracketHalfDegree (T : ℝ) : ℕ := ⌈50 * log (log T)⌉₊

/-- A prefix consequence of `EdgePrime`, with coefficient two valid eventually.
The entire cost from the fixed lower cutoff `2` is an additive constant. -/
theorem eventually_prime_prefix_le : ∀ᶠ T : ℝ in atTop,
    (∑ p ∈ Nat.primesLE ⌊T⌋₊, (p : ℝ)⁻¹) ≤ 2 * log (log T) := by
  let B := (∑ p ∈ Nat.primesLE ⌊(2 : ℝ)⌋₊, (p : ℝ)⁻¹) + primeReciprocalConst / log 2 - log (log 2)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop B] with T hT hB
  have hsub := Nat.primesLE_mono (Nat.floor_mono hT)
  have h := (abs_le.mp (prime_reciprocal_interval_bound le_rfl hT)).2
  rw [sum_sdiff_eq_sub hsub, log_div (log_pos (one_lt_two.trans_le hT)).ne' (log_pos one_lt_two).ne'] at h
  change B ≤ log (log T) at hB
  dsimp only [B] at hB
  linarith only [h, hB]

private theorem odd_degree_bounds {T : ℝ} (hℓ : 1 ≤ log (log T)) :
    100 * log (log T) ≤ ((2 * bracketHalfDegree T + 1 : ℕ) : ℝ) ∧
    ((2 * bracketHalfDegree T + 1 : ℕ) : ℝ) ≤ 128 * log (log T) := by
  have h₁ := Nat.le_ceil (50 * log (log T))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ 50 * log (log T) by linarith only [hℓ])
  unfold bracketHalfDegree
  push_cast
  constructor <;> linarith only [h₁, h₂, hℓ]

/-- Every simultaneous divisor needed in either bracket is within the range
of the unsieved input, including when the prime cut is inclusive. -/
theorem high_seed_denom_le {T : ℝ} (hT : 1 ≤ T) (hℓ : 1 ≤ log (log T)) {s A : Finset ℕ}
    (hs : s ⊆ Nat.primesLE ⌊bracketCutoff T⌋₊) (hA : A ∈ cut s (2 * bracketHalfDegree T + 1)) :
    (denom A : ℝ) ≤ sqrt T := by
  let V := 256 * log (log T)
  have hV : 0 < V := by dsimp [V]; linarith only [hℓ]
  have hT₀ := zero_le_one.trans hT
  have hy : 0 ≤ bracketCutoff T := rpow_nonneg hT₀ _
  obtain ⟨hAs, hk⟩ := mem_degreeCut.mp hA
  have hcard := (Nat.cast_le (α := ℝ).mpr hk).trans (odd_degree_bounds hℓ).2
  have hz : denom A ≤ ⌊bracketCutoff T⌋₊ ^ A.card := prod_le_pow_card A id _ fun p hp =>
    (Nat.mem_primesLE.mp (hs (hAs hp))).1
  calc
    _ ≤ (⌊bracketCutoff T⌋₊ : ℝ) ^ A.card := by exact_mod_cast hz
    _ ≤ (bracketCutoff T) ^ A.card := pow_le_pow_left₀ (by positivity) (Nat.floor_le hy) _
    _ = T ^ (1 / V * (A.card : ℝ)) := by rw [rpow_mul hT₀, rpow_natCast]; rfl
    _ ≤ T ^ (1 / (2 : ℝ)) := by
      apply rpow_le_rpow_of_exponent_le hT
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hV]
      dsimp only [V]
      linarith only [hcard]
    _ = sqrt T := (sqrt_eq_rpow T).symm

/-- One term of the exponential series at `2*S` bounds `S^n/n!` with the
additional factor `2^(-n)`. No infinite Euler-product error is estimated. -/
private theorem factorial_saving {S ℓ : ℝ} (hS : 0 ≤ S) (hmass : S ≤ 2*ℓ) {n : ℕ}
    (hn : 100*ℓ ≤ n) : S ^ n / n.factorial ≤ exp (-(6*ℓ)) := by
  have hlog : 1 / 2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnlog := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)
  calc
    _ = ((2*S) ^ n / n.factorial) / (2 : ℝ)^n := by rw [mul_pow]; field_simp
    _ ≤ exp (2*S) / (2 : ℝ)^n := div_le_div_of_nonneg_right
      (pow_div_factorial_le_exp _ (by positivity) n) (by positivity)
    _ = exp (2*S - n*log 2) := by rw [exp_sub, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := exp_le_exp.mpr (by linarith only [hS, hmass, hn, hnlog])

private theorem high_seed_last_level {T : ℝ} (hT : 1 < T) (hℓ : 1 ≤ log (log T))
    (hpref : (∑ p ∈ Nat.primesLE ⌊T⌋₊, (p : ℝ)⁻¹) ≤ 2 * log (log T))
    {s : Finset ℕ} (hs : s ⊆ Nat.primesLE ⌊bracketCutoff T⌋₊) :
    (∑ p ∈ s, (p : ℝ)⁻¹) ^ (2 * bracketHalfDegree T + 1) / (2 * bracketHalfDegree T + 1).factorial ≤
      1 / log T ^ 6 := by
  have hV : 0 < 256 * log (log T) := by linarith only [hℓ]
  have hy : bracketCutoff T ≤ T := rpow_le_self_of_one_le hT.le <|
    (div_le_iff₀ hV).mpr (by linarith only [hℓ])
  have hsub := hs.trans (Nat.primesLE_mono (Nat.floor_mono hy))
  have hm := (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹) hsub
    fun _ _ _ => by positivity).trans hpref
  refine (factorial_saving (sum_nonneg fun _ _ => by positivity) hm (odd_degree_bounds hℓ).1).trans_eq ?_
  have hlog : log (log T ^ 6) = 6 * log (log T) := by norm_num [log_pow]
  rw [exp_neg, ← hlog, exp_log (pow_pos (log_pos hT) _), one_div]

/-- Eventually a unit boundary cost per retained modulus can be absorbed into
the logarithmic saving even when the weighted row has `u = 0`. -/
private theorem eventually_sqrt_le_saving : ∀ᶠ T : ℝ in atTop, sqrt T ≤ T / log T ^ 6 := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 6 (s := 1/2) (by norm_num)).bound one_pos,
    eventually_gt_atTop (1 : ℝ)] with T h hT
  have hT₀ := (zero_lt_one.trans hT).le
  have hL := log_pos hT
  have hpow : log T ^ 6 ≤ sqrt T := by
    simpa only [rpow_ofNat, ← sqrt_eq_rpow, norm_of_nonneg (pow_nonneg hL.le _),
      norm_of_nonneg (sqrt_nonneg _), one_mul] using h
  exact (le_div_iff₀ (pow_pos hL _)).mpr ((mul_le_mul_of_nonneg_left hpow (sqrt_nonneg T)).trans_eq
    (mul_self_sqrt hT₀))

/-- **High-seed comparison (`K=6`).** For all sufficiently large real row lengths
`T = m/d`, a weighted interval satisfying the unsieved estimates on *each*
`d' * denom A` with `A ⊆ s`, `denom A ≤ √T` has sifted mass close to the
unit row. In particular one may take `d'=d`, or put the model on a separate
interval with `d'=1`. The threshold precedes all choices of intervals, weights,
errors and primes. No matching of sifted supports or phases is assumed. -/
theorem high_seed_compare : ∀ᶠ T : ℝ in atTop,
    ∀ {s : Finset ℕ}, s ⊆ Nat.primesLE ⌊bracketCutoff T⌋₊ →
    ∀ {d' d : ℕ}, 0 < d' → (∀ p ∈ s, d'.Coprime p) → 0 < d → (∀ p ∈ s, d.Coprime p) →
    ∀ {a' : ℤ} {m' : ℕ} {w : ℤ → ℝ}, (∀ x ∈ Ico a' (a'+m'), 0 ≤ w x) →
    ∀ (a : ℤ) (m : ℕ), (m : ℝ) / d = T → ∀ {E u : ℝ}, 0 ≤ E → 0 ≤ u →
    (∀ A ⊆ s, (denom A : ℝ) ≤ sqrt T →
      |livMass w ∅ (d' * denom A) a' m' - T / denom A| ≤ E * T / denom A + u) →
    |livMass w s d' a' m' - (liv s d a m).card| ≤
      2 * (T / log T ^ 6) + E * T * (1 + log T) + u * sqrt T := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    eventually_prime_prefix_le, eventually_sqrt_le_saving] with T hT hℓ hpref hb
  intro s hs d' d hd' hc' hd hc a' m' w hw a m hlen E u hE hu hrow
  have hT₀ := (zero_lt_one.trans hT).le
  let t := bracketHalfDegree T
  have hden (A : Finset ℕ) (hA : A ∈ cut s (2*t+1)) := high_seed_denom_le hT.le hℓ hs hA
  have h := weighted_unit_degree_bound (fun p hp => (Nat.mem_primesLE.mp (hs hp)).2)
    hd' hc' hd hc t hw a m hlen hE hu (fun A hA => Nat.le_floor (hden A hA))
    (fun A hA => hrow A (mem_degreeCut.mp hA).1 (hden A hA))
  have hH : (harmonic ⌊sqrt T⌋₊ : ℝ) ≤ 1 + log T :=
    (harmonic_floor_le_one_add_log _ (one_le_sqrt.mpr hT.le)).trans (add_le_add_right
      (log_le_log (sqrt_pos.mpr (zero_lt_one.trans hT)) (sqrt_le_self_iff.mpr (Or.inr hT.le))) _)
  calc
    _ ≤ _ := h
    _ ≤ T * (1 / log T ^ 6) + E * T * (1 + log T) + (u+1) * sqrt T :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (high_seed_last_level hT hℓ hpref hs) hT₀)
        (mul_le_mul_of_nonneg_left hH (mul_nonneg hE hT₀)))
        (mul_le_mul_of_nonneg_left (Nat.floor_le (sqrt_nonneg _)) (by positivity))
    _ ≤ _ := by rw [mul_one_div, add_mul, one_mul]; linarith only [hb]

end
end Erdos970.Research.Brun.Edge
