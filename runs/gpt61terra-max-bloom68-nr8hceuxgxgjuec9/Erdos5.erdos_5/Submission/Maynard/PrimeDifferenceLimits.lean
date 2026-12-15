import Submission.Maynard.SmoothDilates
import Submission.Maynard.MovingGaps
import Submission.GPY.SmallGaps

/-!
# Logarithmic limits of differences of two primes

This module concerns differences between arbitrary distinct primes, not
necessarily consecutive ones.  A concrete power-of-two-dilated moving tuple
satisfies the verified Maynard detector; along doubly exponential scales its
coordinate ratios are exactly a uniform real grid.  A finite pigeonhole
argument therefore places one grid difference in the closed set of limits of
normalized differences of two primes.
-/

open Filter Finset Set Real
open scoped Topology

namespace Maynard.PrimeDifferenceLimits

open Maynard.SmoothDilates Maynard.MovingGaps

/-- A doubly exponential sequence on which the power-of-two dilate has an
exact logarithmic-scale expression. -/
def tower (j : ℕ) : ℕ := 2 ^ (2 ^ j)

/-- Real mesh of the dilated tuple on the doubly exponential scales. -/
noncomputable def gridStep (b : ℕ) : ℝ := 1 / ((2 : ℝ) ^ b * Real.log 2)

theorem tendsto_tower : Tendsto tower atTop atTop := by
  have h : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)
  exact h.comp h

theorem gridStep_pos (b : ℕ) : 0 < gridStep b := by
  unfold gridStep
  exact one_div_pos.mpr (mul_pos (by positivity) (Real.log_pos (by norm_num)))

theorem tendsto_gridStep_zero : Tendsto gridStep atTop (𝓝 0) := by
  have hpow : Tendsto (fun b : ℕ => (2 : ℝ) ^ b) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hinv := tendsto_inv_atTop_zero.comp hpow
  have hlim := hinv.div_const (Real.log 2)
  change Tendsto (fun b : ℕ => 1 / ((2 : ℝ) ^ b * Real.log 2)) atTop (𝓝 0)
  simpa [one_div, div_eq_mul_inv, mul_comm] using hlim

theorem twoDilate_tower (b j : ℕ) : twoDilate b (tower j) = 2 ^ (j - b) := by
  simp [twoDilate, tower, Nat.log_pow (by norm_num : 1 < 2)]

theorem twoDilate_tower_ratio {b j : ℕ} (hb : b ≤ j) :
    (twoDilate b (tower j) : ℝ) / Real.log (tower j : ℝ) = gridStep b := by
  have hpowNat : 2 ^ (j - b) * 2 ^ b = 2 ^ j := Nat.pow_sub_mul_pow 2 hb
  have hpow : (2 : ℝ) ^ (j - b) * 2 ^ b = 2 ^ j := by exact_mod_cast hpowNat
  have hlog : Real.log (tower j : ℝ) = (2 : ℝ) ^ j * Real.log 2 := by
    simp only [tower, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [twoDilate_tower, Nat.cast_pow, Nat.cast_ofNat, hlog]
  unfold gridStep
  field_simp
  nlinarith [hpow]

/-- A normalized difference of distinct prime numbers, in the usual
`log p` normalization. -/
noncomputable def primeDifference (p q : ℕ) : ℝ := (q - p : ℕ) / Real.log (p : ℝ)

/-- Values realized by prime pairs whose smaller endpoint is at least `N`. -/
def primeDifferenceValues (N : ℕ) : Set ℝ :=
  {x | ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ x = primeDifference p q}

/-- Finite limit points of differences of two (not necessarily consecutive)
primes, normalized by the logarithm of the smaller prime. -/
def primeDifferenceLimitSet : Set ℝ := ⋂ N : ℕ, closure (primeDifferenceValues N)

theorem isClosed_primeDifferenceLimitSet : IsClosed primeDifferenceLimitSet := by
  exact isClosed_iInter (fun _ => isClosed_closure)

/-- Any convergent sequence of genuine prime-pair differences with the
smaller endpoint tending to infinity yields an element of the limit set. -/
theorem mem_primeDifferenceLimitSet_of_sequence (p q : ℕ → ℕ) {x : ℝ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hpq : ∀ i, p i < q i) (hpinf : Tendsto p atTop atTop)
    (hlim : Tendsto (fun i => primeDifference (p i) (q i)) atTop (𝓝 x)) :
    x ∈ primeDifferenceLimitSet := by
  apply Set.mem_iInter.mpr
  intro N
  apply isClosed_closure.mem_of_tendsto hlim
  filter_upwards [hpinf.eventually_ge_atTop N] with i hi
  apply subset_closure
  exact ⟨p i, q i, hi, hpq i, hp i, hq i, rfl⟩

/-- Every element of the prime-difference limit set is realized by a
sequence of prime pairs with strictly increasing smaller endpoints. -/
theorem sequence_of_mem_primeDifferenceLimitSet {x : ℝ}
    (hx : x ∈ primeDifferenceLimitSet) :
    ∃ p q : ℕ → ℕ, StrictMono p ∧
      (∀ i, (p i).Prime ∧ (q i).Prime ∧ p i < q i) ∧
      Tendsto (fun i => primeDifference (p i) (q i)) atTop (𝓝 x) := by
  classical
  have happ (i : ℕ) : ∃ p q : ℕ,
      i ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
        dist (primeDifference p q) x < 1 / ((i : ℝ) + 1) := by
    have hxi : x ∈ closure (primeDifferenceValues i) := (Set.mem_iInter.mp hx) i
    have heps : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    obtain ⟨y, hy, hdist⟩ := (Metric.mem_closure_iff.mp hxi) _ heps
    obtain ⟨p, q, hp, hpq, hpp, hqp, rfl⟩ := hy
    exact ⟨p, q, hp, hpq, hpp, hqp, by simpa only [dist_comm] using hdist⟩
  choose p q hpbound hpq hp hq hdist using happ
  have hpinf : Tendsto p atTop atTop :=
    Filter.tendsto_atTop_mono hpbound tendsto_id
  have hlim : Tendsto (fun i => primeDifference (p i) (q i)) atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' ?_ ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Filter.Eventually.of_forall (fun _ => dist_nonneg)
    · exact Filter.Eventually.of_forall (fun i => (hdist i).le)
  obtain ⟨φ, hφ, hpmono⟩ := Filter.strictMono_subseq_of_tendsto_atTop hpinf
  refine ⟨p ∘ φ, q ∘ φ, hpmono, ?_, ?_⟩
  · intro i
    exact ⟨hp (φ i), hq (φ i), hpq (φ i)⟩
  · simpa only [Function.comp_def] using hlim.comp hφ.tendsto_atTop

/-- Zero is an unconditional prime-difference limit, using the independently
proved GPY zero-gap subsequence. -/
theorem zero_mem_primeDifferenceLimitSet : (0 : ℝ) ∈ primeDifferenceLimitSet := by
  obtain ⟨n, hn, hgap⟩ := GPY.SmallGaps.zero_subsequence
  let p : ℕ → ℕ := fun i => Nat.nth Nat.Prime (n i)
  let q : ℕ → ℕ := fun i => Nat.nth Nat.Prime (n i + 1)
  have hninf : Tendsto n atTop atTop := hn.tendsto_atTop
  have hpinf : Tendsto p atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop.comp hninf
  have hp : ∀ i, (p i).Prime := fun i => Nat.prime_nth_prime _
  have hq : ∀ i, (q i).Prime := fun i => Nat.prime_nth_prime _
  have hpq : ∀ i, p i < q i := fun i =>
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
  have hlogs := Erdos5BoundsLogNorm.log_prime_over_log_index.comp hninf
  have hquot := hgap.div hlogs (by norm_num : (1 : ℝ) ≠ 0)
  have hlim : Tendsto (fun i => primeDifference (p i) (q i)) atTop (𝓝 0) := by
    have hquot' : Tendsto (fun i => Erdos5.normalizedGap (n i) /
        (Real.log (p i : ℝ) / Real.log (n i : ℝ))) atTop (𝓝 0) := by
      simpa only [zero_div, Function.comp_def, Pi.div_def] using hquot
    apply hquot'.congr'
    filter_upwards [hninf.eventually_ge_atTop 2] with i hi
    have hln : Real.log (n i : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n i by omega))).ne'
    have hlp : Real.log (p i : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (hp i).one_lt)).ne'
    dsimp [Erdos5.normalizedGap, primeDifference, p, q, primeGap]
    field_simp
  exact mem_primeDifferenceLimitSet_of_sequence p q hp hq hpq hpinf hlim

/-- Moving prime endpoints with prescribed logarithmic coordinates give a
limit of differences of two primes.  Unlike the consecutive-endpoint bridge,
no absence of intervening primes is assumed. -/
theorem primeDifference_limit_of_moving_endpoints {X s₁ s₂ : ℕ → ℕ} {α β : ℝ}
    (hX : Tendsto X atTop atTop)
    (h₁ : Tendsto (fun j : ℕ => (s₁ j : ℝ) / Real.log (X j : ℝ)) atTop (𝓝 α))
    (h₂ : Tendsto (fun j : ℕ => (s₂ j : ℝ) / Real.log (X j : ℝ)) atTop (𝓝 β))
    (hsize : ∀ᶠ j : ℕ in atTop, s₁ j ≤ X j)
    (hfreq : ∃ᶠ j : ℕ in atTop, ∃ n : ℕ,
      X j ≤ n ∧ n ≤ 2 * X j ∧ s₁ j < s₂ j ∧
      (n + s₁ j).Prime ∧ (n + s₂ j).Prime) :
    β - α ∈ primeDifferenceLimitSet := by
  classical
  obtain ⟨J, hJmono, hJprop⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose n hnlow hnhigh hshift hp hq using hJprop
  let p : ℕ → ℕ := fun i => n i + s₁ (J i)
  let q : ℕ → ℕ := fun i => n i + s₂ (J i)
  have hJ : Tendsto J atTop atTop := hJmono.tendsto_atTop
  have hXJ : Tendsto (fun i => X (J i)) atTop atTop := hX.comp hJ
  have hpinf : Tendsto p atTop atTop := by
    apply Filter.tendsto_atTop_mono (f := fun i => X (J i)) ?_ hXJ
    intro i
    dsimp [p]
    have := hnlow i
    omega
  have hpq : ∀ i, p i < q i := by
    intro i
    dsimp [p, q]
    exact Nat.add_lt_add_left (hshift i) _
  have hpbound : ∀ᶠ i : ℕ in atTop,
      X (J i) ≤ p i ∧ p i ≤ 3 * X (J i) := by
    filter_upwards [hJ.eventually hsize] with i hi
    dsimp [p]
    have := hnlow i
    have := hnhigh i
    omega
  have hlogs := log_ratio_of_dyadic_bounds (fun i => X (J i)) p hXJ hpbound
  have hdiff : Tendsto (fun i => (s₂ (J i) : ℝ) / Real.log (X (J i) : ℝ) -
      (s₁ (J i) : ℝ) / Real.log (X (J i) : ℝ)) atTop (𝓝 (β - α)) :=
    (h₂.sub h₁).comp hJ
  have hgapX : Tendsto (fun i => ((q i - p i : ℕ) : ℝ) / Real.log (X (J i) : ℝ))
      atTop (𝓝 (β - α)) := by
    apply hdiff.congr'
    filter_upwards [] with i
    have he : q i - p i = s₂ (J i) - s₁ (J i) := by dsimp [p, q]; omega
    rw [he, Nat.cast_sub (hshift i).le, sub_div]
  have hlim : Tendsto (fun i => primeDifference (p i) (q i)) atTop (𝓝 (β - α)) := by
    have h := hgapX.div hlogs (by norm_num : (1 : ℝ) ≠ 0)
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [hXJ.eventually_ge_atTop 2] with i hi
    have hlogX : Real.log (X (J i) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < X (J i) by omega))).ne'
    have hpR : (1 : ℝ) < p i := by exact_mod_cast (hp i).one_lt
    have hlogp : Real.log (p i : ℝ) ≠ 0 := (Real.log_pos hpR).ne'
    dsimp [primeDifference]
    field_simp
  exact mem_primeDifferenceLimitSet_of_sequence p q hp hq hpq hpinf hlim

/-- Every factorial-grid 10,000-tuple has a positive pair difference in the
closed set of normalized differences of two primes. -/
theorem grid_difference_mem_primeDifferenceLimitSet (b : ℕ) (a : Fin 10000 → ℕ)
    (hmono : StrictMono a) (hmul : ∀ i, Nat.factorial 10000 ∣ a i) :
    ∃ i j : Fin 10000, i < j ∧
      ((a j : ℝ) - (a i : ℝ)) * gridStep b ∈ primeDifferenceLimitSet := by
  have hpair := (tendsto_tower.eventually
    (eventually_twoDilate_dhl_10000_2 a hmono.injective hmul b))
  have hevent : ∀ᶠ t : ℕ in atTop,
      ∃ ij : Fin 10000 × Fin 10000, ij.1 < ij.2 ∧ ∃ n : ℕ,
        tower t ≤ n ∧ n ≤ 2 * tower t ∧
        a ij.1 * twoDilate b (tower t) < a ij.2 * twoDilate b (tower t) ∧
        (n + a ij.1 * twoDilate b (tower t)).Prime ∧
        (n + a ij.2 * twoDilate b (tower t)).Prime := by
    filter_upwards [hpair] with t ht
    obtain ⟨n, hn, hc⟩ := ht
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hc
    have hpi := (Finset.mem_filter.mp hi).2
    have hpj := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · exact ⟨(i, j), hij', n, (Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2,
        Nat.mul_lt_mul_of_pos_right (hmono hij') (twoDilate_pos b _), hpi, hpj⟩
    · exact ⟨(j, i), hji', n, (Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2,
        Nat.mul_lt_mul_of_pos_right (hmono hji') (twoDilate_pos b _), hpj, hpi⟩
  obtain ⟨ij, hijfreq⟩ := Filter.frequently_exists.1 hevent.frequently
  obtain ⟨t, ht⟩ := hijfreq.exists
  have hij : ij.1 < ij.2 := ht.1
  have hfreq : ∃ᶠ t : ℕ in atTop, ∃ n : ℕ,
      tower t ≤ n ∧ n ≤ 2 * tower t ∧
      a ij.1 * twoDilate b (tower t) < a ij.2 * twoDilate b (tower t) ∧
      (n + a ij.1 * twoDilate b (tower t)).Prime ∧
      (n + a ij.2 * twoDilate b (tower t)).Prime := hijfreq.mono (fun _ h => h.2)
  have hratio (i : Fin 10000) : Tendsto (fun t : ℕ =>
      ((a i * twoDilate b (tower t) : ℕ) : ℝ) / Real.log (tower t : ℝ))
      atTop (𝓝 ((a i : ℝ) * gridStep b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b] with t ht
    rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio ht]
  have hsize : ∀ᶠ t : ℕ in atTop, a ij.1 * twoDilate b (tower t) ≤ tower t := by
    have h := eventually_dilates_le_scale a (twoDilate b) ((Real.log 2)⁻¹)
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) (eventually_twoDilate_size b)
    exact (tendsto_tower.eventually h).mono (fun t ht => ht ij.1)
  have hmem := primeDifference_limit_of_moving_endpoints tendsto_tower (hratio ij.1)
    (hratio ij.2) hsize hfreq
  refine ⟨ij.1, ij.2, hij, ?_⟩
  simpa only [sub_mul] using hmem

#print axioms tendsto_gridStep_zero
#print axioms twoDilate_tower_ratio
#print axioms isClosed_primeDifferenceLimitSet
#print axioms sequence_of_mem_primeDifferenceLimitSet
#print axioms zero_mem_primeDifferenceLimitSet
#print axioms primeDifference_limit_of_moving_endpoints
#print axioms grid_difference_mem_primeDifferenceLimitSet

end Maynard.PrimeDifferenceLimits
