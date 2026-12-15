import Submission.OptimizedPairSieve

/-!
# A full-hyperbola denominator for the dimension-two pair sieve

The sum over positive `m, n` with `m * n ≤ Z` is used instead of a square
box.  Grouping by the unrestricted variable lets the uniform coprime
harmonic estimate apply at each cutoff.  An elementary logarithmic
partition proves the stronger, non-asymptotic inequality

`(log (Z + 1))^2 / 2 ≤ ∑_{m*n≤Z} 1/(m*n)`.

Consequently the genuine Selberg denominator is at least
`(φ(k)/k) * (log level)^2 / 8` for every level at least one, uniformly in
nonzero `k`.  Together with the existing mass and error estimates this yields
`PairSieveBound C` for every `C > 32`, and the existing bridge then gives
infinitely many `n` with `g(n) > n^c` for every `c < log 2 / 3072`.
This is a fixed-power partial result, not the full Erdős 821 conjecture.
-/

noncomputable section
open scoped BigOperators ArithmeticFunction.omega
open Finset Nat ArithmeticFunction Filter
open Erdos821.SieveDenominator Erdos821.PairDensity Erdos821.HarmonicAvoid
open Erdos821.PairDenomSpecial Erdos821.PairSieve Erdos821.PrimePairBridge
open Erdos821.TotientAverage Erdos821.OptimizedPairSieve
open Erdos821.QuantitativePigeonhole Erdos821.QuantitativeFixedPower

namespace Erdos821.HyperbolaDenominator

/-- The full hyperbola, grouped by the unrestricted variable. -/
def hyperbolaSum (Z : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 Z, (n : ℝ)⁻¹ * (harmonic (Z / n) : ℝ)

/-- The same hyperbola with the inner variable constrained to be coprime to `k`. -/
def coprimeHyperbolaSum (k Z : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 Z, (n : ℝ)⁻¹ *
    ∑ m ∈ (Finset.Icc 1 (Z / n)).filter (fun m => m.Coprime k), (m : ℝ)⁻¹

/-- Positive lattice points on and below the hyperbola. -/
def hyperbolaPairs (Z : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 Z ×ˢ Finset.Ioc 0 Z).filter (fun x => x.1 * x.2 ≤ Z)

/-- Hyperbola points whose second coordinate is coprime to `k`. -/
def coprimeHyperbolaPairs (k Z : ℕ) : Finset (ℕ × ℕ) :=
  (hyperbolaPairs Z).filter (fun x => x.2.Coprime k)

@[simp] theorem mem_hyperbolaPairs (Z n m : ℕ) :
    (n, m) ∈ hyperbolaPairs Z ↔ 0 < n ∧ 0 < m ∧ n * m ≤ Z := by
  simp only [hyperbolaPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hn, _⟩, ⟨hm, _⟩⟩, hprod⟩
    exact ⟨hn, hm, hprod⟩
  · rintro ⟨hn, hm, hprod⟩
    exact ⟨⟨⟨hn, (Nat.le_mul_of_pos_right n hm).trans hprod⟩,
      ⟨hm, (Nat.le_mul_of_pos_left m hn).trans hprod⟩⟩, hprod⟩

@[simp] theorem mem_coprimeHyperbolaPairs (k Z n m : ℕ) :
    (n, m) ∈ coprimeHyperbolaPairs k Z ↔
      0 < n ∧ 0 < m ∧ n * m ≤ Z ∧ m.Coprime k := by
  simp only [coprimeHyperbolaPairs, Finset.mem_filter, mem_hyperbolaPairs, and_assoc]

private theorem ioc_sum_eq_range (Z : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc 0 Z, f n) = ∑ i ∈ Finset.range Z, f (i + 1) := by
  have hI : Finset.Ioc 0 Z = Finset.Ico 1 (Z + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Each logarithmic increment is at most the corresponding reciprocal. -/
theorem log_succ_sub_log_le_inv (n : ℕ) (hn : 0 < n) :
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (show 0 < ((n + 1 : ℕ) : ℝ) / (n : ℝ) by positivity)
  rw [Real.log_div (by positivity) (ne_of_gt hnR)] at h
  have heq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (n : ℝ)⁻¹ := by
    push_cast
    field_simp
    ring
  rwa [heq] at h

/-- A quotient harmonic sum covers the corresponding logarithmic interval. -/
theorem log_sub_le_harmonic_div (Z n : ℕ) (hn : 0 < n) :
    Real.log ((Z + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (harmonic (Z / n) : ℝ) := by
  have hmod := Nat.mod_lt Z hn
  have hdiv := Nat.div_add_mod Z n
  have hN : Z + 1 ≤ n * (Z / n + 1) := by nlinarith
  have hR : ((Z + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (((Z / n + 1 : ℕ) : ℝ)) := by
    exact_mod_cast hN
  have hlog := Real.log_le_log (show (0 : ℝ) < ((Z + 1 : ℕ) : ℝ) by positivity) hR
  rw [Real.log_mul (by exact_mod_cast (ne_of_gt hn)) (by positivity)] at hlog
  have hh := log_add_one_le_harmonic (Z / n)
  linarith

/-- The logarithmic rectangles cover the triangular region of area `L²/2`.
For `uᵢ = L - log(i+1)`, the square difference
`uᵢ² - uᵢ₊₁²` is at most twice the `i`th rectangle; the differences then
telescope, and `log(i+2) - log(i+1) ≤ 1/(i+1)` bounds its width. -/
theorem log_energy_lower (Z : ℕ) :
    (Real.log ((Z + 1 : ℕ) : ℝ)) ^ 2 / 2 ≤
      ∑ i ∈ Finset.range Z, (((i + 1 : ℕ) : ℝ)⁻¹) *
        (Real.log ((Z + 1 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ)) := by
  let L : ℝ := Real.log ((Z + 1 : ℕ) : ℝ)
  let u : ℕ → ℝ := fun i => L - Real.log ((i + 1 : ℕ) : ℝ)
  have htelescope : (∑ i ∈ Finset.range Z, (u i ^ 2 - u (i + 1) ^ 2) / 2) = L ^ 2 / 2 := by
    rw [← Finset.sum_div, Finset.sum_range_sub']
    simp [u, L]
  change L ^ 2 / 2 ≤ _
  rw [← htelescope]
  apply Finset.sum_le_sum
  intro i hi
  have hiZ : i + 1 ≤ Z + 1 := by have := Finset.mem_range.mp hi; omega
  have hipos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log ((i + 1 : ℕ) : ℝ) ≤ L := by
    dsimp [L]
    exact Real.log_le_log hipos (by exact_mod_cast hiZ)
  have hdiff := log_succ_sub_log_le_inv (i + 1) (by omega)
  have hmul := mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr hlog)
  have hsq := sq_nonneg (Real.log (((i + 1) + 1 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ))
  dsimp [u]
  nlinarith

/-- Full hyperbola harmonic mass: the leading coefficient `1/2` holds for
all cutoffs, with `log (Z + 1)` (not merely asymptotically). -/
theorem hyperbolaSum_log_lower (Z : ℕ) :
    (Real.log ((Z + 1 : ℕ) : ℝ)) ^ 2 / 2 ≤ hyperbolaSum Z := by
  calc
    (Real.log ((Z + 1 : ℕ) : ℝ)) ^ 2 / 2 ≤
        ∑ i ∈ Finset.range Z, (((i + 1 : ℕ) : ℝ)⁻¹) *
          (Real.log ((Z + 1 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ)) :=
      log_energy_lower Z
    _ ≤ ∑ i ∈ Finset.range Z, (((i + 1 : ℕ) : ℝ)⁻¹) *
          (harmonic (Z / (i + 1)) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left (log_sub_le_harmonic_div Z (i + 1) (by omega))
      positivity
    _ = hyperbolaSum Z := by
      rw [hyperbolaSum, ioc_sum_eq_range]

/-- Uniform coprime harmonic mass, obtained by grouping over the other
coordinate.  The inequality holds for every finite cutoff and every `k ≠ 0`. -/
theorem coprime_hyperbola_lower (k Z : ℕ) (hk : k ≠ 0) :
    ((k.totient : ℝ) / k) * hyperbolaSum Z ≤ coprimeHyperbolaSum k Z := by
  unfold hyperbolaSum coprimeHyperbolaSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have h := coprime_harmonic_lower k (Z / n) hk
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h'

private theorem ioc_eq_icc (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

private theorem sum_reciprocalNatAF (N : ℕ) :
    (∑ m ∈ Finset.Ioc 0 N, reciprocalNatAF m) = (harmonic N : ℝ) := by
  rw [ioc_eq_icc, harmonic_eq_sum_Icc]
  push_cast
  simp [reciprocalNatAF_apply, one_div]

private theorem sum_coprimeReciprocal (k N : ℕ) :
    (∑ m ∈ Finset.Ioc 0 N, coprimeReciprocal k m) =
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.Coprime k), (m : ℝ)⁻¹ := by
  rw [ioc_eq_icc, Finset.sum_filter]
  simp only [coprimeReciprocal_apply]

private theorem coprimeHyperbolaSum_eq_convolution (k Z : ℕ) :
    coprimeHyperbolaSum k Z =
      ∑ n ∈ Finset.Ioc 0 Z, (reciprocalNatAF * coprimeReciprocal k) n := by
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  unfold coprimeHyperbolaSum
  apply Finset.sum_congr rfl
  intro n hn
  rw [reciprocalNatAF_apply, sum_coprimeReciprocal]
  simp [one_div]

/-- The grouped unrestricted sum really is the sum over all hyperbola pairs. -/
theorem hyperbolaSum_eq_sum_pairs (Z : ℕ) :
    hyperbolaSum Z = ∑ x ∈ hyperbolaPairs Z, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ := by
  calc
    hyperbolaSum Z = ∑ n ∈ Finset.Ioc 0 Z, (reciprocalNatAF * reciprocalNatAF) n := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      unfold hyperbolaSum
      apply Finset.sum_congr rfl
      intro n hn
      rw [reciprocalNatAF_apply, sum_reciprocalNatAF]
      simp [one_div]
    _ = ∑ x ∈ hyperbolaPairs Z, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
      simp [hyperbolaPairs, reciprocalNatAF_apply, one_div]

/-- The grouped coprime sum really is the sum over the constrained pairs. -/
theorem coprimeHyperbolaSum_eq_sum_pairs (k Z : ℕ) :
    coprimeHyperbolaSum k Z =
      ∑ x ∈ coprimeHyperbolaPairs k Z, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ := by
  calc
    coprimeHyperbolaSum k Z =
        ∑ n ∈ Finset.Ioc 0 Z, (reciprocalNatAF * coprimeReciprocal k) n :=
      coprimeHyperbolaSum_eq_convolution k Z
    _ = ∑ x ∈ coprimeHyperbolaPairs k Z, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
      simp [coprimeHyperbolaPairs, hyperbolaPairs, reciprocalNatAF_apply,
        coprimeReciprocal_apply, one_div, Finset.sum_filter, mul_ite]

/-- The non-asymptotic logarithmic bound in literal finite-pair form. -/
theorem hyperbola_pairs_log_lower (Z : ℕ) :
    (Real.log ((Z + 1 : ℕ) : ℝ)) ^ 2 / 2 ≤
      ∑ x ∈ hyperbolaPairs Z, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ := by
  rw [← hyperbolaSum_eq_sum_pairs]
  exact hyperbolaSum_log_lower Z

/-- The requested comparison in its literal finite-pair form. -/
theorem coprime_hyperbola_pairs_lower (k Z : ℕ) (hk : k ≠ 0) :
    ((k.totient : ℝ) / k) *
        (∑ x ∈ hyperbolaPairs Z, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) ≤
      ∑ x ∈ coprimeHyperbolaPairs k Z, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ := by
  rw [← hyperbolaSum_eq_sum_pairs, ← coprimeHyperbolaSum_eq_sum_pairs]
  exact coprime_hyperbola_lower k Z hk

/-- Uniform non-asymptotic logarithmic mass on the coprime hyperbola. -/
theorem coprime_hyperbola_pairs_log_lower (k Z : ℕ) (hk : k ≠ 0) :
    ((k.totient : ℝ) / k) * (Real.log ((Z + 1 : ℕ) : ℝ)) ^ 2 / 2 ≤
      ∑ x ∈ coprimeHyperbolaPairs k Z, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ := by
  have hfactor : 0 ≤ (k.totient : ℝ) / k := by positivity
  calc
    ((k.totient : ℝ) / k) * (Real.log ((Z + 1 : ℕ) : ℝ)) ^ 2 / 2 =
        ((k.totient : ℝ) / k) * ((Real.log ((Z + 1 : ℕ) : ℝ)) ^ 2 / 2) := by ring
    _ ≤ ((k.totient : ℝ) / k) * hyperbolaSum Z :=
      mul_le_mul_of_nonneg_left (hyperbolaSum_log_lower Z) hfactor
    _ ≤ coprimeHyperbolaSum k Z := coprime_hyperbola_lower k Z hk
    _ = ∑ x ∈ coprimeHyperbolaPairs k Z, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ :=
      coprimeHyperbolaSum_eq_sum_pairs k Z

/-- The hyperbola sum already dominates `log Z` squared over two, even at
`Z = 0`, where Lean's real logarithm has its usual totalized value. -/
theorem hyperbolaSum_log_self_lower (Z : ℕ) :
    (Real.log (Z : ℝ)) ^ 2 / 2 ≤ hyperbolaSum Z := by
  by_cases hZ : Z = 0
  · simp [hZ, hyperbolaSum]
  · have hzpos : (0 : ℝ) < Z := by exact_mod_cast Nat.pos_of_ne_zero hZ
    have hzone : (1 : ℝ) ≤ Z := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hZ
    have hlog : Real.log (Z : ℝ) ≤ Real.log ((Z + 1 : ℕ) : ℝ) := by
      exact Real.log_le_log hzpos (by push_cast; linarith)
    have hlog0 : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg hzone
    have hsq : (Real.log (Z : ℝ)) ^ 2 ≤
        (Real.log ((Z + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right hsq (by norm_num)).trans (hyperbolaSum_log_lower Z)

/-- A direct version of the requested eventual estimate.  In fact it holds
at every cutoff, not only eventually. -/
theorem eventually_hyperbola_pairs_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Z : ℕ in atTop,
      (1 / 2 - ε) * (Real.log (Z : ℝ)) ^ 2 ≤
        ∑ x ∈ hyperbolaPairs Z, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ := by
  apply Filter.Eventually.of_forall
  intro Z
  rw [← hyperbolaSum_eq_sum_pairs]
  have h := hyperbolaSum_log_self_lower Z
  have hεsq : 0 ≤ ε * (Real.log (Z : ℝ)) ^ 2 := by positivity
  nlinarith

/-- The constrained hyperbola is contained in the total pair-density sum. -/
theorem coprimeHyperbolaSum_le_pairNu (k Z : ℕ) :
    coprimeHyperbolaSum k Z ≤ ∑ n ∈ Finset.Ioc 0 Z, pairNu k n := by
  calc
    coprimeHyperbolaSum k Z =
        ∑ n ∈ Finset.Ioc 0 Z, (reciprocalNatAF * coprimeReciprocal k) n :=
      coprimeHyperbolaSum_eq_convolution k Z
    _ ≤ ∑ n ∈ Finset.Ioc 0 Z, pairNu k n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [mul_comm reciprocalNatAF (coprimeReciprocal k), good_reciprocal_identity]
      exact goodDivisorCount_div_le_pairNu k n

/-- The full hyperbola is available in the genuine Selberg denominator. -/
theorem selberg_denominator_hyperbola_lower (s : SelbergSieve) (k : ℕ)
    (hk : k ≠ 0) (hnu : s.nu = pairNu k)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    ((k.totient : ℝ) / k) * hyperbolaSum ⌊Real.sqrt s.level⌋₊ ≤
      s.selbergBoundingSum := by
  calc
    ((k.totient : ℝ) / k) * hyperbolaSum ⌊Real.sqrt s.level⌋₊ ≤
        coprimeHyperbolaSum k ⌊Real.sqrt s.level⌋₊ :=
      coprime_hyperbola_lower k _ hk
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊Real.sqrt s.level⌋₊, pairNu k n :=
      coprimeHyperbolaSum_le_pairNu k _
    _ ≤ s.selbergBoundingSum := by
      rw [ioc_eq_icc, ← hnu]
      apply selbergBoundingSum_ge_sum_div s hP
      · rw [hnu]; exact pairNu_complete k
      · rw [hnu]; exact pairNu_nonneg k
      · intro p hp hpP
        exact s.nu_lt_one_of_prime p hp hpP

/-- Explicit all-level dimension-two Selberg denominator.  This improves
`1/16` to `1/8` uniformly in `k`, without an asymptotic loss. -/
theorem selberg_denominator_log_lower (s : SelbergSieve) (k : ℕ)
    (hk : k ≠ 0) (hnu : s.nu = pairNu k)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    ((k.totient : ℝ) / k) * (Real.log s.level) ^ 2 / 8 ≤ s.selbergBoundingSum := by
  let Z : ℕ := ⌊Real.sqrt s.level⌋₊
  have hy0 : 0 ≤ s.level := by linarith [s.one_le_level]
  have hysqrt1 : 1 ≤ Real.sqrt s.level := Real.one_le_sqrt.mpr s.one_le_level
  have hfloor : Real.sqrt s.level < ((Z + 1 : ℕ) : ℝ) := by
    simpa only [Z, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.sqrt s.level)
  have hlog : Real.log (Real.sqrt s.level) ≤ Real.log ((Z + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hfloor.le
  have hlog0 : 0 ≤ Real.log (Real.sqrt s.level) := Real.log_nonneg hysqrt1
  have hsq : (Real.log (Real.sqrt s.level)) ^ 2 ≤
      (Real.log ((Z + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
  rw [Real.log_sqrt hy0] at hsq
  have hsize : (Real.log s.level / 2) ^ 2 / 2 ≤ hyperbolaSum Z :=
    (div_le_div_of_nonneg_right hsq (by norm_num)).trans (hyperbolaSum_log_lower Z)
  have hfac : 0 ≤ (k.totient : ℝ) / k := by positivity
  calc
    ((k.totient : ℝ) / k) * (Real.log s.level) ^ 2 / 8 =
        ((k.totient : ℝ) / k) * ((Real.log s.level / 2) ^ 2 / 2) := by ring
    _ ≤ ((k.totient : ℝ) / k) * hyperbolaSum Z := mul_le_mul_of_nonneg_left hsize hfac
    _ ≤ s.selbergBoundingSum := selberg_denominator_hyperbola_lower s k hk hnu hP

/-- The improved denominator at an arbitrary power level `X^a`. -/
theorem selberg_denominator_power_lower (s : SelbergSieve) (k X : ℕ) (a : ℝ)
    (hk : k ≠ 0) (hX : 1 ≤ X) (hnu : s.nu = pairNu k)
    (hlevel : s.level = (X : ℝ) ^ a)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    ((k.totient : ℝ) / k) * (a * Real.log X) ^ 2 / 8 ≤ s.selbergBoundingSum := by
  have h := selberg_denominator_log_lower s k hk hnu hP
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [hlevel, Real.log_rpow hx] at h
  exact h

/-- At the original `X^(1/8)` level, the old `1/1024` becomes `1/512`. -/
theorem selberg_denominator_x_lower (s : SelbergSieve) (k X : ℕ)
    (hk : k ≠ 0) (hX : 1 ≤ X) (hnu : s.nu = pairNu k)
    (hlevel : s.level = (X : ℝ) ^ (1 / 8 : ℝ))
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    ((k.totient : ℝ) / k) * (Real.log X) ^ 2 / 512 ≤ s.selbergBoundingSum := by
  have h := selberg_denominator_power_lower s k X (1 / 8) hk hX hnu hlevel hP
  convert h using 1
  ring

/-- Finite even-cofactor estimate at a variable level, with the new
hyperbola denominator and a supplied bound on the sieve mass. -/
theorem primePairs_even_upper_of_level (X k : ℕ) (a m : ℝ)
    (hX : 2 ≤ X) (hkpos : 0 < k) (ha : 0 < a) (hm : 1 < m)
    (hk : Even k) (hmass : ((X / k + 1 : ℕ) : ℝ) ≤ m * (X : ℝ) / k) :
    ((primePairs X k).card : ℝ) ≤
      ((m * 8 / a ^ 2) * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) +
      (X : ℝ) ^ a * (1 + Real.log ((X : ℝ) ^ a)) ^ 6 + (X : ℝ) ^ a := by
  let y : ℝ := (X : ℝ) ^ a
  let N : ℕ := X / k + 1
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hφ : (0 : ℝ) < k.totient := by exact_mod_cast (Nat.totient_pos.mpr hkpos)
  have hy : 1 ≤ y := Real.one_le_rpow hxone ha.le
  let s := pairSieve k N y hy hk
  let D : ℝ := ((k.totient : ℝ) / k) * (a * Real.log X) ^ 2 / 8
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hden : D ≤ s.selbergBoundingSum := by
    exact selberg_denominator_power_lower s k X a (ne_of_gt hkpos) (by omega) rfl rfl
      (pairSieve_contains_level_primes k N y hy hk)
  have heq : (m * (X : ℝ) / k) / D =
      ((m * 8 / a ^ 2) * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) := by
    dsimp [D]
    field_simp [ne_of_gt hkR, ne_of_gt hφ, ne_of_gt ha, ne_of_gt hlog]
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      ((m * 8 / a ^ 2) * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) := by
    change (N : ℝ) / s.selbergBoundingSum ≤ _
    calc
      (N : ℝ) / s.selbergBoundingSum ≤ (m * X / k) / D :=
        div_le_div₀ (by positivity) hmass hDpos hden
      _ = _ := heq
  have hgen := s.selberg_bound_simple
  have herr := pairSieve_error_sum_le k N y hy hk
  have hpairs := primePairs_le_sifted_add X k hkpos y hy hk
  change ((primePairs X k).card : ℝ) ≤ s.siftedSum + y at hpairs
  change (∑ d ∈ s.prodPrimes.divisors,
      if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0) ≤
      y * (1 + Real.log y) ^ 6 at herr
  change ((primePairs X k).card : ℝ) ≤ _ + y * (1 + Real.log y) ^ 6 + y
  linarith

/-- Combining the improved denominator with the existing uniform mass and
error estimates yields every parameterized constant `8m/a²`. -/
theorem pairSieveBound_of_parameters (a m : ℝ)
    (ha : 0 < a) (ha_half : a < 1 / 2) (hm : 1 < m) :
    PairSieveBound (m * 8 / a ^ 2) := by
  filter_upwards [eventually_pair_sieve_error_small_of_level a ha ha_half,
    eventually_pair_sieve_mass_bound m hm, eventually_ge_atTop (2 : ℕ)]
    with X herr hmass hX
  intro k hk
  have hkpos : 0 < k := (Finset.mem_Ioc.mp hk).1
  rcases Nat.even_or_odd k with hkeven | hkodd
  · have h := primePairs_even_upper_of_level X k a m hX hkpos ha hm hkeven (hmass k hk)
    linarith
  · have hcard : ((primePairs X k).card : ℝ) ≤ 1 := by
      exact_mod_cast primePairs_odd_card_le_one X k hkpos hkodd
    have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hsqrt : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow hxone (by norm_num)
    have hmain : 0 ≤ ((m * 8 / a ^ 2) * X / (Real.log X) ^ 2) *
        (1 / (k.totient : ℝ)) := by positivity
    linarith

/-- A concrete uniform sieve bound: exponent `49/100`, mass factor `51/50`. -/
theorem pairSieveBound_34 : PairSieveBound 34 := by
  apply pairSieveBound_mono _
    (pairSieveBound_of_parameters (49 / 100) (51 / 50) (by norm_num)
      (by norm_num) (by norm_num))
  norm_num

/-- Every constant strictly above `32` is available, uniformly in the
cofactor.  The endpoint `32` itself is not asserted. -/
theorem pairSieveBound_of_gt_32 (C : ℝ) (hC : 32 < C) : PairSieveBound C := by
  let e : ℝ := (C - 32) / (8 * (C + 8))
  have he : 0 < e := by dsimp [e]; positivity
  have heSmall : e < 1 / 8 := by
    dsimp [e]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (C + 8))).2
    nlinarith
  let a : ℝ := 1 / 2 - e
  let m : ℝ := 1 + e
  have ha : 0 < a := by dsimp [a]; linarith
  have ha_half : a < 1 / 2 := by dsimp [a]; linarith
  have hm : 1 < m := by dsimp [m]; linarith
  have heq : e * (C + 8) = (C - 32) / 8 := by
    dsimp [e]
    field_simp
  have hcoef : m * 8 / a ^ 2 ≤ C := by
    apply (div_le_iff₀ (sq_pos_of_pos ha)).2
    dsimp [m, a]
    have hCe2 : 0 ≤ C * e ^ 2 := mul_nonneg (by linarith) (sq_nonneg e)
    nlinarith [heq, hCe2]
  exact pairSieveBound_mono hcoef (pairSieveBound_of_parameters a m ha ha_half hm)

/-- The improved logarithmic gap is within the bridge's `1/4` range. -/
theorem log_sieve_gap_3072_lt_quarter : Real.log 2 / 3072 < 1 / 4 := by
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  nlinarith

/-- Every positive gap below `log 2 / 3072` admits a constant greater than
`32` inside the existing smoothness budget. -/
theorem exists_sieve_constant_for_gap_3072 (δ : ℝ) (hδ : 0 < δ)
    (hgap : δ < Real.log 2 / 3072) :
    ∃ C : ℝ, 32 < C ∧ 12 * C * δ ≤ Real.log 2 / 8 := by
  have hnum : 3072 * δ < Real.log 2 := by
    have h := (lt_div_iff₀ (show (0 : ℝ) < 3072 by norm_num)).mp hgap
    linarith
  have hupper : 32 < Real.log 2 / (96 * δ) := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 96 * δ)).2
    nlinarith [hnum]
  let C : ℝ := (32 + Real.log 2 / (96 * δ)) / 2
  have hC : 32 < C := by dsimp [C]; linarith
  have hCupper : C < Real.log 2 / (96 * δ) := by dsimp [C]; linarith
  have hprod : C * (96 * δ) < Real.log 2 :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 96 * δ)).mp hCupper
  refine ⟨C, hC, ?_⟩
  nlinarith

/-- The improved pair sieve gives the existing weighted smooth-prime bound
for every positive gap below `log 2 / 3072`. -/
theorem eventually_smooth_weighted_lower_of_gap_3072 (δ : ℝ) (hδ : 0 < δ)
    (hgap : δ < Real.log 2 / 3072) :
    ∀ᶠ X : ℕ in atTop,
      (Real.log 2 / 2) * X ≤
        ((Erdos821Necessary.smoothShiftedPrimes X
          ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) * Real.log X := by
  obtain ⟨C, hC, hbudget⟩ := exists_sieve_constant_for_gap_3072 δ hδ hgap
  have hsmall : δ ≤ 1 / 4 := le_of_lt (hgap.trans log_sieve_gap_3072_lt_quarter)
  exact eventually_smooth_weighted_lower_of_pair_sieve C δ (by linarith) hδ hsmall
    hbudget (pairSieveBound_of_gt_32 C hC)

/-- The corresponding fixed-exponent near-linear smooth-prime density. -/
theorem fixedThetaSmoothDensity_of_gap_3072 (δ : ℝ) (hδ : 0 < δ)
    (hgap : δ < Real.log 2 / 3072) : FixedThetaSmoothDensity (1 - δ) := by
  apply fixed_theta_density_of_eventually_weighted _ (Real.log 2 / 2)
    (by have h := hgap.trans log_sieve_gap_3072_lt_quarter; linarith) (by positivity)
  exact eventually_smooth_weighted_lower_of_gap_3072 δ hδ hgap

/-- Partial inverse-totient consequence: every exponent strictly below
`log 2 / 3072` occurs infinitely often.  This is not the all-epsilon
Erdős 821 assertion, and the endpoint is not claimed. -/
theorem infinitely_many_g_gt_power_below_log_3072 (c : ℝ)
    (hc : c < Real.log 2 / 3072) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  let B : ℝ := Real.log 2 / 3072
  let δ : ℝ := (max c 0 + B) / 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hmax : max c 0 < B := max_lt hc hB
  have hδpos : 0 < δ := by dsimp [δ]; linarith [le_max_right c 0]
  have hδgap : δ < Real.log 2 / 3072 := by dsimp [δ, B] at *; linarith
  have hcδ : c < δ := by dsimp [δ]; linarith [le_max_left c 0]
  have hδsmall : δ < 1 / 4 := hδgap.trans log_sieve_gap_3072_lt_quarter
  apply Erdos821.QuantitativePigeonhole.infinitely_many_g_gt_power_of_fixed_smooth_density
    (1 - δ) c (by linarith) (by linarith) (by linarith)
  exact fixedThetaSmoothDensity_of_gap_3072 δ hδpos hδgap

/-- An explicit rational exponent below the improved logarithmic threshold. -/
theorem infinitely_many_g_gt_power_one_over_4432 :
    {n : ℕ | (n : ℝ) ^ (1 / (4432 : ℝ)) < (Erdos821.g n : ℝ)}.Infinite := by
  apply infinitely_many_g_gt_power_below_log_3072
  have h := Real.log_two_gt_d9
  nlinarith

/-- Original epsilon notation in the restricted range supplied by this
partial result; no statement for all positive epsilon is asserted. -/
theorem original_superlevel_infinite_of_epsilon_gt_log_3072 (ε : ℝ)
    (hε : 1 - Real.log 2 / 3072 < ε) :
    {n : ℕ | (Erdos821.g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  exact infinitely_many_g_gt_power_below_log_3072 (1 - ε) (by linarith)

#print axioms log_energy_lower
#print axioms hyperbolaSum_log_lower
#print axioms hyperbola_pairs_log_lower
#print axioms coprime_hyperbola_pairs_lower
#print axioms coprime_hyperbola_pairs_log_lower
#print axioms eventually_hyperbola_pairs_lower
#print axioms selberg_denominator_hyperbola_lower
#print axioms selberg_denominator_log_lower
#print axioms selberg_denominator_power_lower
#print axioms selberg_denominator_x_lower
#print axioms primePairs_even_upper_of_level
#print axioms pairSieveBound_of_parameters
#print axioms pairSieveBound_34
#print axioms pairSieveBound_of_gt_32
#print axioms eventually_smooth_weighted_lower_of_gap_3072
#print axioms fixedThetaSmoothDensity_of_gap_3072
#print axioms infinitely_many_g_gt_power_below_log_3072
#print axioms infinitely_many_g_gt_power_one_over_4432
#print axioms original_superlevel_infinite_of_epsilon_gt_log_3072

end Erdos821.HyperbolaDenominator
