import Submission.Erdos975SignedPowerDiscard975

/-!
# Real-cutoff version of the large-prime-power exceptional set

The integer-cutoff theorem already gives the source exceptional estimate.
Here the input cutoff `x` itself is arbitrary real: all occurrences of `x`
in the prime and large-power cutoffs are literal, while the integer input
range is `1 ≤ n ≤ ⌊x⌋₊`.  The floor, the prime-square condition, and the
logarithms on both sides are handled explicitly.
-/

open Polynomial Filter Finset Asymptotics
open scoped Topology ArithmeticFunction.sigma
namespace Erdos975RealPowerDiscard975

open Erdos975PowerTail975 Erdos975PowerExceptional975 Erdos975PowerThreshold975
open Erdos975PowerDiscard975 Erdos975WeightedSieve975 Erdos975Landreau975
open Erdos975SourceAudit

/-- The source threshold, now evaluated at a real cutoff. -/
noncomputable def realPowerThreshold (x : ℝ) : ℝ :=
  x ^ (1 / (8 * (Real.log (Real.log x)) ^ 2))

/-- Every prescribed polylogarithm is eventually dominated by the real source
threshold. -/
theorem real_threshold_dominates_polylog (B : ℕ) :
    ∀ᶠ x : ℝ in atTop, (1 + Real.log x) ^ B ≤ realPowerThreshold x := by
  let t : ℝ → ℝ := Real.log
  let u : ℝ → ℝ := fun x ↦ Real.log (t x)
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop
  have hu : Tendsto u atTop atTop := Real.tendsto_log_atTop.comp ht
  have hc : ∀ᶠ x : ℝ in atTop,
      ((16 * B : ℕ) : ℝ) * ‖Real.log x ^ 3‖ ≤ ‖x‖ :=
    (Asymptotics.isLittleO_iff_nat_mul_le'.mp
      (Real.isLittleO_pow_log_id_atTop (n := 3))) (16 * B)
  have hc' := ht.eventually hc
  filter_upwards [hc', ht.eventually (eventually_ge_atTop (2 : ℝ)),
    hu.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop (2 : ℝ)]
    with x hcx htx hux hx
  have hxpos : 0 < x := by linarith
  have ht0 : 0 ≤ t x := by linarith
  have hu0 : 0 ≤ u x := by linarith
  have hcubic : 16 * (B : ℝ) * (u x) ^ 3 ≤ t x := by
    change ((16 * B : ℕ) : ℝ) * ‖(u x) ^ 3‖ ≤ ‖t x‖ at hcx
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu0 _),
      abs_of_nonneg ht0, Nat.cast_mul, Nat.cast_ofNat] at hcx
    exact hcx
  have htlarge : 1 + t x ≤ (t x) ^ 2 := by nlinarith
  have hlogL : Real.log (1 + t x) ≤ 2 * u x := by
    have h := Real.log_le_log (show 0 < 1 + t x by linarith) htlarge
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat, u] using h
  have hden : 0 < 8 * (u x) ^ 2 := by positivity
  have hmul : (B : ℝ) * Real.log (1 + t x) * (8 * (u x) ^ 2) ≤ t x := by
    calc
      _ ≤ ((B : ℝ) * (2 * u x)) * (8 * (u x) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hlogL (by positivity)
      _ = 16 * (B : ℝ) * (u x) ^ 3 := by ring
      _ ≤ t x := hcubic
  change (1 + t x) ^ B ≤ x ^ (1 / (8 * (u x) ^ 2))
  apply Real.le_rpow_of_log_le hxpos
  rw [Real.log_pow]
  calc
    (B : ℝ) * Real.log (1 + t x) ≤ t x / (8 * (u x) ^ 2) :=
      (le_div_iff₀ hden).mpr hmul
    _ = (1 / (8 * (u x) ^ 2)) * Real.log x := by dsimp [t]; ring

/-- Exactly the large-prime-power exceptional inputs at a real cutoff. -/
noncomputable def realExceptionalInputs (f : ℤ[X]) (x : ℝ) : Finset ℕ := by
  classical
  exact (Ioc 0 ⌊x⌋₊).filter (fun n ↦ ∃ p k : ℕ, p.Prime ∧
    (p : ℝ) ≤ x ^ (1 / (2 : ℝ)) ∧ 1 < k ∧
    realPowerThreshold x ≤ ((p ^ k : ℕ) : ℝ) ∧
      ((p ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ))

/-- Membership explicitly states `1 ≤ n ≤ x`; the floor in the underlying
finite set introduces no rounding loss. -/
theorem mem_realExceptionalInputs_iff (f : ℤ[X]) (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    n ∈ realExceptionalInputs f x ↔
      1 ≤ n ∧ (n : ℝ) ≤ x ∧ ∃ p k : ℕ, p.Prime ∧
        (p : ℝ) ≤ x ^ (1 / (2 : ℝ)) ∧ 1 < k ∧
        x ^ (1 / (8 * (Real.log (Real.log x)) ^ 2)) ≤ ((p ^ k : ℕ) : ℝ) ∧
        ((p ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ) := by
  classical
  change n ∈ (Ioc (0 : ℕ) ⌊x⌋₊).filter (fun n : ℕ ↦ ∃ p k : ℕ, p.Prime ∧
    (p : ℝ) ≤ x ^ (1 / (2 : ℝ)) ∧ 1 < k ∧
    realPowerThreshold x ≤ ((p ^ k : ℕ) : ℝ) ∧
      ((p ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ)) ↔ _
  rw [mem_filter, mem_Ioc, Nat.le_floor_iff hx]
  change ((0 < n ∧ (n : ℝ) ≤ x) ∧ (∃ p k : ℕ, p.Prime ∧
    (p : ℝ) ≤ x ^ (1 / (2 : ℝ)) ∧ 1 < k ∧
    x ^ (1 / (8 * (Real.log (Real.log x)) ^ 2)) ≤ ((p ^ k : ℕ) : ℝ) ∧
      ((p ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ))) ↔ _
  constructor
  · rintro ⟨⟨hn0, hnx⟩, h⟩
    exact ⟨by omega, hnx, h⟩
  · rintro ⟨hn0, hnx, h⟩
    exact ⟨⟨by omega, hnx⟩, h⟩

/-- The same literal membership condition, expressed as ordinary natural
number divisibility of the absolute integer polynomial value. -/
theorem mem_realExceptionalInputs_natAbs_iff (f : ℤ[X]) (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    n ∈ realExceptionalInputs f x ↔
      1 ≤ n ∧ (n : ℝ) ≤ x ∧ ∃ p k : ℕ, p.Prime ∧
        (p : ℝ) ≤ x ^ (1 / (2 : ℝ)) ∧ 1 < k ∧
        x ^ (1 / (8 * (Real.log (Real.log x)) ^ 2)) ≤ ((p ^ k : ℕ) : ℝ) ∧
        p ^ k ∣ (f.eval (n : ℤ)).natAbs := by
  rw [mem_realExceptionalInputs_iff f x hx n]
  simp only [Int.natCast_dvd]

/-- At a natural cutoff, the real and natural definitions agree exactly,
including the `N = 0` edge case. -/
theorem realExceptionalInputs_natCast (f : ℤ[X]) (N : ℕ) :
    realExceptionalInputs f (N : ℝ) = sourceExceptionalInputs f N := by
  classical
  ext n
  rw [mem_realExceptionalInputs_iff f (N : ℝ) (by positivity) n,
    mem_sourceExceptionalInputs_iff f N n]
  simp only [Nat.cast_le]

/-- The real-cutoff set is eventually covered by the finite sieve with a
floor-cutoff polylogarithmic threshold. -/
theorem realExceptionalInputs_subset_polylog (f : ℤ[X]) (B : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      realExceptionalInputs f x ⊆
        largePowerInputs f ⌊x⌋₊ ((1 + Real.log (⌊x⌋₊ : ℝ)) ^ (2 * B)) := by
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [real_threshold_dominates_polylog (2 * B),
    hfloor.eventually (eventually_ge_atTop (2 : ℕ)), eventually_ge_atTop (2 : ℝ)]
    with x hthreshold hN hx
  let N := ⌊x⌋₊
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNle : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogle : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hNpos hNle
  have hpoly : (1 + Real.log (N : ℝ)) ^ (2 * B) ≤ (1 + Real.log x) ^ (2 * B) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (2 * B)
  classical
  intro n hn
  obtain ⟨hnI, p, k, hp, hpx, hk, hT, hdvd⟩ := mem_filter.mp hn
  have hpsqR : (p : ℝ) ^ 2 ≤ x := by
    apply (Real.le_sqrt (by positivity) (by linarith)).mp
    simpa only [Real.sqrt_eq_rpow] using hpx
  have hpsq : p ^ 2 ≤ N := Nat.le_floor (by simpa only [Nat.cast_pow] using hpsqR)
  apply mem_filter.mpr
  exact ⟨hnI, p, k, hp, hpsq, by omega, hpoly.trans (hthreshold.trans hT), hdvd⟩

/-- The quantitative real-cutoff count in terms of the natural floor and its
logarithm, with no assumptions on the sign of the polynomial values. -/
theorem real_card_of_uniform_root_bound (f : ℤ[X]) (C : ℝ) (hC : 0 ≤ C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ C) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ((realExceptionalInputs f x).card : ℝ) ≤
        4 * C * (⌊x⌋₊ : ℝ) / (1 + Real.log (⌊x⌋₊ : ℝ)) ^ A := by
  let B := A + 2
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hpoly := hfloor.eventually (polylog_pow_eventually_le_nat (4 * B))
  filter_upwards [hpoly, realExceptionalInputs_subset_polylog f B,
    hfloor.eventually (eventually_ge_atTop (2 : ℕ))] with x hpolyx hsub hN
  let N := ⌊x⌋₊
  let L : ℝ := 1 + Real.log (N : ℝ)
  let D : ℝ := L ^ B
  let T : ℝ := L ^ (2 * B)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hL : 0 < L := by dsimp [L]; linarith
  have hD : 0 < D := pow_pos hL B
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hDT : D ^ 2 ≤ T := by
    dsimp [D, T]
    rw [← pow_mul]
    have he : B * 2 = 2 * B := by omega
    rw [he]
  have hTN : T ^ 2 ≤ (N : ℝ) := by
    dsimp [T]
    rw [← pow_mul]
    have he : (2 * B) * 2 = 4 * B := by omega
    rw [he]
    exact hpolyx
  have hcard : ((realExceptionalInputs f x).card : ℝ) ≤
      ((largePowerInputs f N T).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hbound := largePowerInputs_card_le_log_sq f N T D C (by omega) hT hTN hD hDT hC hroot
  change ((largePowerInputs f N T).card : ℝ) ≤ 4 * C * (N : ℝ) * L ^ 2 / L ^ B at hbound
  change ((realExceptionalInputs f x).card : ℝ) ≤ 4 * C * (N : ℝ) / L ^ A
  calc
    _ ≤ ((largePowerInputs f N T).card : ℝ) := hcard
    _ ≤ 4 * C * (N : ℝ) * L ^ 2 / L ^ (A + 2) := hbound
    _ = 4 * C * (N : ℝ) / L ^ A := by rw [pow_add]; field_simp

/-- The real logarithm, raised to an arbitrary real power, is eventually
bounded by a fixed integral power of `1+log ⌊x⌋`.  The extra exponent absorbs
the constant lost when rounding `x` down. -/
theorem real_log_rpow_le_floor_polylog_eventually (a : ℝ) (m : ℕ) (ha : a ≤ m) :
    ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ a ≤ (1 + Real.log (⌊x⌋₊ : ℝ)) ^ (m + 1) := by
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hfloorR : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hfloor
  have hfloorlog : Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hfloorR
  filter_upwards [hfloor.eventually (eventually_ge_atTop (2 : ℕ)),
    hfloorlog.eventually (eventually_ge_atTop ((2 : ℝ) ^ m)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with x hN hlarge hlogx hx
  let N := ⌊x⌋₊
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNtwo : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNle : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxle : x ≤ 2 * (N : ℝ) := by
    have hf := Nat.lt_floor_add_one x
    change x < (N : ℝ) + 1 at hf
    linarith
  have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hNtwo
  have hlogle : Real.log x ≤ 2 * L := by
    have hl := Real.log_le_log (show 0 < x by linarith) hxle
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos.ne'] at hl
    dsimp [L]
    linarith
  have hL : 0 < L := by
    dsimp [L]
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)
    linarith
  have hlarge' : (2 : ℝ) ^ m ≤ L := by dsimp [L]; linarith
  calc
    (Real.log x) ^ a ≤ (Real.log x) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlogx ha
    _ = (Real.log x) ^ m := Real.rpow_natCast _ _
    _ ≤ (2 * L) ^ m := pow_le_pow_left₀ (by linarith) hlogle m
    _ = (2 : ℝ) ^ m * L ^ m := by rw [mul_pow]
    _ ≤ L * L ^ m := mul_le_mul_of_nonneg_right hlarge' (by positivity)
    _ = L ^ (m + 1) := by rw [pow_succ]; ring

/-- For every real logarithmic exponent, the real-cutoff exceptional set has
cardinality `O_f(x/(log x)^a)`.  One constant works for all exponents; the
starting point may depend on the exponent. -/
theorem real_card_all_real_savings_separable (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ C > (0 : ℝ), ∀ a : ℝ, ∀ᶠ x : ℝ in atTop,
      ((realExceptionalInputs f x).card : ℝ) ≤ C * x / (Real.log x) ^ a := by
  obtain ⟨K, hK, hroot⟩ := Erdos975RootMajorant975.uniform_prime_power_root_bound f hfdeg hsep
  refine ⟨4 * (K : ℝ), by positivity, ?_⟩
  intro a
  obtain ⟨m, hm⟩ := exists_nat_ge a
  have hc := real_card_of_uniform_root_bound f K (by positivity) hroot (m + 1)
  have hp := real_log_rpow_le_floor_polylog_eventually a m hm
  filter_upwards [hc, hp,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with x hcX hpX hlogx hx
  have hden : 0 < (Real.log x) ^ a := Real.rpow_pos_of_pos (by linarith) a
  have hNle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hnum : 4 * (K : ℝ) * (⌊x⌋₊ : ℝ) ≤ 4 * (K : ℝ) * x := by gcongr
  exact hcX.trans (div_le_div₀ (by positivity) hnum hden hpX)

/-- Real-cutoff, arbitrary-real-saving cardinality estimate in the exact
nonconstant irreducible case of the specification. -/
theorem real_card_all_real_savings_irreducible (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ C > (0 : ℝ), ∀ a : ℝ, ∀ᶠ x : ℝ in atTop,
      ((realExceptionalInputs f x).card : ℝ) ≤ C * x / (Real.log x) ^ a := by
  apply real_card_all_real_savings_separable f hfdeg
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- The exceptional set is a subset of the positive floor-cutoff interval. -/
theorem realExceptionalInputs_subset (f : ℤ[X]) (x : ℝ) :
    realExceptionalInputs f x ⊆ Ioc 0 ⌊x⌋₊ := by
  classical
  intro n hn
  exact (mem_filter.mp hn).1

/-- Absorb the finite-sieve constant into one further logarithm, producing
exactly the cardinal hypothesis used by the second-moment discard lemma. -/
theorem real_card_eventually_le_floor_of_root_bound (f : ℤ[X]) (C : ℝ) (hC : 0 ≤ C)
    (hroot : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ C) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ((realExceptionalInputs f x).card : ℝ) ≤
        (⌊x⌋₊ : ℝ) / (1 + Real.log (⌊x⌋₊ : ℝ)) ^ A := by
  have hcard := real_card_of_uniform_root_bound f C hC hroot (A + 1)
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hfloorR : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hfloor
  have hfloorlog : Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hfloorR
  filter_upwards [hcard, hfloorlog.eventually (eventually_ge_atTop (4 * C)),
    hfloor.eventually (eventually_ge_atTop (2 : ℕ))] with x hb hbig hN
  let N := ⌊x⌋₊
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hL : 0 < L := by dsimp [L]; linarith
  have hCL : 4 * C ≤ L := by dsimp [L]; linarith
  have hf : (4 * C) / L ≤ 1 := (div_le_one₀ hL).mpr hCL
  change ((realExceptionalInputs f x).card : ℝ) ≤ 4 * C * (N : ℝ) / L ^ (A + 1) at hb
  change ((realExceptionalInputs f x).card : ℝ) ≤ (N : ℝ) / L ^ A
  calc
    _ ≤ 4 * C * (N : ℝ) / L ^ (A + 1) := hb
    _ = (4 * C / L) * ((N : ℝ) / L ^ A) := by
      rw [pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ 1 * ((N : ℝ) / L ^ A) := by gcongr
    _ = (N : ℝ) / L ^ A := by ring

/-- The second moment discards the real-cutoff exceptional set with arbitrary
integral logarithmic saving, stated initially using the floor cutoff. -/
theorem real_weight_floor_sparse_separable (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (M : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ realExceptionalInputs f x, (tau (value f n) : ℝ)) ≤
        C * (⌊x⌋₊ : ℝ) / (1 + Real.log (⌊x⌋₊ : ℝ)) ^ M := by
  obtain ⟨K, hK, hroot⟩ := Erdos975RootMajorant975.uniform_prime_power_root_bound f hfdeg hsep
  obtain ⟨C, hC, A, hdiscard⟩ :=
    Erdos975ExceptionalSets975.discard_sparse_divisor_exceptional_set f hfdeg hsep M
  have hcard := real_card_eventually_le_floor_of_root_bound f K (by positivity) hroot A
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcard, hfloor.eventually (eventually_ge_atTop (2 : ℕ))] with x hc hN
  exact hdiscard ⌊x⌋₊ hN (realExceptionalInputs f x) (realExceptionalInputs_subset f x) hc

/-- Real-cutoff divisor weight has arbitrary real logarithmic saving. -/
theorem real_weight_sparse_separable (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (a : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ realExceptionalInputs f x, (tau (value f n) : ℝ)) ≤
        C * x / (Real.log x) ^ a := by
  obtain ⟨m, hm⟩ := exists_nat_ge a
  obtain ⟨C, hC, hbound⟩ := real_weight_floor_sparse_separable f hfdeg hsep (m + 1)
  refine ⟨C, hC, ?_⟩
  have hp := real_log_rpow_le_floor_polylog_eventually a m hm
  filter_upwards [hbound, hp,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with x hb hpX hlogx hx
  have hden : 0 < (Real.log x) ^ a := Real.rpow_pos_of_pos (by linarith) a
  have hNle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hnum : C * (⌊x⌋₊ : ℝ) ≤ C * x := by gcongr
  exact hb.trans (div_le_div₀ (by positivity) hnum hden hpX)

/-- Absorbing the constant with one extra floor-logarithm yields an
arbitrary real saving with eventual coefficient one. -/
theorem real_weight_eventually_le_real_separable (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hsep : (f.map (Int.castRingHom ℚ)).Separable) (a : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ realExceptionalInputs f x, (tau (value f n) : ℝ)) ≤
        x / (Real.log x) ^ a := by
  obtain ⟨m, hm⟩ := exists_nat_ge a
  obtain ⟨C, hC, hbound⟩ := real_weight_floor_sparse_separable f hfdeg hsep (m + 2)
  have hp := real_log_rpow_le_floor_polylog_eventually a m hm
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hfloorR : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hfloor
  have hfloorlog : Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hfloorR
  filter_upwards [hbound, hp, hfloorlog.eventually (eventually_ge_atTop C),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with x hb hpX hbig hlogx hx
  let N := ⌊x⌋₊
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hCL : C ≤ L := by dsimp [L]; linarith
  have hf : C / L ≤ 1 := (div_le_one₀ hL).mpr hCL
  have hden : 0 < (Real.log x) ^ a := Real.rpow_pos_of_pos (by linarith) a
  have hNle : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  change (Real.log x) ^ a ≤ L ^ (m + 1) at hpX
  change (∑ n ∈ realExceptionalInputs f x, (tau (value f n) : ℝ)) ≤
    C * (N : ℝ) / L ^ (m + 2) at hb
  have hfirst : (∑ n ∈ realExceptionalInputs f x, (tau (value f n) : ℝ)) ≤
      (N : ℝ) / L ^ (m + 1) := by
    calc
      _ ≤ C * (N : ℝ) / L ^ (m + 2) := hb
      _ = (C / L) * ((N : ℝ) / L ^ (m + 1)) := by
        have he : m + 2 = (m + 1) + 1 := by omega
        rw [he, pow_succ]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ 1 * ((N : ℝ) / L ^ (m + 1)) := by gcongr
      _ = (N : ℝ) / L ^ (m + 1) := one_mul _
  exact hfirst.trans (div_le_div₀ (by linarith : 0 ≤ x) hNle hden hpX)

/-- Direct real-cutoff counterpart of the specification's `σ 0` weight,
with arbitrary real logarithmic saving and eventual coefficient one. -/
theorem real_spec_weight_eventually_le_real (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (a : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ realExceptionalInputs f x, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
        x / (Real.log x) ^ a := by
  have hsep := Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr
  have hb := real_weight_eventually_le_real_separable f hfdeg hsep a
  filter_upwards [hb] with x hx
  simpa [value, tau, Nat.floor_int, ArithmeticFunction.sigma_zero_apply] using hx

/-- Negation preserves the real-cutoff exceptional set. -/
theorem realExceptionalInputs_neg (f : ℤ[X]) (x : ℝ) :
    realExceptionalInputs (-f) x = realExceptionalInputs f x := by
  classical
  ext n
  simp only [realExceptionalInputs, Polynomial.eval_neg, dvd_neg]

/-- The same real-cutoff saving holds for divisor counts of absolute integer
values, with no positivity assumption on the polynomial. -/
theorem real_abs_weight_eventually_le_real_separable (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hsep : (f.map (Int.castRingHom ℚ)).Separable) (a : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ realExceptionalInputs f x, (tau (f.eval (n : ℤ)).natAbs : ℝ)) ≤
        x / (Real.log x) ^ a := by
  have hnegdeg : (-f).natDegree ≠ 0 := by simpa only [Polynomial.natDegree_neg] using hfdeg
  have hf := real_weight_eventually_le_real_separable f hfdeg hsep (a + 1)
  have hneg := real_weight_eventually_le_real_separable (-f) hnegdeg
    (Erdos975SignedPowerDiscard975.rational_separable_neg f hsep) (a + 1)
  filter_upwards [hf, hneg,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with x hfX hnegX hlogX hx
  rw [realExceptionalInputs_neg] at hnegX
  let L : ℝ := Real.log x
  have hL : 0 < L := by dsimp [L]; linarith
  have hR : 0 < L ^ a := Real.rpow_pos_of_pos hL a
  have hsum :
      (∑ n ∈ realExceptionalInputs f x, (tau (f.eval (n : ℤ)).natAbs : ℝ)) =
        (∑ n ∈ realExceptionalInputs f x, (tau (value f n) : ℝ)) +
        (∑ n ∈ realExceptionalInputs f x, (tau (value (-f) n) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simpa only [value, Polynomial.eval_neg, Nat.cast_add] using
      congrArg (fun t : ℕ ↦ (t : ℝ))
        (Erdos975SignedPowerDiscard975.tau_natAbs_eq_two_truncations (f.eval (n : ℤ)))
  change _ ≤ x / L ^ (a + 1) at hfX hnegX
  change _ ≤ x / L ^ a
  rw [hsum]
  have hstep : (∑ n ∈ realExceptionalInputs f x, (tau (value f n) : ℝ)) +
      (∑ n ∈ realExceptionalInputs f x, (tau (value (-f) n) : ℝ)) ≤
      2 * (x / L ^ (a + 1)) := by linarith
  have hfinal : 2 * (x / L ^ (a + 1)) ≤ x / L ^ a := by
    rw [Real.rpow_add_one hL.ne']
    have hhalf : (2 : ℝ) / L ≤ 1 := (div_le_one₀ hL).mpr hlogX
    calc
      2 * (x / (L ^ a * L)) = (2 / L) * (x / L ^ a) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ 1 * (x / L ^ a) := by gcongr
      _ = x / L ^ a := one_mul _
  exact hstep.trans hfinal

/-- Signed-value real-cutoff result under the specification's irreducibility
and nonconstant-degree assumptions. -/
theorem real_abs_weight_eventually_le_real_irreducible (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (a : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ realExceptionalInputs f x, (tau (f.eval (n : ℤ)).natAbs : ℝ)) ≤
        x / (Real.log x) ^ a := by
  apply real_abs_weight_eventually_le_real_separable f hfdeg _ a
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- In particular, the total exceptional specification weight is eventually
at most `x`, and hence is `O_f(x)`. -/
theorem real_spec_exceptional_weight_le_self (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ realExceptionalInputs f x, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤ x := by
  simpa only [Real.rpow_zero, div_one] using
    real_spec_weight_eventually_le_real f hfdeg hirr 0

/-- The `O_f(x)` statement also holds with the conventional divisor count of
the absolute value at every signed integer polynomial input. -/
theorem real_abs_exceptional_weight_le_self (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ realExceptionalInputs f x, (tau (f.eval (n : ℤ)).natAbs : ℝ)) ≤ x := by
  simpa only [Real.rpow_zero, div_one] using
    real_abs_weight_eventually_le_real_irreducible f hfdeg hirr 0

/-- Explicit threshold quantifiers for both results, including the precise
real-cutoff `σ 0` weight appearing in the specification. -/
theorem real_card_and_spec_weight_explicit (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ C > (0 : ℝ),
      (∀ a : ℝ, ∃ X : ℝ, ∀ x ≥ X,
        ((realExceptionalInputs f x).card : ℝ) ≤ C * x / (Real.log x) ^ a) ∧
      (∀ a : ℝ, ∃ X : ℝ, ∀ x ≥ X,
        (∑ n ∈ realExceptionalInputs f x, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
          x / (Real.log x) ^ a) := by
  obtain ⟨C, hC, hc⟩ := real_card_all_real_savings_irreducible f hfdeg hirr
  refine ⟨C, hC, ?_, ?_⟩
  · intro a
    exact Filter.eventually_atTop.mp (hc a)
  · intro a
    exact Filter.eventually_atTop.mp (real_spec_weight_eventually_le_real f hfdeg hirr a)

/-- Exact `σ 0`/natural-floor formulation at a real cutoff, with arbitrary
real logarithmic saving in the irreducible case. -/
theorem real_spec_weight_sparse_irreducible (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (a : ℝ) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ realExceptionalInputs f x, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤
        C * x / (Real.log x) ^ a := by
  have hsep := Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr
  obtain ⟨C, hC, hbound⟩ := real_weight_sparse_separable f hfdeg hsep a
  refine ⟨C, by linarith, ?_⟩
  filter_upwards [hbound] with x hx
  simpa [value, tau, Nat.floor_int, ArithmeticFunction.sigma_zero_apply] using hx

#print axioms real_threshold_dominates_polylog
#print axioms mem_realExceptionalInputs_iff
#print axioms mem_realExceptionalInputs_natAbs_iff
#print axioms realExceptionalInputs_natCast
#print axioms realExceptionalInputs_subset_polylog
#print axioms real_card_of_uniform_root_bound
#print axioms real_log_rpow_le_floor_polylog_eventually
#print axioms real_card_all_real_savings_separable
#print axioms real_card_all_real_savings_irreducible
#print axioms realExceptionalInputs_subset
#print axioms real_card_eventually_le_floor_of_root_bound
#print axioms real_weight_floor_sparse_separable
#print axioms real_weight_sparse_separable
#print axioms real_spec_weight_sparse_irreducible
#print axioms real_weight_eventually_le_real_separable
#print axioms real_spec_weight_eventually_le_real
#print axioms realExceptionalInputs_neg
#print axioms real_abs_weight_eventually_le_real_separable
#print axioms real_abs_weight_eventually_le_real_irreducible
#print axioms real_card_and_spec_weight_explicit
#print axioms real_spec_exceptional_weight_le_self
#print axioms real_abs_exceptional_weight_le_self

end Erdos975RealPowerDiscard975
