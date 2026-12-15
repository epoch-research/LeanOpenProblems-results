import Submission.Erdos975FiniteSieveBridge975
import Submission.Erdos975RealPowerDiscard975

/-!
# Logarithmic savings for the many-distinct-prime exceptional set

The bridge uses the rounded threshold `⌊(log log N)^2⌋₊ + 1`.  We show
that the resulting power of four dominates every fixed polylogarithm, and
combine this with the polynomial-value second moment and sparse-set discard.
The input set and divisor weights use the truncated `value` of the other
modules; no positivity of polynomial values is assumed.
-/

open Polynomial Filter Finset Asymptotics
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975ManyPrimeSaving975

open Erdos975Landreau975 Erdos975WeightedSieve975
  Erdos975ExceptionalSets975 Erdos975FiniteSieveBridge975

/-- The rounded source threshold makes `4^J` eventually larger than every
fixed power of `1 + log N`. -/
theorem source_four_pow_dominates_polylog (B : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (1 + Real.log (N : ℝ)) ^ B ≤
        (4 : ℝ) ^ (⌊sourcePrimeCountLimit N⌋₊ + 1) := by
  let t : ℕ → ℝ := fun N ↦ Real.log (N : ℝ)
  let u : ℕ → ℝ := fun N ↦ Real.log (t N)
  have ht : Tendsto t atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto u atTop atTop := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop (2 : ℝ)),
    hu.eventually (eventually_ge_atTop (2 * (B : ℝ)))] with N htN huN
  let J : ℕ := ⌊sourcePrimeCountLimit N⌋₊ + 1
  have ht0 : 0 ≤ t N := by linarith
  have hu0 : 0 ≤ u N := by have := Nat.cast_nonneg (α := ℝ) B; nlinarith
  have hLpos : 0 < 1 + t N := by linarith
  have hlogL : Real.log (1 + t N) ≤ 2 * u N := by
    have hlarge : 1 + t N ≤ (t N) ^ 2 := by nlinarith
    have h := Real.log_le_log hLpos hlarge
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat, u] using h
  have hsq : 2 * (B : ℝ) * u N ≤ (u N) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr huN) hu0]
  have hJ : (u N) ^ 2 ≤ (J : ℝ) := by
    have hh := Nat.lt_floor_add_one (sourcePrimeCountLimit N)
    have hh' : sourcePrimeCountLimit N < (J : ℝ) := by
      simpa [J] using hh
    exact (show (u N) ^ 2 = sourcePrimeCountLimit N by rfl).le.trans hh'.le
  have hlog4 : 1 ≤ Real.log 4 := by
    apply (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)).mpr
    exact Real.exp_one_lt_three.le.trans (by norm_num)
  have hJlog : (J : ℝ) ≤ (J : ℝ) * Real.log 4 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (sub_nonneg.mpr hlog4)]
  change (1 + t N) ^ B ≤ (4 : ℝ) ^ J
  apply (Real.log_le_log_iff (pow_pos hLpos B) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow]
  calc
    (B : ℝ) * Real.log (1 + t N) ≤ (B : ℝ) * (2 * u N) :=
      mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg _)
    _ = 2 * (B : ℝ) * u N := by ring
    _ ≤ (u N) ^ 2 := hsq
    _ ≤ (J : ℝ) := hJ
    _ ≤ (J : ℝ) * Real.log 4 := hJlog

/-- The comparison also absorbs any prescribed real constant. -/
theorem source_four_pow_dominates_polylog_mul (B : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      C * (1 + Real.log (N : ℝ)) ^ B ≤
        (4 : ℝ) ^ (⌊sourcePrimeCountLimit N⌋₊ + 1) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [source_four_pow_dominates_polylog (B + 1),
    hlog.eventually (eventually_ge_atTop C), eventually_ge_atTop (2 : ℕ)] with N hp hc hN
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hlogN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hcL : C ≤ L := by dsimp [L]; linarith
  change C * L ^ B ≤ (4 : ℝ) ^ (⌊sourcePrimeCountLimit N⌋₊ + 1)
  calc
    _ ≤ L * L ^ B := mul_le_mul_of_nonneg_right hcL (pow_nonneg hL B)
    _ = L ^ (B + 1) := by rw [pow_succ]; ring
    _ ≤ _ := hp

/-- Little-o form of the formal dominance statement. -/
theorem polylog_isLittleO_source_four_pow (B : ℕ) :
    (fun N : ℕ ↦ (1 + Real.log (N : ℝ)) ^ B) =o[atTop]
      (fun N : ℕ ↦ (4 : ℝ) ^ (⌊sourcePrimeCountLimit N⌋₊ + 1)) := by
  apply (Asymptotics.isLittleO_iff_nat_mul_le').mpr
  intro c
  filter_upwards [source_four_pow_dominates_polylog_mul B c,
    eventually_ge_atTop (2 : ℕ)] with N h hN
  have hlogN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤
    (1 + Real.log (N : ℝ)) ^ B by positivity),
    abs_of_nonneg (show 0 ≤ (4 : ℝ) ^ (⌊sourcePrimeCountLimit N⌋₊ + 1) by positivity)] using h



/-- The dominance also holds for every real logarithmic exponent, and every
real coefficient. -/
theorem source_four_pow_dominates_real_polylog_mul (a C : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      C * (1 + Real.log (N : ℝ)) ^ a ≤
        (4 : ℝ) ^ (⌊sourcePrimeCountLimit N⌋₊ + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_ge a
  obtain ⟨k, hk⟩ := exists_nat_ge C
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [source_four_pow_dominates_polylog_mul m k,
    hlog.eventually (eventually_ge_atTop (0 : ℝ))] with N hp hlogN
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hpow : L ^ a ≤ L ^ m := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hL hm
  have hLa : 0 ≤ L ^ a := (Real.rpow_pos_of_pos (by linarith) a).le
  change (k : ℝ) * L ^ m ≤ (4 : ℝ) ^ (⌊sourcePrimeCountLimit N⌋₊ + 1) at hp
  change C * L ^ a ≤ (4 : ℝ) ^ (⌊sourcePrimeCountLimit N⌋₊ + 1)
  calc
    _ ≤ (k : ℝ) * L ^ a := mul_le_mul_of_nonneg_right hk hLa
    _ ≤ (k : ℝ) * L ^ m := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ ≤ _ := hp

/-- Formal little-o dominance for a real exponent as well. -/
theorem real_polylog_isLittleO_source_four_pow (a : ℝ) :
    (fun N : ℕ ↦ (1 + Real.log (N : ℝ)) ^ a) =o[atTop]
      (fun N : ℕ ↦ (4 : ℝ) ^ (⌊sourcePrimeCountLimit N⌋₊ + 1)) := by
  apply (Asymptotics.isLittleO_iff_nat_mul_le').mpr
  intro k
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [source_four_pow_dominates_real_polylog_mul a k,
    hlog.eventually (eventually_ge_atTop (0 : ℝ))] with N h hlogN
  have hLa : 0 ≤ (1 + Real.log (N : ℝ)) ^ a :=
    (Real.rpow_pos_of_pos (by linarith) a).le
  simpa only [Real.norm_eq_abs, abs_of_nonneg hLa,
    abs_of_nonneg (show 0 ≤ (4 : ℝ) ^ (⌊sourcePrimeCountLimit N⌋₊ + 1) by positivity)] using h

/-- No input outside `1..N` is in the many-prime exceptional set. -/
theorem manyPrimeInputs_subset_Ioc (f : ℤ[X]) (N J : ℕ) :
    manyPrimeInputs f N J ⊆ Ioc 0 N := by
  intro n hn
  exact (Finset.mem_filter.mp hn).1


/-- The truncation used by the specification vanishes exactly at nonpositive
integer values (and not merely at polynomial zeros). -/
theorem value_eq_zero_iff_eval_nonpos (f : ℤ[X]) (n : ℕ) :
    value f n = 0 ↔ f.eval (n : ℤ) ≤ 0 := by
  exact Int.toNat_eq_zero

/-- At a nonnegative integer value, truncation agrees with absolute value. -/
theorem value_eq_natAbs_of_eval_nonneg (f : ℤ[X]) (n : ℕ)
    (h : 0 ≤ f.eval (n : ℤ)) : value f n = (f.eval (n : ℤ)).natAbs := by
  apply Int.natCast_inj.mp
  exact (Int.toNat_of_nonneg h).trans (Int.natAbs_of_nonneg h).symm

/-- Membership with all endpoint and sign conditions explicit.  Negative and
zero values are not silently reinterpreted as absolute values. -/
theorem mem_manyPrimeInputs_iff (f : ℤ[X]) (N J n : ℕ) :
    n ∈ manyPrimeInputs f N J ↔
      1 ≤ n ∧ n ≤ N ∧ 0 < f.eval (n : ℤ) ∧
        J ≤ (f.eval (n : ℤ)).natAbs.primeFactors.card := by
  classical
  constructor
  · intro hn
    obtain ⟨hnI, hv, hJ⟩ := Finset.mem_filter.mp hn
    have hn' := Finset.mem_Ioc.mp hnI
    have hpos : 0 < f.eval (n : ℤ) := by
      by_contra hh
      have hzero := (value_eq_zero_iff_eval_nonpos f n).mpr (by omega)
      exact hv hzero
    have heq := value_eq_natAbs_of_eval_nonneg f n hpos.le
    rw [heq] at hJ
    exact ⟨by omega, hn'.2, hpos, hJ⟩
  · rintro ⟨hn0, hnN, hp, hJ⟩
    have hv : value f n ≠ 0 := by
      intro hzero
      have hh := (value_eq_zero_iff_eval_nonpos f n).mp hzero
      omega
    have heq := value_eq_natAbs_of_eval_nonneg f n hp.le
    rw [← heq] at hJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hnN⟩, hv, hJ⟩

/-- The cutoff `N = 0` gives the empty set, for every threshold. -/
theorem manyPrimeInputs_zero_cutoff (f : ℤ[X]) (J : ℕ) :
    manyPrimeInputs f 0 J = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro n hn
  have h := (mem_manyPrimeInputs_iff f 0 J n).mp hn
  omega

/-- The input zero is always excluded by the `Ioc 0 N` convention. -/
theorem zero_not_mem_manyPrimeInputs (f : ℤ[X]) (N J : ℕ) :
    0 ∉ manyPrimeInputs f N J := by
  intro hn
  have h := (mem_manyPrimeInputs_iff f N J 0).mp hn
  omega


/-- A real cutoff below one has empty natural input range, including all
negative cutoffs. -/
theorem manyPrimeInputs_floor_cutoff_eq_empty (f : ℤ[X]) (x : ℝ) (J : ℕ)
    (hx : x < 1) : manyPrimeInputs f ⌊x⌋₊ J = ∅ := by
  rw [(Nat.floor_eq_zero).mpr hx, manyPrimeInputs_zero_cutoff]

/-- The real-floor formulation at a natural cutoff agrees exactly with the
bridge's original set and original rounded source threshold. -/
theorem manyPrimeInputs_floor_natCast (f : ℤ[X]) (N : ℕ) :
    manyPrimeInputs f ⌊(N : ℝ)⌋₊ (⌊sourcePrimeCountLimit ⌊(N : ℝ)⌋₊⌋₊ + 1) =
      manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1) := by
  simp

/-- Zero and negative polynomial values are outside the set, and their
specification divisor weight is also zero. -/
theorem nonpositive_value_no_exception_or_weight (f : ℤ[X]) (N J n : ℕ)
    (h : f.eval (n : ℤ) ≤ 0) :
    n ∉ manyPrimeInputs f N J ∧ tau (value f n) = 0 := by
  have hv := (value_eq_zero_iff_eval_nonpos f n).mpr h
  refine ⟨?_, ?_⟩
  · intro hn
    exact (Finset.mem_filter.mp hn).2.1 hv
  · simp [hv, tau]

/-- On the set actually discarded, the specification weight is also the
usual divisor count of the integer absolute value. -/
theorem manyPrimeInputs_sum_tau_value_eq_abs (f : ℤ[X]) (N J : ℕ) :
    (∑ n ∈ manyPrimeInputs f N J, (tau (value f n) : ℝ)) =
      ∑ n ∈ manyPrimeInputs f N J, (tau (f.eval (n : ℤ)).natAbs : ℝ) := by
  apply Finset.sum_congr rfl
  intro n hn
  have hp := (mem_manyPrimeInputs_iff f N J n).mp hn
  rw [value_eq_natAbs_of_eval_nonneg f n hp.2.2.1.le]

/-- The exact coefficient-one sparse-set hypothesis holds with an arbitrary
fixed logarithmic exponent.  The polynomial may have negative or zero values. -/
theorem many_prime_card_eventually_le_separable (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (R : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)).card : ℝ) ≤
        (N : ℝ) / (1 + Real.log (N : ℝ)) ^ R := by
  obtain ⟨C, hC, K, hmoment⟩ := many_prime_inputs_second_moment_bound f hfdeg hsep
  filter_upwards [source_four_pow_dominates_polylog_mul (K + R) C,
    eventually_ge_atTop (2 : ℕ)] with N hthreshold hN
  let L : ℝ := 1 + Real.log (N : ℝ)
  let J : ℕ := ⌊sourcePrimeCountLimit N⌋₊ + 1
  let s : Finset ℕ := manyPrimeInputs f N J
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hL : 0 < L := by dsimp [L]; linarith
  have hthreshold' : C * L ^ (K + R) ≤ (4 : ℝ) ^ J := hthreshold
  have hm : (s.card : ℝ) * (4 : ℝ) ^ J ≤ C * (N : ℝ) * L ^ K :=
    hmoment N hN J
  have hb : (C * L ^ K) * ((s.card : ℝ) * L ^ R) ≤
      (C * L ^ K) * (N : ℝ) := by
    calc
      _ = (s.card : ℝ) * (C * L ^ (K + R)) := by rw [pow_add]; ring
      _ ≤ (s.card : ℝ) * (4 : ℝ) ^ J :=
        mul_le_mul_of_nonneg_left hthreshold' (Nat.cast_nonneg _)
      _ ≤ C * (N : ℝ) * L ^ K := hm
      _ = _ := by ring
  have hc : (s.card : ℝ) * L ^ R ≤ (N : ℝ) :=
    (mul_le_mul_iff_of_pos_left (mul_pos hC (pow_pos hL K))).mp hb
  change (s.card : ℝ) ≤ (N : ℝ) / L ^ R
  exact (le_div_iff₀ (pow_pos hL R)).mpr hc

/-- The corresponding statement for every nonconstant irreducible polynomial. -/
theorem many_prime_card_eventually_le_irreducible (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (R : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)).card : ℝ) ≤
        (N : ℝ) / (1 + Real.log (N : ℝ)) ^ R := by
  apply many_prime_card_eventually_le_separable f hfdeg _ R
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- Sparse-set removal gives an arbitrarily large logarithmic saving for the
first divisor moment. -/
theorem many_prime_weighted_sparse_separable (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (M : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (tau (value f n) : ℝ)) ≤
        C * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  obtain ⟨C, hC, R, hdiscard⟩ :=
    discard_sparse_divisor_exceptional_set f hfdeg hsep M
  refine ⟨C, hC, ?_⟩
  filter_upwards [many_prime_card_eventually_le_separable f hfdeg hsep R,
    eventually_ge_atTop (2 : ℕ)] with N hcard hN
  exact hdiscard N hN _ (manyPrimeInputs_subset_Ioc f N _) hcard

/-- The irreducible version of the quantitative divisor-mass bound. -/
theorem many_prime_weighted_sparse_irreducible (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (M : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (tau (value f n) : ℝ)) ≤
        C * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  apply many_prime_weighted_sparse_separable f hfdeg _ M
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- The implicit constant in the preceding estimate can be absorbed into one
additional logarithm, so coefficient one works at every prescribed exponent. -/
theorem many_prime_weight_eventually_le_separable (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (tau (value f n) : ℝ)) ≤
        (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  obtain ⟨C, hC, hbound⟩ := many_prime_weighted_sparse_separable f hfdeg hsep (M + 1)
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hbound, hlog.eventually (eventually_ge_atTop C),
    eventually_ge_atTop (2 : ℕ)] with N hb hbig hN
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hlogN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hL : 0 < L := by dsimp [L]; linarith
  have hCL : C ≤ L := by dsimp [L]; linarith
  have hf : C / L ≤ 1 := (div_le_one₀ hL).mpr hCL
  change _ ≤ C * (N : ℝ) / L ^ (M + 1) at hb
  change _ ≤ (N : ℝ) / L ^ M
  calc
    _ ≤ C * (N : ℝ) / L ^ (M + 1) := hb
    _ = (C / L) * ((N : ℝ) / L ^ M) := by
      rw [pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ 1 * ((N : ℝ) / L ^ M) := by gcongr
    _ = (N : ℝ) / L ^ M := by ring

/-- Coefficient-one logarithmic savings for irreducible polynomials. -/
theorem many_prime_weight_eventually_le_irreducible (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (tau (value f n) : ℝ)) ≤
        (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  apply many_prime_weight_eventually_le_separable f hfdeg _ M
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- In particular the exceptional divisor mass is eventually at most `N`. -/
theorem many_prime_weight_eventually_le_N (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (tau (value f n) : ℝ)) ≤ (N : ℝ) := by
  simpa using many_prime_weight_eventually_le_irreducible f hfdeg hirr 0


/-- An arbitrary family of nonnegative quantities with coefficient-one bounds
at every integral polylogarithmic exponent is little-o at every real logarithmic
exponent.  This is a useful quantitative formulation of absorbing one extra
logarithm. -/
theorem isLittleO_log_rpow_of_polylog_bounds (g : ℕ → ℝ)
    (hg : ∀ N, 0 ≤ g N)
    (hbound : ∀ M : ℕ, ∀ᶠ N : ℕ in atTop,
      g N ≤ (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M) (a : ℝ) :
    g =o[atTop] (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ a) := by
  obtain ⟨m, hm⟩ := exists_nat_ge a
  apply (Asymptotics.isLittleO_iff_nat_mul_le').mpr
  intro k
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpoly := Erdos975PowerDiscard975.log_rpow_le_polylog_natpow_eventually a m hm
  filter_upwards [hbound (m + 1), hpoly,
    hlog.eventually (eventually_ge_atTop (k : ℝ)),
    hlog.eventually (eventually_ge_atTop (1 : ℝ))] with N hb hp hk hlogN
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hkL : (k : ℝ) ≤ L := by dsimp [L]; linarith
  have hden : 0 < (Real.log (N : ℝ)) ^ a :=
    Real.rpow_pos_of_pos (by linarith) a
  change g N ≤ (N : ℝ) / L ^ (m + 1) at hb
  change (Real.log (N : ℝ)) ^ a ≤ L ^ m at hp
  rw [Real.norm_eq_abs, abs_of_nonneg (hg N), Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden.le)]
  calc
    (k : ℝ) * g N ≤ L * g N := mul_le_mul_of_nonneg_right hkL (hg N)
    _ ≤ L * ((N : ℝ) / L ^ (m + 1)) := mul_le_mul_of_nonneg_left hb hL.le
    _ = (N : ℝ) / L ^ m := by rw [pow_succ]; field_simp
    _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ a :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden hp

/-- The many-prime count is little-o of `N/(log N)^a` for every real `a`,
without assuming positivity of any polynomial value. -/
theorem many_prime_card_isLittleO_real_separable (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (a : ℝ) :
    (fun N : ℕ ↦ ((manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)).card : ℝ))
      =o[atTop] (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ a) := by
  apply isLittleO_log_rpow_of_polylog_bounds _ (by intro N; positivity) _ a
  intro M
  exact many_prime_card_eventually_le_separable f hfdeg hsep M

/-- Little-o cardinality saving for the nonconstant irreducible case. -/
theorem many_prime_card_isLittleO_real (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (a : ℝ) :
    (fun N : ℕ ↦ ((manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)).card : ℝ))
      =o[atTop] (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ a) := by
  apply many_prime_card_isLittleO_real_separable f hfdeg _ a
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- The literal natural-exponent form of the requested cardinality little-o. -/
theorem many_prime_card_isLittleO (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (M : ℕ) :
    (fun N : ℕ ↦ ((manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)).card : ℝ))
      =o[atTop] (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ M) := by
  simpa only [Real.rpow_natCast] using many_prime_card_isLittleO_real f hfdeg hirr M

/-- The weighted divisor sum is in fact also little-o of every real power of
`log N` times `N`, not merely big-O. -/
theorem many_prime_weight_isLittleO_real_separable (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (a : ℝ) :
    (fun N : ℕ ↦ ∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
      (tau (value f n) : ℝ)) =o[atTop]
      (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ a) := by
  apply isLittleO_log_rpow_of_polylog_bounds _ _ _ a
  · intro N
    exact Finset.sum_nonneg (by intro n hn; positivity)
  · intro M
    exact many_prime_weight_eventually_le_separable f hfdeg hsep M

/-- Little-o divisor-mass saving for every nonconstant irreducible polynomial
and every real exponent. -/
theorem many_prime_weight_isLittleO_real (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (a : ℝ) :
    (fun N : ℕ ↦ ∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
      (tau (value f n) : ℝ)) =o[atTop]
      (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ a) := by
  apply many_prime_weight_isLittleO_real_separable f hfdeg _ a
  exact Erdos975GoodPrimes.rational_separable_of_primitive_irreducible
    f (hirr.isPrimitive hfdeg) hirr

/-- The requested natural-exponent big-O divisor-mass estimate. -/
theorem many_prime_weight_isBigO (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (M : ℕ) :
    (fun N : ℕ ↦ ∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
      (tau (value f n) : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ M) := by
  simpa only [Real.rpow_natCast] using
    (many_prime_weight_isLittleO_real f hfdeg hirr (M : ℝ)).isBigO


/-- For nonnegative functions, little-o gives an eventual coefficient-one
pointwise bound. -/
theorem eventually_le_of_nonneg_isLittleO (g h : ℕ → ℝ)
    (hg : ∀ N, 0 ≤ g N) (hh : ∀ N, 0 ≤ h N) (ho : g =o[atTop] h) :
    ∀ᶠ N : ℕ in atTop, g N ≤ h N := by
  filter_upwards [ho.bound zero_lt_one] with N hb
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hg N), abs_of_nonneg (hh N), one_mul] using hb

/-- The little-o cardinality bound gives coefficient one for every real
logarithmic exponent. -/
theorem many_prime_card_eventually_le_real (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (a : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      ((manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)).card : ℝ) ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ a := by
  apply eventually_le_of_nonneg_isLittleO _ _ (by intro N; positivity)
    (by intro N; positivity)
  exact many_prime_card_isLittleO_real f hfdeg hirr a

/-- Strong pointwise form of the requested divisor-mass bound, for every real
logarithmic exponent and with coefficient one. -/
theorem many_prime_weight_eventually_le_real (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (a : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (tau (value f n) : ℝ)) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ a := by
  exact eventually_le_of_nonneg_isLittleO _ _
    (by intro N; exact Finset.sum_nonneg (by intro n hn; positivity))
    (by intro N; positivity) (many_prime_weight_isLittleO_real f hfdeg hirr a)

/-- The weight agrees exactly with the `σ 0` and integer natural-floor
convention in the specification, including at nonpositive values. -/
theorem manyPrimeInputs_sum_tau_eq_spec (f : ℤ[X]) (N J : ℕ) :
    (∑ n ∈ manyPrimeInputs f N J, (tau (value f n) : ℝ)) =
      ∑ n ∈ manyPrimeInputs f N J, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) := by
  simp [value, tau, Nat.floor_int, ArithmeticFunction.sigma_zero_apply]

/-- The literal specification weight enjoys the same arbitrary real saving. -/
theorem many_prime_spec_weight_eventually_le_real (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (a : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ a := by
  filter_upwards [many_prime_weight_eventually_le_real f hfdeg hirr a] with N hN
  simpa only [← manyPrimeInputs_sum_tau_eq_spec] using hN

/-- In particular, the exceptional specification weight is eventually at most
`N`, with no eventual-positivity assumption on `f`. -/
theorem many_prime_spec_weight_eventually_le_N (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤ (N : ℝ) := by
  filter_upwards [many_prime_weight_eventually_le_N f hfdeg hirr] with N hN
  simpa only [← manyPrimeInputs_sum_tau_eq_spec] using hN

/-- On this set the same bound holds if the integer value is explicitly
written with `natAbs`; the membership lemma records the positivity that makes
this valid. -/
theorem many_prime_abs_weight_eventually_le_real (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (a : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (tau (f.eval (n : ℤ)).natAbs : ℝ)) ≤
          (N : ℝ) / (Real.log (N : ℝ)) ^ a := by
  filter_upwards [many_prime_weight_eventually_le_real f hfdeg hirr a] with N hN
  simpa only [← manyPrimeInputs_sum_tau_value_eq_abs] using hN


/-- Transport the arbitrary polylogarithmic bounds to real cutoffs.  The set
at real `x` is evaluated at exactly the integer cutoff `⌊x⌋₊`, as in the
specification; the comparison accounts for the floor in both logarithms. -/
theorem real_floor_isLittleO_log_rpow_of_polylog_bounds (g : ℕ → ℝ)
    (hg : ∀ N, 0 ≤ g N)
    (hbound : ∀ M : ℕ, ∀ᶠ N : ℕ in atTop,
      g N ≤ (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M) (a : ℝ) :
    (fun x : ℝ ↦ g ⌊x⌋₊) =o[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ a) := by
  obtain ⟨m, hm⟩ := exists_nat_ge a
  apply (Asymptotics.isLittleO_iff_nat_mul_le').mpr
  intro k
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hfloorlog : Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp hfloor
  have hpoly := Erdos975RealPowerDiscard975.real_log_rpow_le_floor_polylog_eventually a m hm
  filter_upwards [hfloor.eventually (hbound (m + 2)), hpoly,
    hfloorlog.eventually (eventually_ge_atTop (k : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (0 : ℝ)] with x hb hp hk hlogx hx
  let L : ℝ := 1 + Real.log (⌊x⌋₊ : ℝ)
  have hL : 0 < L := by
    dsimp [L]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have hkL : (k : ℝ) ≤ L := by dsimp [L]; linarith
  have hden : 0 < (Real.log x) ^ a := Real.rpow_pos_of_pos (by linarith) a
  have hfloorx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  change g ⌊x⌋₊ ≤ (⌊x⌋₊ : ℝ) / L ^ (m + 2) at hb
  change (Real.log x) ^ a ≤ L ^ (m + 1) at hp
  rw [Real.norm_eq_abs, abs_of_nonneg (hg _), Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hx hden.le)]
  calc
    (k : ℝ) * g ⌊x⌋₊ ≤ L * g ⌊x⌋₊ := mul_le_mul_of_nonneg_right hkL (hg _)
    _ ≤ L * ((⌊x⌋₊ : ℝ) / L ^ (m + 2)) := mul_le_mul_of_nonneg_left hb hL.le
    _ = (⌊x⌋₊ : ℝ) / L ^ (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      field_simp
    _ ≤ x / L ^ (m + 1) := div_le_div_of_nonneg_right hfloorx (by positivity)
    _ ≤ x / (Real.log x) ^ a := div_le_div_of_nonneg_left hx hden hp

/-- Real-cutoff little-o cardinality, with the bridge threshold evaluated at
the natural floor of the cutoff. -/
theorem many_prime_floor_card_isLittleO_real (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (a : ℝ) :
    (fun x : ℝ ↦ ((manyPrimeInputs f ⌊x⌋₊
      (⌊sourcePrimeCountLimit ⌊x⌋₊⌋₊ + 1)).card : ℝ)) =o[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ a) := by
  apply real_floor_isLittleO_log_rpow_of_polylog_bounds
    (fun N : ℕ ↦ ((manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)).card : ℝ))
    (by intro N; positivity) _ a
  intro M
  exact many_prime_card_eventually_le_irreducible f hfdeg hirr M

/-- The real-cutoff weighted sum is little-o as well, with no change to the
bridge's rounded threshold. -/
theorem many_prime_floor_weight_isLittleO_real (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (a : ℝ) :
    (fun x : ℝ ↦ ∑ n ∈ manyPrimeInputs f ⌊x⌋₊
      (⌊sourcePrimeCountLimit ⌊x⌋₊⌋₊ + 1), (tau (value f n) : ℝ)) =o[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ a) := by
  apply real_floor_isLittleO_log_rpow_of_polylog_bounds
    (fun N : ℕ ↦ ∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
      (tau (value f n) : ℝ)) _ _ a
  · intro N
    exact Finset.sum_nonneg (by intro n hn; positivity)
  · intro M
    exact many_prime_weight_eventually_le_irreducible f hfdeg hirr M

/-- Real-cutoff divisor mass bound with coefficient one. -/
theorem many_prime_floor_weight_eventually_le_real (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) (a : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ manyPrimeInputs f ⌊x⌋₊ (⌊sourcePrimeCountLimit ⌊x⌋₊⌋₊ + 1),
        (tau (value f n) : ℝ)) ≤ x / (Real.log x) ^ a := by
  filter_upwards [(many_prime_floor_weight_isLittleO_real f hfdeg hirr a).bound zero_lt_one,
    eventually_ge_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hb hx hlogx
  have hsum : 0 ≤ ∑ n ∈ manyPrimeInputs f ⌊x⌋₊
      (⌊sourcePrimeCountLimit ⌊x⌋₊⌋₊ + 1), (tau (value f n) : ℝ) :=
    Finset.sum_nonneg (by intro n hn; positivity)
  have ht : 0 ≤ x / (Real.log x) ^ a :=
    div_nonneg hx (Real.rpow_pos_of_pos (by linarith) a).le
  simpa only [Real.norm_eq_abs, abs_of_nonneg hsum, abs_of_nonneg ht, one_mul] using hb

/-- In the exact specification notation, the real-floor exceptional weight is
at most the real cutoff eventually. -/
theorem many_prime_floor_spec_weight_eventually_le_x (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ manyPrimeInputs f ⌊x⌋₊ (⌊sourcePrimeCountLimit ⌊x⌋₊⌋₊ + 1),
        (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤ x := by
  filter_upwards [many_prime_floor_weight_eventually_le_real f hfdeg hirr 0] with x h
  simpa only [← manyPrimeInputs_sum_tau_eq_spec, Real.rpow_zero, div_one] using h


/-- The unrounded prime-count threshold itself tends to infinity. -/
theorem sourcePrimeCountLimit_tendsto_atTop :
    Tendsto sourcePrimeCountLimit atTop atTop := by
  have hloglog : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp hloglog

/-- Constant polynomials require no moment estimate: their fixed number of
prime factors is eventually below the growing source threshold.  This also
covers the zero polynomial and negative constants. -/
theorem many_prime_eventually_empty_of_natDegree_eq_zero (f : ℤ[X])
    (hf : f.natDegree = 0) :
    ∀ᶠ N : ℕ in atTop,
      manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1) = ∅ := by
  have hv : ∀ n : ℕ, value f n = value f 0 := by
    intro n
    rw [Polynomial.eq_C_of_natDegree_eq_zero hf]
    simp [value]
  let P : ℕ := (value f 0).primeFactors.card
  filter_upwards [sourcePrimeCountLimit_tendsto_atTop.eventually
    (eventually_ge_atTop (P : ℝ))] with N hN
  have hP : P ≤ ⌊sourcePrimeCountLimit N⌋₊ := Nat.le_floor hN
  apply Finset.eq_empty_of_forall_notMem
  intro n hn
  have hj := (Finset.mem_filter.mp hn).2.2
  rw [hv n] at hj
  change ⌊sourcePrimeCountLimit N⌋₊ + 1 ≤ P at hj
  omega

/-- The count bound does not actually need a nonconstant-degree assumption:
the constant irreducible case is eventually empty. -/
theorem many_prime_card_eventually_le_all_irreducible (f : ℤ[X])
    (hirr : Irreducible f) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)).card : ℝ) ≤
        (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  by_cases hf : f.natDegree = 0
  · filter_upwards [many_prime_eventually_empty_of_natDegree_eq_zero f hf] with N he
    simp only [he, Finset.card_empty, Nat.cast_zero]
    positivity
  · exact many_prime_card_eventually_le_irreducible f hf hirr M

/-- The weighted bound likewise includes constant irreducibles. -/
theorem many_prime_weight_eventually_le_all_irreducible (f : ℤ[X])
    (hirr : Irreducible f) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (tau (value f n) : ℝ)) ≤
          (N : ℝ) / (1 + Real.log (N : ℝ)) ^ M := by
  by_cases hf : f.natDegree = 0
  · filter_upwards [many_prime_eventually_empty_of_natDegree_eq_zero f hf] with N he
    simp only [he, Finset.sum_empty]
    positivity
  · exact many_prime_weight_eventually_le_irreducible f hf hirr M

/-- Full irreducible cardinality little-o, including degree-zero cases. -/
theorem many_prime_card_isLittleO_all_irreducible (f : ℤ[X])
    (hirr : Irreducible f) (a : ℝ) :
    (fun N : ℕ ↦ ((manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)).card : ℝ))
      =o[atTop] (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ a) := by
  apply isLittleO_log_rpow_of_polylog_bounds _ (by intro N; positivity) _ a
  intro M
  exact many_prime_card_eventually_le_all_irreducible f hirr M

/-- Full irreducible weighted little-o, including degree-zero cases. -/
theorem many_prime_weight_isLittleO_all_irreducible (f : ℤ[X])
    (hirr : Irreducible f) (a : ℝ) :
    (fun N : ℕ ↦ ∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
      (tau (value f n) : ℝ)) =o[atTop]
        (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ a) := by
  apply isLittleO_log_rpow_of_polylog_bounds _ _ _ a
  · intro N
    exact Finset.sum_nonneg (by intro n hn; positivity)
  · intro M
    exact many_prime_weight_eventually_le_all_irreducible f hirr M

/-- In particular, the weight is at most `N` eventually for all irreducible
polynomials, constant or nonconstant. -/
theorem many_prime_weight_eventually_le_N_all_irreducible (f : ℤ[X])
    (hirr : Irreducible f) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (tau (value f n) : ℝ)) ≤ (N : ℝ) := by
  simpa using many_prime_weight_eventually_le_all_irreducible f hirr 0


/-- Natural-exponent form of the little-o count without a degree hypothesis. -/
theorem many_prime_card_isLittleO_nat_all_irreducible (f : ℤ[X])
    (hirr : Irreducible f) (M : ℕ) :
    (fun N : ℕ ↦ ((manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1)).card : ℝ))
      =o[atTop] (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ M) := by
  simpa only [Real.rpow_natCast] using many_prime_card_isLittleO_all_irreducible f hirr M

/-- Natural-exponent big-O of the weighted mass without a degree hypothesis. -/
theorem many_prime_weight_isBigO_all_irreducible (f : ℤ[X])
    (hirr : Irreducible f) (M : ℕ) :
    (fun N : ℕ ↦ ∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
      (tau (value f n) : ℝ)) =O[atTop]
        (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ M) := by
  simpa only [Real.rpow_natCast] using
    (many_prime_weight_isLittleO_all_irreducible f hirr (M : ℝ)).isBigO

/-- The coefficient-one `N` bound in the specification's exact notation,
even when the irreducible polynomial is constant. -/
theorem many_prime_spec_weight_eventually_le_N_all_irreducible (f : ℤ[X])
    (hirr : Irreducible f) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ manyPrimeInputs f N (⌊sourcePrimeCountLimit N⌋₊ + 1),
        (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) ≤ (N : ℝ) := by
  filter_upwards [many_prime_weight_eventually_le_N_all_irreducible f hirr] with N hN
  simpa only [← manyPrimeInputs_sum_tau_eq_spec] using hN

#print axioms source_four_pow_dominates_polylog
#print axioms source_four_pow_dominates_polylog_mul
#print axioms polylog_isLittleO_source_four_pow
#print axioms source_four_pow_dominates_real_polylog_mul
#print axioms real_polylog_isLittleO_source_four_pow

#print axioms manyPrimeInputs_subset_Ioc
#print axioms value_eq_zero_iff_eval_nonpos
#print axioms value_eq_natAbs_of_eval_nonneg
#print axioms mem_manyPrimeInputs_iff
#print axioms manyPrimeInputs_zero_cutoff
#print axioms zero_not_mem_manyPrimeInputs
#print axioms manyPrimeInputs_floor_cutoff_eq_empty
#print axioms manyPrimeInputs_floor_natCast
#print axioms nonpositive_value_no_exception_or_weight
#print axioms manyPrimeInputs_sum_tau_value_eq_abs
#print axioms many_prime_card_eventually_le_separable
#print axioms many_prime_card_eventually_le_irreducible
#print axioms many_prime_weighted_sparse_separable
#print axioms many_prime_weighted_sparse_irreducible
#print axioms many_prime_weight_eventually_le_separable
#print axioms many_prime_weight_eventually_le_irreducible
#print axioms many_prime_weight_eventually_le_N

#print axioms isLittleO_log_rpow_of_polylog_bounds
#print axioms many_prime_card_isLittleO_real_separable
#print axioms many_prime_card_isLittleO_real
#print axioms many_prime_card_isLittleO
#print axioms many_prime_weight_isLittleO_real_separable
#print axioms many_prime_weight_isLittleO_real
#print axioms many_prime_weight_isBigO

#print axioms eventually_le_of_nonneg_isLittleO
#print axioms many_prime_card_eventually_le_real
#print axioms many_prime_weight_eventually_le_real
#print axioms manyPrimeInputs_sum_tau_eq_spec
#print axioms many_prime_spec_weight_eventually_le_real
#print axioms many_prime_spec_weight_eventually_le_N
#print axioms many_prime_abs_weight_eventually_le_real

#print axioms real_floor_isLittleO_log_rpow_of_polylog_bounds
#print axioms many_prime_floor_card_isLittleO_real
#print axioms many_prime_floor_weight_isLittleO_real
#print axioms many_prime_floor_weight_eventually_le_real
#print axioms many_prime_floor_spec_weight_eventually_le_x

#print axioms sourcePrimeCountLimit_tendsto_atTop
#print axioms many_prime_eventually_empty_of_natDegree_eq_zero
#print axioms many_prime_card_eventually_le_all_irreducible
#print axioms many_prime_weight_eventually_le_all_irreducible
#print axioms many_prime_card_isLittleO_all_irreducible
#print axioms many_prime_weight_isLittleO_all_irreducible
#print axioms many_prime_weight_eventually_le_N_all_irreducible

#print axioms many_prime_card_isLittleO_nat_all_irreducible
#print axioms many_prime_weight_isBigO_all_irreducible
#print axioms many_prime_spec_weight_eventually_le_N_all_irreducible

end Erdos975ManyPrimeSaving975
