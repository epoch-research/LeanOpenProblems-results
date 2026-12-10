import Submission.Proof.Profile4.MertensBase

/-!
# Prime mass in logarithmic coordinates

Removing the higher prime powers from the von Mangoldt estimate costs a bounded amount.
The resulting discrepancy estimate is uniform even for short shells and at prime endpoints.
`prime_log_mass_discrepancy` gives the closed-prefix estimate and
`prime_log_mass_shell_discrepancy` allows either convention at each end of a shell.

Abel summation gives the reciprocal-prime estimate `prime_reciprocal_mertens`. Applying the same
argument to the weights `-log (1 - 1/p)` proves `mertens_euler_product` with its `O(1/u²)` error:
their log-weighted difference from `1/p` is dominated by the summable `2 log(p)/p²`.
The product `V u` always uses the **strict** endpoint.
-/

noncomputable section

namespace Profile4

open Real
open scoped BigOperators ArithmeticFunction

/-- The convergent majorant used for higher powers and for the Euler factors.
The terms at `0` and `1` are zero. -/
theorem summable_log_nat_div_sq : Summable fun n : ℕ => log n / (n : ℝ) ^ 2 := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left 2
  refine h.of_nonneg_of_le (fun n => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) ?_
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ (sq_pos_of_pos hn')]
  calc
    log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := log_natCast_le_rpow_div n one_half_pos
    _ = 2 * (n : ℝ) ^ (-(3 / 2) : ℝ) * (n : ℝ) ^ 2 := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hn']
      norm_num
      ring

private def higherPowerTerm (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n

private lemma higherPowerTerm_nonneg (n : ℕ) : 0 ≤ higherPowerTerm n := by
  unfold higherPowerTerm
  positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]

private lemma summable_higherPowerTerm : Summable higherPowerTerm := by
  -- Modulo one the residue-class restriction in mathlib's prime-power estimate is vacuous.
  apply (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).congr
  intro n
  simp [higherPowerTerm, ArithmeticFunction.vonMangoldt.residueClass,
    show (n : ZMod 1) = 0 from Subsingleton.elim _ _]

/-- Summing first over the exponents `k ≥ 2` costs at most two times the square term. -/
private lemma higherPowerTotal_le :
    ∑' n, higherPowerTerm n ≤ 2 * ∑' n : ℕ, log n / (n : ℝ) ^ 2 := by
  have hs : Function.support higherPowerTerm ⊆ {n | IsPrimePow n} := by
    intro n hn
    contrapose! hn
    simp [Function.mem_support, higherPowerTerm, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
  have hgeom (p : Nat.Primes) : (∑' k : ℕ, higherPowerTerm (p ^ (k + 2))) =
      log p / (p : ℝ) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hp : 1 < (p : ℝ) := by exact_mod_cast p.property.one_lt
    have hp0 : 0 < (p : ℝ) := by linarith
    rw [← tsum_geometric_of_lt_one (inv_nonneg.mpr hp0.le) ((inv_lt_one₀ hp0).2 hp),
      ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [higherPowerTerm, Nat.Prime.not_prime_pow (show 2 ≤ k + 2 by omega), if_false,
      ArithmeticFunction.vonMangoldt_apply_pow (show k + 2 ≠ 0 by omega),
      ArithmeticFunction.vonMangoldt_apply_prime p.property, Nat.cast_pow]
    rw [pow_add, inv_pow]
    ring
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers summable_higherPowerTerm hs]
  have hzero (p : Nat.Primes) : higherPowerTerm p = 0 := by simp [higherPowerTerm, p.property]
  simp only [hzero, tsum_zero, zero_add, hgeom]
  let f : Nat.Primes → ℝ := fun p => log p / (p : ℝ) ^ 2
  have hf : Summable f := summable_log_nat_div_sq.subtype Nat.Prime
  have hbound (p : Nat.Primes) : f p * (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 * f p := by
    have hp : 2 ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by simpa [one_div] using inv_anti₀ zero_lt_two hp
    have hden : 0 < 1 - (p : ℝ)⁻¹ := by linarith
    have hle : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := (inv_le_comm₀ hden zero_lt_two).2 (by linarith)
    calc
      _ ≤ f p * 2 := mul_le_mul_of_nonneg_left hle (div_nonneg (log_natCast_nonneg _) (sq_nonneg _))
      _ = _ := mul_comm _ _
  have hfg : Summable fun p : Nat.Primes => f p * (1 - (p : ℝ)⁻¹)⁻¹ := by
    apply (hf.mul_left 2).of_nonneg_of_le _ hbound
    intro p
    have hp : 1 < (p : ℝ) := by exact_mod_cast p.property.one_lt
    have := (inv_lt_one₀ (by linarith : 0 < (p : ℝ))).2 hp
    dsimp [f]
    positivity [log_natCast_nonneg p.val]
  calc
    _ ≤ ∑' p : Nat.Primes, 2 * f p := hfg.tsum_le_tsum hbound (hf.mul_left 2)
    _ = 2 * ∑' p : Nat.Primes, f p := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (summable_log_nat_div_sq.tsum_subtype_le _
      {p | p.Prime} (fun n => div_nonneg (log_natCast_nonneg n) (sq_nonneg _))) zero_le_two

/-- The higher prime powers removed from the full von Mangoldt partial sum are uniformly bounded. -/
theorem mertensPartialSum_sub_prime_mass (t : ℕ) :
    0 ≤ MertensAux.mertensPartialSum t - ∑ p ∈ Nat.primesLE t, log p / p ∧
    MertensAux.mertensPartialSum t - ∑ p ∈ Nat.primesLE t, log p / p ≤
      2 * ∑' n : ℕ, log n / (n : ℝ) ^ 2 := by
  have heq : MertensAux.mertensPartialSum t - ∑ p ∈ Nat.primesLE t, log p / p =
      ∑ n ∈ Finset.Icc 1 t, higherPowerTerm n := by
    rw [MertensAux.mertensPartialSum, Nat.primesLE_eq_filter_Icc_one, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime <;> simp [higherPowerTerm, hn, ArithmeticFunction.vonMangoldt_apply_prime]
  rw [heq]
  exact ⟨Finset.sum_nonneg fun n _ => higherPowerTerm_nonneg n,
    (summable_higherPowerTerm.sum_le_tsum _ (fun n _ => higherPowerTerm_nonneg n)).trans
      higherPowerTotal_le⟩

/-- Mertens' bounded-error prime log-mass estimate with a closed real endpoint. -/
theorem prime_log_mass_discrepancy : ∃ M ≥ (0 : ℝ), ∀ u : ℝ, 0 ≤ u →
    |(∑ p ∈ Nat.primesBelow (⌊Real.exp u⌋₊ + 1), Real.log p / p) - u| ≤ M := by
  obtain ⟨C, hC, hΛ⟩ := MertensAux.mertensEstimate
  let B := 2 * ∑' n : ℕ, log n / (n : ℝ) ^ 2
  have hB : 0 ≤ B := mul_nonneg zero_le_two (tsum_nonneg fun n =>
    div_nonneg (log_natCast_nonneg n) (sq_nonneg _))
  refine ⟨B + C + log 2, by positivity, fun u hu => ?_⟩
  let t := ⌊exp u⌋₊
  have he := (Real.one_le_exp_iff).2 hu
  have ht : 1 ≤ t := Nat.le_floor (by simpa using he)
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by linarith
  have hel : (t : ℝ) ≤ exp u := Nat.floor_le (exp_pos _).le
  have heu : exp u ≤ (t : ℝ) * 2 := by linarith [show exp u < (t : ℝ) + 1 from Nat.lt_floor_add_one _]
  have hlog : |log t - u| ≤ log 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((log_le_iff_le_exp ht0).2 hel)), neg_sub]
    have := Real.log_le_log (exp_pos u) heu
    rw [log_exp, log_mul ht0.ne' (by norm_num)] at this
    linarith
  have hΛt : |MertensAux.mertensPartialSum t - log t| ≤ C := by
    rcases eq_or_lt_of_le ht with h | h
    · simpa [← h, MertensAux.mertensPartialSum] using hC.le
    · exact hΛ h
  have hpow := mertensPartialSum_sub_prime_mass t
  change |(∑ p ∈ Nat.primesLE t, log p / p) - u| ≤ _
  calc
    _ ≤ |(∑ p ∈ Nat.primesLE t, log p / p) - MertensAux.mertensPartialSum t| +
          |MertensAux.mertensPartialSum t - u| := abs_sub_le _ _ _
    _ ≤ B + (C + log 2) := add_le_add (by rw [abs_sub_comm, abs_of_nonneg hpow.1]; exact hpow.2)
      ((abs_sub_le _ (log t) _).trans (add_le_add hΛt hlog))
    _ = _ := by ring

/-- Passing from a closed to an open cutoff removes at most the single prime equal to `x`. -/
lemma prime_sum_endpoint_error (w : ℕ → ℝ) {x D : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D)
    (hw : ∀ p : ℕ, p.Prime → (p : ℝ) = x → |w p| ≤ D) :
    |(∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), w p) - ∑ p ∈ Nat.primesBelow ⌈x⌉₊, w p| ≤ D := by
  rcases eq_or_lt_of_le (Nat.floor_le_ceil x) with h | h
  · have hpx : (⌊x⌋₊ : ℝ) = x := le_antisymm (Nat.floor_le hx) (h ▸ Nat.le_ceil x)
    rw [← h, Nat.primesBelow_succ]
    split_ifs with hp
    · simpa [Finset.sum_insert (Nat.notMem_primesBelow _)] using hw _ hp hpx
    · simpa using hD
  · have heq : ⌈x⌉₊ = ⌊x⌋₊ + 1 := le_antisymm (Nat.ceil_le_floor_add_one x) h
    simpa [heq] using hD

/-- Mertens' bounded-error estimate with the strict cutoff `p < exp u`. -/
theorem prime_log_mass_discrepancy_open : ∃ M ≥ (0 : ℝ), ∀ u : ℝ, 0 ≤ u →
    |(∑ p ∈ Nat.primesBelow ⌈Real.exp u⌉₊, Real.log p / p) - u| ≤ M := by
  obtain ⟨M, hM, hm⟩ := prime_log_mass_discrepancy
  refine ⟨1 + M, by positivity, fun u hu => ?_⟩
  apply (abs_sub_le _ _ _).trans (add_le_add ?_ (hm u hu))
  rw [abs_sub_comm]
  refine prime_sum_endpoint_error _ (exp_pos _).le zero_le_one fun p hp _ => ?_
  rw [abs_of_nonneg (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))]
  exact (div_le_one (Nat.cast_pos.mpr hp.pos)).2 (log_le_self (Nat.cast_nonneg p))

/-- Primes below `exp u`, including that endpoint iff `closed` is `true`. -/
def primeCut (closed : Bool) (u : ℝ) : Finset ℕ :=
  Nat.primesBelow (if closed then ⌊exp u⌋₊ + 1 else ⌈exp u⌉₊)

@[simp] lemma mem_primeCut {closed : Bool} {p : ℕ} {u : ℝ} :
    p ∈ primeCut closed u ↔ p.Prime ∧ (if closed then (p : ℝ) ≤ exp u else (p : ℝ) < exp u) := by
  cases closed <;> simp [primeCut, Nat.mem_primesBelow, Nat.lt_ceil,
    Nat.le_floor_iff (exp_pos u).le, and_comm]

/-- Primes in a real logarithmic shell. The booleans independently include the left and right
endpoints; thus all four conventions are available, even if the endpoints coincide. -/
def primeShell (leftClosed rightClosed : Bool) (u v : ℝ) : Finset ℕ :=
  primeCut rightClosed v \ primeCut (!leftClosed) u

@[simp] lemma mem_primeShell {l r : Bool} {p : ℕ} {u v : ℝ} : p ∈ primeShell l r u v ↔
    p.Prime ∧ (if l then exp u ≤ (p : ℝ) else exp u < (p : ℝ)) ∧
      (if r then (p : ℝ) ≤ exp v else (p : ℝ) < exp v) := by
  cases l <;> cases r <;> simp [primeShell, mem_primeCut] <;> tauto

/-- A single uniform `O(1)` discrepancy for closed, open and both half-open shells. -/
theorem prime_log_mass_shell_discrepancy : ∃ M ≥ (0 : ℝ), ∀ (l r : Bool) (u v : ℝ),
    0 ≤ u → u ≤ v → |(∑ p ∈ primeShell l r u v, log p / p) - (v - u)| ≤ M := by
  obtain ⟨A, hA, ha⟩ := prime_log_mass_discrepancy
  obtain ⟨B, hB, hb⟩ := prime_log_mass_discrepancy_open
  let w : ℕ → ℝ := fun p => log p / p
  have hcut (b : Bool) (x : ℝ) (hx : 0 ≤ x) :
      |(∑ p ∈ primeCut b x, w p) - x| ≤ max A B := by
    cases b
    · exact (hb x hx).trans (le_max_right _ _)
    · exact (ha x hx).trans (le_max_left _ _)
  refine ⟨2 * max A B, by positivity, fun l r u v hu huv => ?_⟩
  let s := primeCut (!l) u
  let t := primeCut r v
  have hs := abs_le.mp (hcut (!l) u hu)
  have ht := abs_le.mp (hcut r v (hu.trans huv))
  change -(max A B) ≤ (∑ p ∈ s, w p) - u ∧ _ at hs
  change -(max A B) ≤ (∑ p ∈ t, w p) - v ∧ _ at ht
  change |(∑ p ∈ t \ s, w p) - (v - u)| ≤ _
  rcases le_total (if !l then ⌊exp u⌋₊ + 1 else ⌈exp u⌉₊)
      (if r then ⌊exp v⌋₊ + 1 else ⌈exp v⌉₊) with h | h
  · have hst : s ⊆ t := Nat.primesBelow_mono h
    rw [Finset.sum_sdiff_eq_sub hst, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  · have hts : t ⊆ s := Nat.primesBelow_mono h
    have hmass : ∑ p ∈ t, w p ≤ ∑ p ∈ s, w p := Finset.sum_le_sum_of_subset_of_nonneg hts
      fun p _ _ => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hts, Finset.sum_empty, zero_sub, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    linarith [hs.2, ht.1]

/-- The closed shell written directly as a real-endpoint filtered sum. -/
theorem prime_log_mass_shell_closed : ∃ M ≥ (0 : ℝ), ∀ u v : ℝ, 0 ≤ u → u ≤ v →
    |(∑ p ∈ (Nat.primesBelow (⌊exp v⌋₊ + 1)).filter (fun p : ℕ => exp u ≤ (p : ℝ)), log p / p) -
      (v - u)| ≤ M := by
  obtain ⟨M, hM, h⟩ := prime_log_mass_shell_discrepancy
  refine ⟨M, hM, fun u v hu huv => ?_⟩
  have heq : (Nat.primesBelow (⌊exp v⌋₊ + 1)).filter (fun p : ℕ => exp u ≤ (p : ℝ)) =
      primeShell true true u v := by
    ext p; simp [Nat.mem_primesBelow, Nat.le_floor_iff (exp_pos v).le, and_left_comm, and_comm]
  rw [heq]; exact h true true u v hu huv

/-- The open shell written directly as a real-endpoint filtered sum. -/
theorem prime_log_mass_shell_open : ∃ M ≥ (0 : ℝ), ∀ u v : ℝ, 0 ≤ u → u ≤ v →
    |(∑ p ∈ (Nat.primesBelow ⌈exp v⌉₊).filter (fun p : ℕ => exp u < (p : ℝ)), log p / p) -
      (v - u)| ≤ M := by
  obtain ⟨M, hM, h⟩ := prime_log_mass_shell_discrepancy
  refine ⟨M, hM, fun u v hu huv => ?_⟩
  have heq : (Nat.primesBelow ⌈exp v⌉₊).filter (fun p : ℕ => exp u < (p : ℝ)) = primeShell false false u v := by
    ext p; simp [Nat.mem_primesBelow, Nat.lt_ceil, and_left_comm, and_comm]
  rw [heq]; exact h false false u v hu huv

section EulerProduct

open MeasureTheory Set

/-- Partial summation by `1 / log t`. If the log-weighted discrepancy is bounded by `M`,
the endpoint term and the tail integral each cost at most `M / log x`. -/
private lemma prime_abel_closed (w : ℕ → ℝ) {M : ℝ}
    (h : ∀ x : ℝ, 2 ≤ x → |(∑ p ∈ Nat.primesLE ⌊x⌋₊, log p * w p) - log x| ≤ M) :
    ∃ b : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, w p) - (log (log x) + b)| ≤ 2 * M / log x := by
  let a (n : ℕ) : ℝ := if n.Prime then log n * w n else 0
  let A (t : ℝ) : ℝ := ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, a n
  let E (t : ℝ) : ℝ := A t - log t
  let K (t : ℝ) : ℝ := t⁻¹ / (log t) ^ 2
  have hE (t : ℝ) (ht : 2 ≤ t) : |E t| ≤ M := by
    simpa [E, A, a, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter] using h t ht
  have hmeas : Measurable (fun t => K t * E t) := by
    have hA : Measurable A := (measurable_of_countable fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, a k).comp
      Nat.measurable_floor
    exact ((measurable_id.inv).div (measurable_log.pow_const 2)).mul (hA.sub measurable_log)
  have hmajor (t : ℝ) (ht : 2 ≤ t) : |K t * E t| ≤ M * K t := by
    have hKt : 0 ≤ K t := div_nonneg (inv_nonneg.mpr (by linarith)) (sq_nonneg _)
    rw [abs_mul, abs_of_nonneg hKt, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hE t ht) hKt
  have hmajorInt (x : ℝ) (hx : 2 ≤ x) : IntegrableOn (fun t => M * K t) (Ioi x) :=
    (integrableOn_inv_div_log_sq_Ioi (lt_of_lt_of_le one_lt_two hx)).const_mul M
  have hint (x : ℝ) (hx : 2 ≤ x) : IntegrableOn (fun t => K t * E t) (Ioi x) := by
    refine (hmajorInt x hx).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := x))] with t ht
    exact hmajor t (hx.trans ht.le)
  have htail (x : ℝ) (hx : 2 ≤ x) : |∫ t in Ioi x, K t * E t| ≤ M / log x := calc
    _ ≤ ∫ t in Ioi x, |K t * E t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioi x, M * K t := setIntegral_mono_on (hint x hx).abs (hmajorInt x hx)
      measurableSet_Ioi fun t ht => hmajor t (hx.trans ht.le)
    _ = M / log x := by
      rw [integral_const_mul]; change M * (∫ t in Ioi x, t⁻¹ / log t ^ 2) = M / log x
      rw [integral_inv_div_log_sq_Ioi (by linarith), div_eq_mul_inv]
  refine ⟨1 - log (log 2) + ∫ t in Ioi 2, K t * E t, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hlogx := Real.log_pos hx1
  have habel : (∑ p ∈ Nat.primesLE ⌊x⌋₊, w p) =
      (log x)⁻¹ * A x + ∫ t in 2..x, K t * A t := by
    calc
      _ = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (log n)⁻¹ * a n := by
        rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hn : n.Prime
        · simp [a, hn, hn.log_ne_zero]
        · simp [a, hn]
      _ = _ := by
        rw [sum_mul_eq_sub_integral_mul₁ a (f := fun t => (log t)⁻¹) (by simp [a]) (by simp [a]),
          intervalIntegral.integral_of_le hx]
        · simp only [deriv_inv_log_apply, neg_div, neg_mul, integral_neg, sub_neg_eq_add, A, K]
        · intro t ht
          exact differentiableAt_inv_log (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1])
        · rw [deriv_inv_log]
          refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hlt : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
          fun_prop (disch := positivity)
  have hsplit : (∫ t in 2..x, K t * A t) =
      (log (log x) - log (log 2)) + ∫ t in 2..x, K t * E t := by
    rw [← integral_inv_div_log (a := 2) (b := x) one_lt_two hx1]
    calc
      _ = ∫ t in 2..x, (t⁻¹ / log t + K t * E t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hx] at ht
        have hlt : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
        dsimp [K, E]; field_simp [hlt]; ring
      _ = _ := by
        apply intervalIntegral.integral_add
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hx]
          intro t ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hlt : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
          fun_prop
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2
            ((hint 2 le_rfl).mono_set Ioc_subset_Ioi_self)
  have heq : (∑ p ∈ Nat.primesLE ⌊x⌋₊, w p) -
      (log (log x) + (1 - log (log 2) + ∫ t in Ioi 2, K t * E t)) =
      E x / log x - ∫ t in Ioi x, K t * E t := by
    rw [habel, hsplit, ← intervalIntegral.integral_Ioi_sub_Ioi (hint 2 le_rfl) hx]
    dsimp only [E]
    field_simp [hlogx.ne']; ring
  rw [heq]
  calc
    _ ≤ |E x / log x| + |∫ t in Ioi x, K t * E t| := abs_sub _ _
    _ ≤ M / log x + M / log x := add_le_add (by rw [abs_div, abs_of_pos hlogx]; gcongr; exact hE x hx)
      (htail x hx)
    _ = _ := by ring

/-- Real strict endpoint version of Abel summation; the possible endpoint prime contributes
at most `D / exp u ≤ D / u`. -/
private lemma prime_abel_strict (w : ℕ → ℝ) {M D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ p : ℕ, p.Prime → |w p| ≤ D / p)
    (h : ∀ u : ℝ, 0 ≤ u → |(∑ p ∈ Nat.primesLE ⌊exp u⌋₊, log p * w p) - u| ≤ M) :
    ∃ b : ℝ, ∀ u : ℝ, log 2 ≤ u →
      |(∑ p ∈ Nat.primesBelow ⌈exp u⌉₊, w p) - (log u + b)| ≤ (D + 2 * M) / u := by
  obtain ⟨b, hb⟩ := prime_abel_closed w (M := M) (fun x hx => by
    simpa [exp_log (by linarith : 0 < x)] using h (log x) (log_nonneg (by linarith)))
  refine ⟨b, fun u hu => ?_⟩
  have hu0 : 0 < u := (log_pos one_lt_two).trans_le hu
  have hc : |(∑ p ∈ Nat.primesLE ⌊exp u⌋₊, w p) - (log u + b)| ≤ 2 * M / u := by
    simpa only [log_exp] using hb (exp u) ((log_le_iff_le_exp zero_lt_two).mp hu)
  have he : |(∑ p ∈ Nat.primesLE ⌊exp u⌋₊, w p) - ∑ p ∈ Nat.primesBelow ⌈exp u⌉₊, w p| ≤ D / u := by
    refine prime_sum_endpoint_error w (exp_pos _).le (div_nonneg hD hu0.le) fun p hp hpx => ?_
    apply (hw p hp).trans
    exact div_le_div_of_nonneg_left hD hu0 (hpx ▸ (by linarith [add_one_le_exp u]))
  rw [add_div]
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans (add_le_add he hc)

/-- Mertens' reciprocal-prime sum on the strict cutoff, including its `O(1/u)` remainder. -/
theorem prime_reciprocal_mertens : ∃ b : ℝ, ∃ C ≥ (0 : ℝ), ∀ u : ℝ, log 2 ≤ u →
    |(∑ p ∈ Nat.primesBelow ⌈exp u⌉₊, 1 / (p : ℝ)) - (log u + b)| ≤ C / u := by
  obtain ⟨M, hM, hm⟩ := prime_log_mass_discrepancy
  obtain ⟨b, hb⟩ := prime_abel_strict (fun p => 1 / (p : ℝ)) (M := M) zero_le_one
    (fun p _ => by simp) (fun u hu => by simpa only [Nat.primesLE, mul_one_div] using hm u hu)
  exact ⟨b, 1 + 2 * M, by positivity, hb⟩

private def eulerWeight (p : ℕ) : ℝ := -log (1 - 1 / (p : ℝ))

private lemma eulerWeight_error (p : ℕ) (hp : p.Prime) :
    |eulerWeight p - 1 / (p : ℝ)| ≤ 2 / (p : ℝ) ^ 2 := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hz : 0 ≤ 1 / (p : ℝ) := by positivity
  have hz2 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
  have hz1 : |1 / (p : ℝ)| < 1 := by rw [abs_of_nonneg hz]; linarith
  have H := Real.abs_log_sub_add_sum_range_le hz1 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one, abs_of_nonneg hz,
    Nat.reduceAdd] at H
  calc
    _ = |1 / (p : ℝ) + log (1 - 1 / (p : ℝ))| := by rw [← abs_neg]; congr 1; dsimp [eulerWeight]; ring
    _ ≤ _ := H
    _ ≤ _ := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - 1 / (p : ℝ)), div_mul_eq_mul_div, one_div_pow]
      exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hp0)).2 (by linarith)

private lemma eulerWeight_bound (p : ℕ) (hp : p.Prime) : |eulerWeight p| ≤ 2 / (p : ℝ) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  calc
    _ = |eulerWeight p - 0| := by rw [sub_zero]
    _ ≤ |eulerWeight p - 1 / (p : ℝ)| + |1 / (p : ℝ) - 0| := abs_sub_le _ _ _
    _ ≤ 2 / (p : ℝ) ^ 2 + 1 / (p : ℝ) := add_le_add (eulerWeight_error p hp) (by simp)
    _ ≤ _ := by field_simp; linarith

private lemma euler_log_weight_discrepancy : ∃ M ≥ (0 : ℝ), ∀ u : ℝ, 0 ≤ u →
    |(∑ p ∈ Nat.primesLE ⌊exp u⌋₊, log p * eulerWeight p) - u| ≤ M := by
  obtain ⟨A, hA, h⟩ := prime_log_mass_discrepancy
  let B := 2 * ∑' n : ℕ, log n / (n : ℝ) ^ 2
  have hB : 0 ≤ B := mul_nonneg zero_le_two (tsum_nonneg fun n =>
    div_nonneg (log_natCast_nonneg n) (sq_nonneg _))
  refine ⟨B + A, by positivity, fun u hu => ?_⟩
  apply (abs_sub_le _ _ _).trans (add_le_add ?_ (h u hu))
  change |(∑ p ∈ Nat.primesLE ⌊exp u⌋₊, log p * eulerWeight p) -
    ∑ p ∈ Nat.primesLE ⌊exp u⌋₊, log p / p| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE ⌊exp u⌋₊, |log p * eulerWeight p - log p / p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Nat.primesLE ⌊exp u⌋₊, 2 * (log p / (p : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := Nat.prime_of_mem_primesLE hp
      calc
        _ = log p * |eulerWeight p - 1 / (p : ℝ)| := by
          rw [show log p * eulerWeight p - log p / p = log p * (eulerWeight p - 1 / (p : ℝ)) by ring,
            abs_mul, abs_of_nonneg (log_natCast_nonneg p)]
        _ ≤ log p * (2 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (eulerWeight_error p hp')
          (log_natCast_nonneg p)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (summable_log_nat_div_sq.sum_le_tsum _
        (fun p _ => div_nonneg (log_natCast_nonneg p) (sq_nonneg _))) zero_le_two

/-- The local-density product of the linear sieve, over primes **strictly** below `exp u`. -/
def V (u : ℝ) : ℝ := ∏ p ∈ Nat.primesBelow ⌈exp u⌉₊, (1 - 1 / (p : ℝ))

private lemma euler_factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) :=
  sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hp.pos)).2 (by exact_mod_cast hp.one_lt))

lemma V_pos (u : ℝ) : 0 < V u :=
  Finset.prod_pos fun _ hp => euler_factor_pos (Nat.prime_of_mem_primesBelow hp)

private lemma neg_log_V (u : ℝ) : -log (V u) = ∑ p ∈ Nat.primesBelow ⌈exp u⌉₊, eulerWeight p := by
  rw [V, log_prod (fun p hp => (euler_factor_pos (Nat.prime_of_mem_primesBelow hp)).ne')]
  simp only [eulerWeight, Finset.sum_neg_distrib]

/-- The negative logarithm of the strict Mertens product equals `log u + b + O(1/u)`. -/
theorem mertens_log_euler_product : ∃ b : ℝ, ∃ C ≥ (0 : ℝ), ∀ u : ℝ, log 2 ≤ u →
    |(-log (V u)) - (log u + b)| ≤ C / u := by
  obtain ⟨M, hM, hm⟩ := euler_log_weight_discrepancy
  obtain ⟨b, hb⟩ := prime_abel_strict eulerWeight zero_le_two eulerWeight_bound hm
  exact ⟨b, 2 + 2 * M, by positivity, fun u hu => by simpa [neg_log_V] using hb u hu⟩

/-- Quantitative Mertens product estimate in logarithmic coordinates, at every `u ≥ log 2`.
The constant `c` is positive; its identification with `exp (-γ)` is not used. -/
theorem mertens_euler_product : ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ u : ℝ, log 2 ≤ u →
    |V u - c / u| ≤ C / u ^ 2 := by
  obtain ⟨b, C, hC, h⟩ := mertens_log_euler_product
  let D := C / log 2
  have hD : 0 ≤ D := div_nonneg hC (log_pos one_lt_two).le
  refine ⟨exp (-b), exp_pos _, exp (-b) * exp D * C, by positivity, fun u hu => ?_⟩
  have hu0 : 0 < u := (log_pos one_lt_two).trans_le hu
  let d := log (V u) + (log u + b)
  have hd : |d| ≤ C / u := by
    have heq : d = -(-log (V u) - (log u + b)) := by dsimp [d]; ring
    simpa only [heq, abs_neg] using h u hu
  have hdD : d ≤ D := (le_abs_self _).trans (hd.trans (div_le_div_of_nonneg_left hC (log_pos one_lt_two) hu))
  have hexp : |exp d - 1| ≤ exp D * |d| := by
    have hmv := (convex_Iic D).norm_image_sub_le_of_norm_hasDerivWithin_le (f := exp) (f' := exp)
      (fun z _ => (hasDerivAt_exp z).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr hz)
      (x := 0) (y := d) hD hdD
    simpa only [exp_zero, sub_zero, Real.norm_eq_abs] using hmv
  have hv : V u = exp (-b) / u * exp d := calc
    V u = exp (log (V u)) := (exp_log (V_pos u)).symm
    _ = exp ((-b - log u) + d) := by congr 1; dsimp [d]; ring
    _ = _ := by rw [exp_add, exp_sub, exp_log hu0]
  calc
    |V u - exp (-b) / u| = exp (-b) / u * |exp d - 1| := by
      rw [hv, ← mul_sub_one, abs_mul, abs_of_nonneg (div_nonneg (exp_pos _).le hu0.le)]
    _ ≤ exp (-b) / u * (exp D * (C / u)) := mul_le_mul_of_nonneg_left
      (hexp.trans (mul_le_mul_of_nonneg_left hd (exp_pos _).le)) (div_nonneg (exp_pos _).le hu0.le)
    _ = exp (-b) * exp D * C / u ^ 2 := by ring

end EulerProduct

end Profile4
