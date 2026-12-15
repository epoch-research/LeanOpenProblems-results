import Submission.Elementary371
import Mathlib

/-!
# Cofactor and rough-divisor reductions for Erdős problem 371

This file is independent of the specification. It proves exact pointwise
arithmetic identities; it does not prove the conjectured density. We use
`Nat.maxPrimeFac` (whose values at `0` and `1` are `0` and `1`) and
`Nat.minFac` for the least prime factor.
-/

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Erdos371CofactorSieve

/-- The order of two prime labels is reversed by their cofactors, except for
    the consecutive primes `2,3`. -/
theorem prime_order_iff_cofactor_order {a b p q : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hq : q.Prime)
    (heq : a * p + 1 = b * q) (hbig : 3 ≤ a * p) :
    p < q ↔ b < a := by
  constructor
  · intro hpq
    by_contra hn
    have hab : a ≤ b := by omega
    have h1 : a * p ≤ b * p := Nat.mul_le_mul_right p hab
    have h2 : b * (p + 1) ≤ b * q :=
      Nat.mul_le_mul_left b (by omega : p + 1 ≤ q)
    have hb1 : b = 1 := by nlinarith
    have ha1 : a = 1 := by omega
    subst b
    subst a
    have hpq1 : q = p + 1 := by simpa using heq.symm
    have hp2 : p = 2 := by
      rcases hp.eq_two_or_odd with hp2 | hpodd
      · exact hp2
      · rcases hq.eq_two_or_odd with hq2 | hqodd
        · have hpmin := hp.two_le
          omega
        · omega
    subst p
    simp at hbig
  · intro hba
    by_contra hn
    have hqp : q ≤ p := by omega
    have h1 : b * q ≤ b * p := Nat.mul_le_mul_left b hqp
    have h2 : (b + 1) * p ≤ a * p :=
      Nat.mul_le_mul_right p (by omega : b + 1 ≤ a)
    have hppos := hp.pos
    nlinarith

/-- A rise in the largest prime factor is exactly a fall in its cofactor.
    The excluded index `n = 2` is genuinely exceptional. -/
theorem max_prime_order_iff_cofactor_order (n : ℕ) (hn : 3 ≤ n) :
    Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ↔
      (n + 1) / Nat.maxPrimeFac (n + 1) < n / Nat.maxPrimeFac n := by
  let p := Nat.maxPrimeFac n
  let q := Nat.maxPrimeFac (n + 1)
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
  have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt (n + 1) (by omega)
  have hdn : (n / p) * p = n := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  have hds : ((n + 1) / q) * q = n + 1 := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  have hapos : 0 < n / p := Nat.div_pos Nat.maxPrimeFac_le hp.pos
  have hbpos : 0 < (n + 1) / q := Nat.div_pos Nat.maxPrimeFac_le hq.pos
  apply prime_order_iff_cofactor_order hapos hbpos hp hq
  · omega
  · omega

/-- A fall in the largest prime factor is exactly a rise in its cofactor. -/
theorem max_prime_fall_iff_cofactor_rise (n : ℕ) (hn : 3 ≤ n) :
    Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n ↔
      n / Nat.maxPrimeFac n < (n + 1) / Nat.maxPrimeFac (n + 1) := by
  have hp : (Nat.maxPrimeFac n).Prime := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
  have ha : 0 < n / Nat.maxPrimeFac n := Nat.div_pos Nat.maxPrimeFac_le hp.pos
  have hdn : (n / Nat.maxPrimeFac n) * Nat.maxPrimeFac n = n :=
    Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  have hds : ((n + 1) / Nat.maxPrimeFac (n + 1)) * Nat.maxPrimeFac (n + 1) = n + 1 :=
    Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  have hrev := max_prime_order_iff_cofactor_order n hn
  have hne := Erdos371Aux.maxPrimeFac_succ_ne n
  constructor
  · intro hfall
    have hmul := Nat.mul_lt_mul_of_pos_left hfall ha
    by_contra hnot
    have hco : (n + 1) / Nat.maxPrimeFac (n + 1) ≤ n / Nat.maxPrimeFac n := by omega
    have hbound := Nat.mul_le_mul_right (Nat.maxPrimeFac (n + 1)) hco
    omega
  · intro hco
    have hnot : ¬ Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) := by
      intro hrise
      have := hrev.mp hrise
      omega
    omega

/-- For `n ≥ 3` the two cofactors cannot tie. -/
theorem cofactor_succ_ne (n : ℕ) (hn : 3 ≤ n) :
    n / Nat.maxPrimeFac n ≠ (n + 1) / Nat.maxPrimeFac (n + 1) := by
  have hne := Erdos371Aux.maxPrimeFac_succ_ne n
  rcases lt_or_gt_of_ne hne with hfall | hrise
  · have h := (max_prime_fall_iff_cofactor_rise n hn).mp hfall
    omega
  · have h := (max_prime_order_iff_cofactor_order n hn).mp hrise
    omega

/-- The exceptional pair `2,3` has increasing prime factors but equal cofactors. -/
theorem cofactor_exception_two :
    Nat.maxPrimeFac 2 < Nat.maxPrimeFac 3 ∧
      3 / Nat.maxPrimeFac 3 = 2 / Nat.maxPrimeFac 2 := by
  have hp3 : Nat.Prime 3 := by norm_num
  rw [Nat.prime_two.maxPrimeFac_eq_self, hp3.maxPrimeFac_eq_self]
  norm_num

/-- The product of the distinct prime divisors of `m` that are strictly
    greater than the cutoff `B`. -/
def roughPrimeKernel (m B : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => B < p), p

lemma roughPrimeKernel_ne_zero (m B : ℕ) : roughPrimeKernel m B ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact ((Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1).ne_zero

lemma roughPrimeKernel_dvd (m B : ℕ) : roughPrimeKernel m B ∣ m := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd m)
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

lemma primeFactors_roughPrimeKernel (m B : ℕ) :
    (roughPrimeKernel m B).primeFactors = m.primeFactors.filter (fun p => B < p) := by
  apply Nat.primeFactors_prod
  intro p hp
  exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1

/-- A non-unit divisor of the rough prime kernel has all prime factors above
    the cutoff. -/
lemma rough_of_dvd_kernel {m B d : ℕ} (hd : d ∣ roughPrimeKernel m B) :
    d = 1 ∨ B < d.minFac := by
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    have hp : d.minFac.Prime := Nat.minFac_prime hd1
    have hmem : d.minFac ∈ (roughPrimeKernel m B).primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero (roughPrimeKernel_ne_zero m B)).2
        ⟨hp, (Nat.minFac_dvd d).trans hd⟩
    rw [primeFactors_roughPrimeKernel] at hmem
    exact (Finset.mem_filter.mp hmem).2

/-- Every squarefree rough divisor of `m` divides its rough prime kernel. -/
lemma dvd_kernel_of_squarefree_rough {m B d : ℕ} (hm : m ≠ 0)
    (hd : d ∣ m) (hsq : Squarefree d) (hrough : d = 1 ∨ B < d.minFac) :
    d ∣ roughPrimeKernel m B := by
  rw [← Nat.prod_primeFactors_of_squarefree hsq,
    Nat.prod_primeFactors_dvd_iff (roughPrimeKernel_ne_zero m B),
    primeFactors_roughPrimeKernel]
  intro p hp
  apply Finset.mem_filter.mpr
  refine ⟨Nat.primeFactors_mono hd hm hp, ?_⟩
  have hpd := Nat.mem_primeFactors.mp hp
  rcases hrough with hd1 | hrough
  · subst d
    simp at hp
  · exact hrough.trans_le (Nat.minFac_le_of_dvd hpd.1.two_le hpd.2.1)

lemma roughPrimeKernel_eq_one_iff {m B : ℕ} (hm : 1 < m) :
    roughPrimeKernel m B = 1 ↔ Nat.maxPrimeFac m ≤ B := by
  constructor
  · intro hK
    by_contra hnot
    have hlt : B < Nat.maxPrimeFac m := by omega
    have hp : (Nat.maxPrimeFac m).Prime := Nat.prime_maxPrimeFac_of_one_lt m hm
    have hmem : Nat.maxPrimeFac m ∈ m.primeFactors.filter (fun p => B < p) :=
      Finset.mem_filter.mpr
        ⟨(Nat.mem_primeFactors_of_ne_zero (by omega)).2 ⟨hp, Nat.maxPrimeFac_dvd⟩, hlt⟩
    have hdiv : Nat.maxPrimeFac m ∣ roughPrimeKernel m B :=
      Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
    rw [hK] at hdiv
    exact hp.not_dvd_one hdiv
  · intro hle
    have hempty : m.primeFactors.filter (fun p => B < p) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro hp
      have hpd := Nat.mem_primeFactors.mp hp.1
      have hpbound := Nat.le_maxPrimeFac (by omega : m ≠ 0) hpd.1 hpd.2.1
      have hpgt := hp.2
      omega
    simp [roughPrimeKernel, hempty]

/-- The signed Möbius weight on the divisors of `m` larger than one whose
    least prime factor is strictly larger than `B`. -/
def roughMobiusSum (m B : ℕ) : ℤ :=
  ∑ d ∈ m.divisors.filter (fun d => 1 < d ∧ B < d.minFac), μ d

/-- Exact inclusion–exclusion for the existence of a prime factor above `B`.
    Both squarefree and nonsquarefree divisors are included; the latter have
    Möbius weight zero. -/
theorem rough_mobius_indicator {m B : ℕ} (hm : 1 < m) :
    (if B < Nat.maxPrimeFac m then (1 : ℤ) else 0) = -roughMobiusSum m B := by
  let T := m.divisors.filter (fun d => d = 1 ∨ B < d.minFac)
  let K := roughPrimeKernel m B
  have hK0 : K ≠ 0 := roughPrimeKernel_ne_zero m B
  have hKd : K ∣ m := roughPrimeKernel_dvd m B
  have hsub : K.divisors ⊆ T := by
    intro d hd
    have hdd : d ∣ K := (Nat.mem_divisors.mp hd).1
    apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨hdd.trans hKd, by omega⟩,
      rough_of_dvd_kernel hdd⟩
  have hsum : (∑ d ∈ T, μ d) = ∑ d ∈ K.divisors, μ d := by
    symm
    apply Finset.sum_subset hsub
    intro d hd hdnot
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hsq
    have hT := Finset.mem_filter.mp hd
    have hdd : d ∣ m := (Nat.mem_divisors.mp hT.1).1
    have hdiv : d ∣ K := dvd_kernel_of_squarefree_rough (by omega) hdd hsq hT.2
    exact hdnot (Nat.mem_divisors.mpr ⟨hdiv, hK0⟩)
  have hsumK : (∑ d ∈ K.divisors, μ d) = if K = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  have h1 : 1 ∈ T := by simp [T, Nat.mem_divisors, show m ≠ 0 by omega]
  have herase : T.erase 1 = m.divisors.filter (fun d => 1 < d ∧ B < d.minFac) := by
    ext d
    simp only [T, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hd1, hdm, hdrough⟩
      have hdpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdm) (by omega : 0 < m)
      refine ⟨hdm, by omega, ?_⟩
      exact hdrough.resolve_left hd1
    · rintro ⟨hdm, hdgt, hdrough⟩
      exact ⟨by omega, hdm, Or.inr hdrough⟩
  have heraseSum := Finset.sum_erase_add T (fun d => μ d) h1
  rw [herase, ArithmeticFunction.moebius_apply_one] at heraseSum
  have hKone : K = 1 ↔ Nat.maxPrimeFac m ≤ B := roughPrimeKernel_eq_one_iff hm
  rw [hsum, hsumK] at heraseSum
  by_cases hlt : B < Nat.maxPrimeFac m
  · have hk : K ≠ 1 := fun h => by have := hKone.mp h; omega
    simp [hlt, hk, roughMobiusSum] at heraseSum ⊢
    omega
  · have hk : K = 1 := hKone.mpr (by omega)
    simp [hlt, hk, roughMobiusSum] at heraseSum ⊢
    omega

/-- The unit case is also covered when the cutoff is at least one. -/
theorem rough_mobius_indicator_of_pos {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B) :
    (if B < Nat.maxPrimeFac m then (1 : ℤ) else 0) = -roughMobiusSum m B := by
  by_cases hm1 : m = 1
  · subst m
    simp [Nat.maxPrimeFac_one, roughMobiusSum, Nat.divisors_one, Finset.sum_filter,
      not_lt_of_ge hB]
  · exact rough_mobius_indicator (by omega)

/-- The ordinary signed rise-minus-fall comparison at `n`. -/
def signedComparison (n : ℕ) : ℤ :=
  (if Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) then 1 else 0) -
    (if Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n then 1 else 0)

/-- Signed inclusion–exclusion over rough divisors, with `μ` the Mathlib
    Möbius arithmetic function. -/
theorem signed_comparison_eq_rough_mobius (n : ℕ) (hn : 1 ≤ n) :
    signedComparison n =
      -roughMobiusSum (n + 1) (Nat.maxPrimeFac n) +
        roughMobiusSum n (Nat.maxPrimeFac (n + 1)) := by
  have hmax : 1 ≤ Nat.maxPrimeFac n := by
    by_cases hn1 : n = 1
    · simp [hn1, Nat.maxPrimeFac_one]
    · exact ((Nat.one_lt_maxPrimeFac_iff n).2 (by omega)).le
  have hmaxsucc : 1 ≤ Nat.maxPrimeFac (n + 1) :=
    ((Nat.one_lt_maxPrimeFac_iff (n + 1)).2 (by omega)).le
  have hleft := rough_mobius_indicator_of_pos (m := n + 1) (B := Nat.maxPrimeFac n)
    (by omega) hmax
  have hright := rough_mobius_indicator_of_pos (m := n) (B := Nat.maxPrimeFac (n + 1))
    (by omega) hmaxsucc
  dsimp [signedComparison]
  rw [hleft, hright]
  ring

/-- The signed prime-factor comparison can also be read off from the two
    cofactors, for all nonexceptional indices. -/
theorem signed_comparison_eq_cofactor_comparison (n : ℕ) (hn : 3 ≤ n) :
    signedComparison n =
      (if (n + 1) / Nat.maxPrimeFac (n + 1) < n / Nat.maxPrimeFac n then 1 else 0) -
        (if n / Nat.maxPrimeFac n < (n + 1) / Nat.maxPrimeFac (n + 1) then 1 else 0) := by
  unfold signedComparison
  simp only [max_prime_order_iff_cofactor_order n hn, max_prime_fall_iff_cofactor_rise n hn]

/-- The signed sieve identity written directly as the two requested divisor sums. -/
theorem signed_comparison_eq_rough_divisor_sums (n : ℕ) (hn : 1 ≤ n) :
    signedComparison n =
      -(∑ d ∈ (n + 1).divisors.filter
          (fun d => 1 < d ∧ Nat.maxPrimeFac n < d.minFac), μ d) +
        ∑ d ∈ n.divisors.filter
          (fun d => 1 < d ∧ Nat.maxPrimeFac (n + 1) < d.minFac), μ d := by
  simpa [roughMobiusSum] using signed_comparison_eq_rough_mobius n hn

/-- The index zero is the only correction to the signed sieve formula. -/
theorem signed_comparison_eq_sieve_with_zero_correction (n : ℕ) :
    signedComparison n = (if n = 0 then 1 else 0) +
      (-roughMobiusSum (n + 1) (Nat.maxPrimeFac n) +
        roughMobiusSum n (Nat.maxPrimeFac (n + 1))) := by
  cases n with
  | zero =>
    simp [signedComparison, roughMobiusSum, Nat.maxPrimeFac_zero, Nat.maxPrimeFac_one,
      Nat.divisors_one, Finset.sum_filter]
  | succ n =>
    simpa using signed_comparison_eq_rough_mobius (n + 1) (by omega)

/-- A finite ordinary (not logarithmically weighted) signed rough-divisor sum. -/
def roughBias (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    ((-roughMobiusSum (n + 1) (Nat.maxPrimeFac n) +
      roughMobiusSum n (Nat.maxPrimeFac (n + 1)) : ℤ) : ℝ)

/-- The existing rise-minus-fall count is the sum of the pointwise signs. -/
theorem rise_sub_fall_eq_sum_signed (N : ℕ) :
    Erdos371Aux.rise N - Erdos371Aux.fall N =
      ∑ n ∈ Finset.range N, (signedComparison n : ℝ) := by
  simp only [Erdos371Aux.rise, Erdos371Aux.fall, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, signedComparison,
    Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, Finset.sum_sub_distrib]

/-- Exact finite arithmetic reduction, including the zero-index correction. -/
theorem rise_sub_fall_eq_roughBias (N : ℕ) :
    Erdos371Aux.rise N - Erdos371Aux.fall N =
      (if 0 < N then 1 else 0) + roughBias N := by
  rw [rise_sub_fall_eq_sum_signed]
  unfold roughBias
  calc
    _ = (∑ n ∈ Finset.range N, (if n = 0 then (1 : ℝ) else 0)) +
        ∑ n ∈ Finset.range N,
          ((-roughMobiusSum (n + 1) (Nat.maxPrimeFac n) +
            roughMobiusSum n (Nat.maxPrimeFac (n + 1)) : ℤ) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      rw [signed_comparison_eq_sieve_with_zero_correction]
      simp
    _ = _ := by simp

/-- The still-unproved ordinary cancellation of the rough-divisor bias would
    imply the conjectured density. This is a conditional reduction, not a proof
    of that cancellation or of the conjecture. -/
theorem hasDensity_of_roughBias_cancellation
    (h : Filter.Tendsto (fun N : ℕ => roughBias N / (N : ℝ))
      Filter.atTop (nhds 0)) :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) := by
  apply Erdos371Aux.hasDensity_of_zero_bias
  have hone : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / N) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hsum : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / N + roughBias N / N)
      Filter.atTop (nhds 0) := by
    simpa using hone.add h
  apply hsum.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  rw [rise_sub_fall_eq_roughBias, if_pos (by omega), add_div]

/-- Conversely, the conjectured density would force the normalized ordinary
    rough-divisor bias to vanish. -/
theorem roughBias_cancellation_of_hasDensity
    (h : {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2)) :
    Filter.Tendsto (fun N : ℕ => roughBias N / (N : ℝ)) Filter.atTop (nhds 0) := by
  have hcard (N : ℕ) :
      (({n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)} ∩ Set.Iio N).ncard : ℝ) =
        Erdos371Aux.rise N := by
    unfold Erdos371Aux.rise
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  have hrise : Filter.Tendsto (fun N : ℕ => Erdos371Aux.rise N / (N : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / 2)) := by
    unfold Set.HasDensity Set.partialDensity at h
    simpa only [Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, hcard] using h
  have htwo : Filter.Tendsto (fun N : ℕ => 2 * (Erdos371Aux.rise N / (N : ℝ)) - 1)
      Filter.atTop (nhds 0) := by
    have ht := (hrise.const_mul (2 : ℝ)).sub_const 1
    norm_num at ht
    exact ht
  have hbias : Filter.Tendsto
      (fun N : ℕ => (Erdos371Aux.rise N - Erdos371Aux.fall N) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    apply htwo.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hc := Erdos371Aux.rises_add_falls N
    field_simp
    linarith
  have hone : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / N) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hdiff : Filter.Tendsto
      (fun N : ℕ => (Erdos371Aux.rise N - Erdos371Aux.fall N) / (N : ℝ) - 1 / N)
      Filter.atTop (nhds 0) := by
    simpa using hbias.sub hone
  apply hdiff.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  rw [rise_sub_fall_eq_roughBias, if_pos (by omega), add_div]
  ring

/-- An exact equivalent form of the density conjecture. The cancellation on
    the right is not established here. -/
theorem hasDensity_iff_roughBias_cancellation :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) ↔
      Filter.Tendsto (fun N : ℕ => roughBias N / (N : ℝ)) Filter.atTop (nhds 0) :=
  ⟨roughBias_cancellation_of_hasDensity, hasDensity_of_roughBias_cancellation⟩

end Erdos371CofactorSieve
