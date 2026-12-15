import Submission.Counts
import Submission.EulerMean

/-!
# The inverse of the ideal-counting function

An inverse Euler factor at a nonzero prime ideal `P` removes all multiples of `P`
from the ideal count. Only primes above `p` affect the coefficients at powers of `p`.
-/

noncomputable section

open NumberField IsDedekindDomain ArithmeticFunction

namespace Erdos975
namespace IdealMobius

variable {K : Type} [Field K] [NumberField K]

private lemma norm_primePow (P : HeightOneSpectrum (𝓞 K)) : IsPrimePow P.asIdeal.absNorm := by
  obtain ⟨p, k, hk, -, hp, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal
  exact (isPrimePow_nat_iff _).mpr ⟨p, k, hp, hk, he.symm⟩

/-- The polynomial `1 - X` in the variable indexed by the norm of `P`. -/
private def factor (P : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℝ :=
  ofPowerSeries P.asIdeal.absNorm (1 - PowerSeries.X)

private lemma eval_X {q : ℕ} (hq : 1 < q) (n : ℕ) :
    ofPowerSeries q (PowerSeries.X : PowerSeries ℝ) n = if n = q then 1 else 0 := by
  by_cases h : ∃ i : ℕ, q ^ i = n
  · obtain ⟨i, rfl⟩ := h
    have hi : q ^ i = q ↔ i = 1 := by simpa using (Nat.pow_right_inj (m := i) (n := 1) hq)
    simp only [ofPowerSeries_apply_pow hq, PowerSeries.coeff_X, hi]
  · have hn : n ≠ q := fun he => h ⟨1, by rw [pow_one, he]⟩
    rw [ofPowerSeries_apply hq, Function.extend_apply' _ _ _ h, if_neg hn, Pi.zero_apply]

private lemma factor_mul_apply (P : HeightOneSpectrum (𝓞 K)) (f : ArithmeticFunction ℝ) (n : ℕ) :
    (factor P * f) n =
      f n - if P.asIdeal.absNorm ∣ n then f (n / P.asIdeal.absNorm) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [factor, map_sub, map_one, sub_mul, one_mul, sub_eq_add_neg,
    ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (ofPowerSeries P.asIdeal.absNorm (PowerSeries.X : PowerSeries ℝ) · * f ·)]
  simp only [eval_X (norm_primePow P).one_lt, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Nat.mem_divisors, hn, ne_eq, not_false_eq_true, and_true, sub_eq_add_neg]

/-- Ideals still counted after sieving out the primes in `s`. -/
private def sieved (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) : Set (Ideal (𝓞 K)) :=
  {I | I.absNorm = n ∧ ∀ P ∈ s, ¬ P.asIdeal ∣ I}

private lemma mul_mem_sieved {s : Finset (HeightOneSpectrum (𝓞 K))}
    {P : HeightOneSpectrum (𝓞 K)} (hP : P ∉ s) {n : ℕ} (hd : P.asIdeal.absNorm ∣ n)
    {I : Ideal (𝓞 K)} :
    P.asIdeal * I ∈ sieved s n ↔ I ∈ sieved s (n / P.asIdeal.absNorm) := by
  simp only [sieved, Set.mem_ofPred_eq, map_mul]
  constructor
  · rintro ⟨hn, hi⟩
    exact ⟨Nat.eq_div_of_mul_eq_right (norm_primePow P).ne_zero hn,
      fun Q hQ h => hi Q hQ (dvd_mul_of_dvd_right h _)⟩
  · rintro ⟨hn, hi⟩
    refine ⟨by rw [hn, Nat.mul_div_cancel' hd], fun Q hQ h => ?_⟩
    rcases Q.prime.dvd_or_dvd h with h | h
    · have he : P = Q := HeightOneSpectrum.ext
        (P.isMaximal.eq_of_le Q.isPrime.ne_top (Ideal.le_of_dvd h))
      exact hP (he.symm ▸ hQ)
    · exact hi Q hQ h

/-- Multiplication by `P` bijects the smaller norm fiber with the multiples of `P`. -/
private lemma ncard_multiples {s : Finset (HeightOneSpectrum (𝓞 K))}
    {P : HeightOneSpectrum (𝓞 K)} (hP : P ∉ s) (n : ℕ) :
    (sieved s n ∩ {I | P.asIdeal ∣ I}).ncard =
      if P.asIdeal.absNorm ∣ n then (sieved s (n / P.asIdeal.absNorm)).ncard else 0 := by
  split_ifs with hd
  · symm
    refine Set.ncard_congr (fun I _ => P.asIdeal * I) ?_ ?_ ?_
    · exact fun I hI => ⟨(mul_mem_sieved hP hd).mpr hI, dvd_mul_right _ _⟩
    · exact fun _ _ _ _ he => mul_left_cancel₀ P.prime.ne_zero he
    · rintro I ⟨hi, J, rfl⟩
      exact ⟨J, (mul_mem_sieved hP hd).mp hi, rfl⟩
  · have he : sieved s n ∩ {I | P.asIdeal ∣ I} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro I ⟨⟨hi, -⟩, h⟩
      exact hd (hi ▸ map_dvd Ideal.absNorm h)
    rw [he, Set.ncard_empty]

private lemma prod_mul_idealCount (s : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ} (hn : n ≠ 0) :
    ((∏ P ∈ s, factor P) * idealCount K) n = ((sieved s n).ncard : ℝ) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, one_mul, idealCount_apply K hn, ← Nat.card_coe_set_eq]
    simp [sieved, -Nat.card_coe_set_eq]
    rfl
  | @insert P s hP ih =>
    have he : sieved (insert P s) n = sieved s n \ (sieved s n ∩ {I | P.asIdeal ∣ I}) := by
      ext I
      simp only [sieved, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff,
        Finset.forall_mem_insert]
      tauto
    have hfin : (sieved s n).Finite :=
      (Ideal.finite_setOfPred_absNorm_eq n).subset fun _ h => h.1
    rw [Finset.prod_insert hP, mul_assoc, factor_mul_apply, ih hn, he,
      Set.ncard_sdiff Set.inter_subset_left (hfin.inter_of_left _),
      Nat.cast_sub (Set.ncard_le_ncard Set.inter_subset_left hfin), ncard_multiples hP]
    split_ifs with hd
    · rw [ih (Nat.div_ne_zero_iff.mpr
        ⟨(norm_primePow P).ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩)]
    · rw [Nat.cast_zero]

private lemma ncard_sieved_all (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ)
    (hs : ∀ P : HeightOneSpectrum (𝓞 K), P.asIdeal.absNorm ∣ n → P ∈ s) :
    (sieved s n).ncard = if n = 1 then 1 else 0 := by
  have he : sieved s n = {I : Ideal (𝓞 K) | I = ⊤ ∧ n = 1} := by
    ext I
    constructor
    · rintro ⟨hi, h⟩
      have ht : I = ⊤ := by
        by_contra hne
        obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
        let P : HeightOneSpectrum (𝓞 K) :=
          ⟨M, hM.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int M⟩
        exact h P (hs P (hi ▸ Ideal.absNorm_dvd_absNorm_of_le hIM)) (Ideal.dvd_iff_le.mpr hIM)
      exact ⟨ht, by rw [← hi, ht, Ideal.absNorm_top]⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨Ideal.absNorm_top, fun P _ hd =>
        P.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hd))⟩
  rw [he]
  by_cases hn : n = 1 <;> simp [hn]

variable (K) in
private def invCount : ArithmeticFunction ℝ := eulerProduct (factor (K := K))

private lemma invCount_mult : (invCount K).IsMultiplicative :=
  isMultiplicative_eulerProduct (factor (K := K)) fun P =>
    isMultiplicative_ofPowerSeries_of_isPrimePow _ (norm_primePow P)
      (1 - PowerSeries.X : PowerSeries ℝ) (by simp)

private lemma prod_mul_of_not_dvd (s : Finset (HeightOneSpectrum (𝓞 K)))
    (f : ArithmeticFunction ℝ) (n : ℕ) (hs : ∀ P ∈ s, ¬ P.asIdeal.absNorm ∣ n) :
    ((∏ P ∈ s, factor P) * f) n = f n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert P s hP ih =>
    rw [Finset.prod_insert hP, mul_assoc, factor_mul_apply,
      if_neg (hs P (Finset.mem_insert_self ..)), sub_zero]
    exact ih fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ)

open Filter in
/-- At `n` it suffices to use any finite set containing the primes whose norms divide `n`. -/
private lemma invCount_local (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ)
    (hs : ∀ P : HeightOneSpectrum (𝓞 K), P.asIdeal.absNorm ∣ n → P ∈ s) :
    invCount K n = (∏ P ∈ s, factor P) n := by
  classical
  have h : ∀ᶠ t : Finset (HeightOneSpectrum (𝓞 K)) in atTop,
      (∏ P ∈ t, factor P) n = invCount K n :=
    tendsTo_eulerProduct_ofPowerSeries (fun P : HeightOneSpectrum (𝓞 K) => P.asIdeal.absNorm)
      (fun _ => (1 - PowerSeries.X : PowerSeries ℝ)) (by simp) n
  obtain ⟨t, ht, hst⟩ := (h.and (eventually_ge_atTop s)).exists
  rw [← ht, ← Finset.prod_sdiff hst]
  exact prod_mul_of_not_dvd _ _ _ fun P hP hd => (Finset.mem_sdiff.mp hP).2 (hs P hd)

private lemma invCount_inverse : idealCount K * invCount K = 1 := by
  rw [mul_comm]
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let s := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (R := 𝓞 K) n).toFinset
  have hs (P : HeightOneSpectrum (𝓞 K)) (hd : P.asIdeal.absNorm ∣ n) : P ∈ s :=
    (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  calc
    _ = ((∏ P ∈ s, factor P) * idealCount K) n := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdiv := Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hd)
      rw [invCount_local s d.1 (fun P hp => hs P (hp.trans hdiv))]
    _ = (1 : ArithmeticFunction ℝ) n := by
      rw [prod_mul_idealCount s hn, ncard_sieved_all s n hs, ArithmeticFunction.one_apply]
      split <;> simp

variable (K) in
/-- All powers of `p` can use the same product. The number of factors is bounded
by the degree, by the sum of ramification indices times inertia degrees. -/
private lemma invCount_prime_pow {p : ℕ} (hp : p.Prime) :
    ∃ s : Finset (HeightOneSpectrum (𝓞 K)), s.card ≤ Module.finrank ℚ K ∧
      ∀ j : ℕ, invCount K (p ^ j) = (∏ P ∈ s, factor P) (p ^ j) := by
  have : Fact p.Prime := ⟨hp⟩
  let q := Ideal.span {(p : ℤ)}
  have hfin := IsDedekindDomain.primesOver_finite q (𝓞 K)
  have ht := hfin.preimage HeightOneSpectrum.asIdeal_injective.injOn
  refine ⟨ht.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ ht, ← RingOfIntegers.rank]
    apply le_trans (Set.ncard_le_ncard_of_injOn HeightOneSpectrum.asIdeal
      (fun _ h => h) HeightOneSpectrum.asIdeal_injective.injOn hfin)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_ones, ← Ideal.sum_ramification_inertia_eq_finrank q (𝓞 K)]
    exact Finset.sum_le_sum fun Q _ => Nat.mul_pos (Q.val.ramificationIdx_pos ℤ)
      (Q.val.inertiaDeg_pos ℤ)
  · intro j
    apply invCount_local
    intro P hP
    rw [Set.Finite.mem_toFinset]
    refine ⟨P.isPrime, (Ideal.liesOver_iff _ _).mpr ?_⟩
    have : NeZero P.asIdeal := ⟨P.prime.ne_zero⟩
    have hr := Nat.absNorm_under_prime P.asIdeal
    have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp
      (hr.dvd_of_dvd_pow ((Int.absNorm_under_dvd_absNorm P.asIdeal).trans hP))
    simpa only [he] using Int.ideal_span_absNorm_eq_self (P.asIdeal.under ℤ)

private lemma prod_bound (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    |(∏ P ∈ s, factor P) n| ≤ (2 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, ArithmeticFunction.one_apply, Finset.card_empty, pow_zero]
    split <;> simp
  | @insert P s hP ih =>
    rw [Finset.prod_insert hP, factor_mul_apply, Finset.card_insert_of_notMem hP, pow_succ, mul_two]
    refine (abs_sub _ _).trans (add_le_add (ih n) ?_)
    split
    · exact ih _
    · rw [abs_zero]; positivity

private lemma eFactor_one {p : ℕ} (hp : p.Prime) : eFactor 1 p = 1 := by
  rw [eFactor, tsum_eq_single 0]
  · simp [wTerm]
  · intro i hi
    simp [wTerm, hp.ne_one, hi]

private lemma eFactor_factor {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 K)) :
    0 < eFactor (factor P) p := by
  let q := P.asIdeal.absNorm
  have hq : 1 < q := (norm_primePow P).one_lt
  have hf (i : ℕ) : wTerm (factor P) p (i + 1) =
      if p ^ (i+1) = q then -1 / (q : ℝ) else 0 := by
    rw [wTerm, factor, map_sub, map_one, sub_eq_add_neg, ArithmeticFunction.add_apply,
      ArithmeticFunction.neg_apply, eval_X hq, ArithmeticFunction.one_apply,
      if_neg (show p ^ (i+1) ≠ 1 by simp [hp.ne_one]), zero_add]
    change (-(if p ^ (i+1) = q then 1 else (0 : ℝ))) / _ = _
    split_ifs with h <;> simp [*]
  have hm : (factor P).IsMultiplicative :=
    isMultiplicative_ofPowerSeries_of_isPrimePow _ (norm_primePow P) (1 - PowerSeries.X : PowerSeries ℝ)
      (by simp)
  have hb (j : ℕ) : |factor P (p ^ j)| ≤ 2 := by simpa using prod_bound {P} (p ^ j)
  rw [eFactor, (wTerm_summable hp hb).tsum_eq_zero_add,
    show wTerm (factor P) p 0 = 1 by simp [wTerm, hm.1]]
  simp_rw [hf]
  by_cases he : ∃ i : ℕ, p ^ (i+1) = q
  · obtain ⟨i, hi⟩ := he
    simp_rw [show ∀ j : ℕ, p ^ (j+1) = q ↔ j = i from fun j => by
      rw [← hi, Nat.pow_right_inj hp.one_lt, Nat.add_right_cancel_iff]]
    rw [tsum_ite_eq i (fun _ => -1 / (q : ℝ)), neg_div, ← sub_eq_add_neg]
    rw [one_div]; exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq))
  · push Not at he
    simp [he]

private lemma eFactor_prod {p : ℕ} (hp : p.Prime) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    0 < eFactor (∏ P ∈ s, factor P) p := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, eFactor_one hp]; exact one_pos
  | @insert P s hP ih =>
    rw [Finset.prod_insert hP, eFactor_mul hp (wTerm_summable hp (C := 2) <| fun j =>
      by simpa using prod_bound {P} (p ^ j)) (wTerm_summable hp (fun j => prod_bound s (p ^ j)))]
    exact mul_pos (eFactor_factor hp P) ih

end IdealMobius

open IdealMobius in
/-- The Dirichlet inverse of the ideal count is multiplicative, with uniformly bounded
coefficients at prime powers and positive Euler factors at 1. -/
theorem idealCount_inverse (K : Type) [Field K] [NumberField K] :
    ∃ (b : ArithmeticFunction ℝ) (C : ℕ), b.IsMultiplicative ∧ idealCount K * b = 1 ∧
      (∀ p : ℕ, p.Prime → ∀ j : ℕ, |b (p ^ j)| ≤ C) ∧
      (∀ p : ℕ, p.Prime → 0 < eFactor b p) := by
  refine ⟨invCount K, 2 ^ Module.finrank ℚ K, invCount_mult, invCount_inverse, ?_, ?_⟩
  · intro p hp j
    obtain ⟨s, hs, he⟩ := invCount_prime_pow K hp
    rw [he, Nat.cast_pow, Nat.cast_ofNat]
    exact (prod_bound s _).trans (pow_le_pow_right₀ (by norm_num) hs)
  · intro p hp
    obtain ⟨s, -, he⟩ := invCount_prime_pow K hp
    simpa only [eFactor, wTerm, ← he] using eFactor_prod hp s

end Erdos975
