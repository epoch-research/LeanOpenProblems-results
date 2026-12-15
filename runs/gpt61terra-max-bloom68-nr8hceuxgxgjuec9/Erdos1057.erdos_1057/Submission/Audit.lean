import Submission.Spec

/-!
Independent checks of the *definition* in Spec.  No proof below uses either
admitted assertion in Spec.  The final `#print axioms` commands audit that fact.
-/

open Nat Real Filter Set
open scoped Topology

namespace Erdos1057Audit

/-- `IsCarmichael` is exactly the usual unit-group Fermat condition, plus compositeness. -/
theorem carmichael_iff (n : ℕ) :
    IsCarmichael n ↔
      1 < n ∧ ¬ n.Prime ∧
        ∀ b : ℕ, n.Coprime b → b ^ (n - 1) ≡ 1 [MOD n] := by
  constructor
  · intro h
    have h1 : n.FermatPsp 1 := h 1 (by decide) (Nat.coprime_one_right n)
    refine ⟨h1.2.2, h1.2.1, ?_⟩
    intro b hc
    by_cases hb : b = 0
    · subst b
      have hn : n = 1 := (Nat.coprime_zero_right n).mp hc
      exact ((ne_of_gt h1.2.2) hn).elim
    · have hb' : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
      exact (Nat.probablePrime_iff_modEq n hb').mp (h b hb' hc).1
  · rintro ⟨hn, hnp, hp⟩ b hb hc
    exact ⟨(Nat.probablePrime_iff_modEq n hb).mpr (hp b hc), hnp, hn⟩

theorem carmichael_composite {n : ℕ} (h : IsCarmichael n) : 1 < n ∧ ¬ n.Prime := by
  exact ⟨(carmichael_iff n).mp h |>.1, (carmichael_iff n).mp h |>.2.1⟩

/-- The coprime-base Fermat condition is divisibility by the Carmichael function. -/
theorem lambda_dvd_iff_units (n : ℕ) (hn : n ≠ 0) :
    ArithmeticFunction.carmichael n ∣ n - 1 ↔
      ∀ b : ℕ, n.Coprime b → b ^ (n - 1) ≡ 1 [MOD n] := by
  let : NeZero n := ⟨hn⟩
  rw [ArithmeticFunction.carmichael_eq_exponent hn,
    Monoid.exponent_dvd_iff_forall_pow_eq_one]
  constructor
  · intro h b hc
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime b hc.symm
    have hu : u ^ (n - 1) = 1 := h u
    have hz : (b : ZMod n) ^ (n - 1) = 1 := by
      have ht := congrArg (fun v : (ZMod n)ˣ => (v : ZMod n)) hu
      simpa [u] using ht
    apply (ZMod.natCast_eq_natCast_iff (b ^ (n - 1)) 1 n).mp
    simpa only [Nat.cast_pow, Nat.cast_one] using hz
  · intro h u
    let b : ℕ := (u : ZMod n).val
    have hbz : (b : ZMod n) = (u : ZMod n) := ZMod.natCast_zmod_val _
    have hu : IsUnit (b : ZMod n) := by rw [hbz]; exact u.isUnit
    have hc : b.Coprime n := (ZMod.isUnit_iff_coprime b n).mp hu
    have hmod := h b hc.symm
    have hz : (b : ZMod n) ^ (n - 1) = 1 := by
      have ht := (ZMod.natCast_eq_natCast_iff (b ^ (n - 1)) 1 n).mpr hmod
      simpa only [Nat.cast_pow, Nat.cast_one] using ht
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, ← hbz] using hz

/-- The project's predicate is composite `n` with λ(n) ∣ n - 1. -/
theorem carmichael_iff_lambda (n : ℕ) :
    IsCarmichael n ↔ 1 < n ∧ ¬n.Prime ∧ ArithmeticFunction.carmichael n ∣ n - 1 := by
  rw [carmichael_iff]
  constructor
  · rintro ⟨hn, hnp, htest⟩
    exact ⟨hn, hnp, (lambda_dvd_iff_units n (by omega)).mpr htest⟩
  · rintro ⟨hn, hnp, hlam⟩
    exact ⟨hn, hnp, (lambda_dvd_iff_units n (by omega)).mp hlam⟩

/-- For a prime, the Carmichael function is p - 1. -/
theorem lambda_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.carmichael p = p - 1 := by
  by_cases hp2 : p = 2
  · subst p
    have h := ArithmeticFunction.carmichael_two_pow_of_le_two (n := 1) (by norm_num)
    simpa using h
  · have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp hp2
    simpa [Nat.totient_prime hp] using h

/-- For a prime p, p divides λ(p²). -/
theorem prime_dvd_lambda_sq {p : ℕ} (hp : p.Prime) :
    p ∣ ArithmeticFunction.carmichael (p * p) := by
  by_cases hp2 : p = 2
  · subst p
    have h : ArithmeticFunction.carmichael 4 = 2 := by
      simpa using ArithmeticFunction.carmichael_two_pow_of_le_two (n := 2) (by norm_num)
    norm_num [h]
  · have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two 2 hp hp2
    rw [Nat.totient_prime_pow hp (by norm_num)] at h
    simp only [Nat.reduceSub, pow_one] at h
    rw [← pow_two, h]
    exact dvd_mul_right p (p - 1)

/-- Korselt's criterion, for the exact project definition of `IsCarmichael`. -/
theorem carmichael_iff_korselt (n : ℕ) :
    IsCarmichael n ↔ 1 < n ∧ ¬n.Prime ∧ Squarefree n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  constructor
  · intro h
    obtain ⟨hn, hnp, hLam⟩ := (carmichael_iff_lambda n).mp h
    refine ⟨hn, hnp, ?_, ?_⟩
    · apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp hp2n
      have hpLam : p ∣ ArithmeticFunction.carmichael n :=
        (prime_dvd_lambda_sq hp).trans (ArithmeticFunction.carmichael_dvd hp2n)
      have hpn : p ∣ n := (dvd_mul_right p p).trans hp2n
      have hpn' : p ∣ n - 1 := hpLam.trans hLam
      have hpone : p ∣ 1 := by
        have hh := Nat.dvd_sub hpn hpn'
        have heq : n - (n - 1) = 1 := by omega
        rwa [heq] at hh
      exact hp.not_dvd_one hpone
    · intro p hp hpn
      rw [← lambda_prime hp]
      exact (ArithmeticFunction.carmichael_dvd hpn).trans hLam
  · rintro ⟨hn, hnp, hs, hcrit⟩
    apply (carmichael_iff_lambda n).mpr
    refine ⟨hn, hnp, ?_⟩
    let : NeZero n := ⟨by omega⟩
    rw [ArithmeticFunction.carmichael_factorization]
    apply Finset.lcm_dvd
    intro p hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_eq_one_of_squarefree hs hprime hdiv, pow_one, lambda_prime hprime]
    exact hcrit p hprime hdiv


/-- Simultaneous modular congruences combine to the lcm of a finite family. -/
theorem modeq_finset_lcm {a b : ℕ} (s : Finset ℕ)
    (h : ∀ p ∈ s, a ≡ b [MOD p]) : a ≡ b [MOD s.lcm id] := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Nat.modEq_one : a ≡ b [MOD 1])
  | @insert p s hp ih =>
    rw [Finset.lcm_insert]
    apply Nat.mod_lcm (h p (by simp))
    apply ih
    intro q hq
    exact h q (Finset.mem_insert_of_mem hq)

/-- The squarefree product of the prime factors is also their lcm. -/
theorem lcm_prime_factors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    n.primeFactors.lcm id = n := by
  have hc : Set.Pairwise (↑n.primeFactors) (Nat.Coprime.onFun id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr hne
  rw [Finset.lcm_eq_prod hc]
  exact Nat.prod_primeFactors_of_squarefree hn

/-- The exact documented all-bases definition is equivalent to `IsCarmichael`. -/
theorem carmichael_iff_all_bases (n : ℕ) :
    IsCarmichael n ↔ 1 < n ∧ ¬n.Prime ∧
      ∀ b : ℕ, b ^ n ≡ b [MOD n] := by
  constructor
  · intro hc
    obtain ⟨hn, hnp, hs, hcrit⟩ := (carmichael_iff_korselt n).mp hc
    refine ⟨hn, hnp, ?_⟩
    intro b
    have hm : ∀ p ∈ n.primeFactors, b ^ n ≡ b [MOD p] := by
      intro p hp
      obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
      have hInt := Int.ModEq.pow_eq_pow hprime (hcrit p hprime hdiv)
        (show 1 ≤ n by omega) (by norm_num) (b : ℤ)
      apply Int.natCast_modEq_iff.mp
      simpa only [Nat.cast_pow, pow_one] using hInt
    have h := modeq_finset_lcm n.primeFactors hm
    simpa only [lcm_prime_factors_of_squarefree hs] using h
  · rintro ⟨hn, hnp, hall⟩
    intro b hb hc
    refine ⟨?_, hnp, hn⟩
    apply (Nat.probablePrime_iff_modEq n hb).mpr
    have hmul : b ^ (n - 1) * b ≡ 1 * b [MOD n] := by
      simpa only [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega), one_mul] using hall b
    have hcancel := hmul.cancel_right_div_gcd (show 0 < n by omega)
    have hgcd : n.gcd b = 1 := hc
    simpa only [hgcd, Nat.div_one] using hcancel

/-- Every counted set is finite, including at negative real arguments. -/
theorem counting_set_finite (x : ℝ) :
    {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.Finite := by
  apply (Set.finite_Icc 1 ⌊x⌋₊).subset
  intro n hn
  have hn1 := (carmichael_composite hn.1).1
  exact ⟨by omega, (Nat.le_floor_iff' (by omega)).mpr hn.2⟩

/-- In fact this is bounded by the usual number of positive integers up to `x`. -/
theorem counting_le (x : ℝ) (hx : 0 ≤ x) : Erdos1057.carmichaelCounting x ≤ x := by
  have hs : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} ⊆ Icc 1 ⌊x⌋₊ := by
    intro n hn
    have hn1 := (carmichael_composite hn.1).1
    exact ⟨by omega, (Nat.le_floor_iff' (by omega)).mpr hn.2⟩
  have hn : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard ≤ ⌊x⌋₊ := by
    simpa using Set.ncard_le_ncard hs (Set.finite_Icc 1 ⌊x⌋₊)
  have hr : ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast hn
  exact hr.trans (Nat.floor_le hx)

theorem counting_nonneg (x : ℝ) : 0 ≤ Erdos1057.carmichaelCounting x := by
  unfold Erdos1057.carmichaelCounting
  positivity

theorem counting_monotone : Monotone Erdos1057.carmichaelCounting := by
  intro x y hxy
  unfold Erdos1057.carmichaelCounting
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ (counting_set_finite y)
  intro n hn
  exact ⟨hn.1, hn.2.trans hxy⟩

/-- Totalized `log 0 = 0` does not create an upper-bound exception. -/
theorem ratio_le_one (x : ℝ) (hx : 1 < x) :
    Real.log (Erdos1057.carmichaelCounting x) / Real.log x ≤ 1 := by
  by_cases hc : Erdos1057.carmichaelCounting x = 0
  · simp [hc]
  · have hcpos : 0 < Erdos1057.carmichaelCounting x :=
      lt_of_le_of_ne (counting_nonneg x) (Ne.symm hc)
    have hlog := Real.log_le_log hcpos (counting_le x (by linarith))
    apply (div_le_iff₀ (Real.log_pos hx)).2
    simpa using hlog

theorem ratio_nonneg (x : ℝ) (hx : 1 < x) :
    0 ≤ Real.log (Erdos1057.carmichaelCounting x) / Real.log x := by
  apply div_nonneg _ (Real.log_pos hx).le
  unfold Erdos1057.carmichaelCounting
  exact Real.log_natCast_nonneg _

/-- The formal assertion is exactly the family of hard lower bounds. -/
theorem formal_statement_iff_lower_bound :
    (Tendsto (fun x : ℝ ↦ Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
      atTop (𝓝 1)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      x ^ (1 - ε) ≤ Erdos1057.carmichaelCounting x := by
  constructor
  · intro h ε hε
    have hhalf : ∀ᶠ x : ℝ in atTop,
        (1 / 2 : ℝ) < Real.log (Erdos1057.carmichaelCounting x) / Real.log x :=
      h.eventually (Ioi_mem_nhds (by norm_num))
    have hlower : ∀ᶠ x : ℝ in atTop,
        1 - ε < Real.log (Erdos1057.carmichaelCounting x) / Real.log x :=
      h.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hhalf, hlower, eventually_gt_atTop (1 : ℝ)] with x hhalf hlower hx
    have hc_ne : Erdos1057.carmichaelCounting x ≠ 0 := by
      intro hc
      simp only [hc, Real.log_zero, zero_div] at hhalf
      norm_num at hhalf
    have hcpos : 0 < Erdos1057.carmichaelCounting x :=
      lt_of_le_of_ne (counting_nonneg x) (Ne.symm hc_ne)
    have hlog : (1 - ε) * Real.log x ≤ Real.log (Erdos1057.carmichaelCounting x) :=
      (le_div_iff₀ (Real.log_pos hx)).mp hlower.le
    exact (Real.rpow_le_iff_le_log (by linarith : 0 < x) hcpos).mpr hlog
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro a ha
      let ε : ℝ := (1 - a) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      filter_upwards [h ε hε, eventually_gt_atTop (1 : ℝ)] with x hxpow hx
      have hlog : (1 - ε) * Real.log x ≤ Real.log (Erdos1057.carmichaelCounting x) :=
        Real.le_log_of_rpow_le (by linarith : 0 < x) hxpow
      have hratio : 1 - ε ≤ Real.log (Erdos1057.carmichaelCounting x) / Real.log x :=
        (le_div_iff₀ (Real.log_pos hx)).mpr hlog
      have ha' : a < 1 - ε := by dsimp [ε]; linarith
      exact lt_of_lt_of_le ha' hratio
    · intro b hb
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact lt_of_le_of_lt (ratio_le_one x hx) hb

/-- An honest disproof requires a fixed power deficit along arbitrarily large x. -/
theorem disproof_iff_power_deficit :
    ¬ (type_of% @Erdos1057.erdos_1057) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
        Erdos1057.carmichaelCounting x < x ^ (1 - ε) := by
  rw [formal_statement_iff_lower_bound]
  simp only [eventually_atTop]
  push Not
  rfl

/-- The elementary three-prime case of Korselt's construction. -/
theorem three_primes_carmichael {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hpqr : (p * q).Coprime r)
    (hcomp : ¬ (p * q * r).Prime)
    (hpd : p - 1 ∣ p * q * r - 1) (hqd : q - 1 ∣ p * q * r - 1)
    (hrd : r - 1 ∣ p * q * r - 1) : IsCarmichael (p * q * r) := by
  have hn : 1 < p * q * r := by
    calc
      1 < p := hp.one_lt
      _ ≤ p * q := Nat.le_mul_of_pos_right _ hq.pos
      _ ≤ p * q * r := Nat.le_mul_of_pos_right _ hr.pos
  intro b hb hc
  refine ⟨?_, hcomp, hn⟩
  apply (Nat.probablePrime_iff_modEq _ hb).mpr
  have hlocal (u : ℕ) (hu : u.Prime) (hud : u ∣ p * q * r)
      (hud' : u - 1 ∣ p * q * r - 1) : b ^ (p * q * r - 1) ≡ 1 [MOD u] := by
    obtain ⟨k, hk⟩ := hud'
    have hcop : b.Coprime u := hc.symm.coprime_dvd_right hud
    have hmod := (Nat.ModEq.pow_card_sub_one_eq_one hu hcop).pow k
    simp only [← pow_mul, one_pow] at hmod
    simpa only [hk] using hmod
  have h1 : b ^ (p * q * r - 1) ≡ 1 [MOD p] :=
    hlocal p hp (dvd_mul_of_dvd_left (dvd_mul_right p q) r) hpd
  have h2 : b ^ (p * q * r - 1) ≡ 1 [MOD q] :=
    hlocal q hq (dvd_mul_of_dvd_left (dvd_mul_left q p) r) hqd
  have h3 : b ^ (p * q * r - 1) ≡ 1 [MOD r] :=
    hlocal r hr (dvd_mul_left r (p * q)) hrd
  exact (Nat.modEq_and_modEq_iff_modEq_mul hpqr).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨h1, h2⟩, h3⟩

theorem carmichael_561 : IsCarmichael 561 := by
  have h := three_primes_carmichael (p := 3) (q := 11) (r := 17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

theorem carmichael_1105 : IsCarmichael 1105 := by
  have h := three_primes_carmichael (p := 5) (q := 13) (r := 17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- Even the totalized logarithm is eventually applied to a value at least 2. -/
theorem counting_at_least_two (x : ℝ) (hx : 1105 ≤ x) :
    2 ≤ Erdos1057.carmichaelCounting x := by
  have h1 : 1 < {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard := by
    apply (Set.one_lt_ncard_iff (counting_set_finite x)).mpr
    refine ⟨561, 1105, ⟨carmichael_561, ?_⟩, ⟨carmichael_1105, ?_⟩, by decide⟩
    · norm_num only [Nat.cast_ofNat]
      linarith
    · norm_num only [Nat.cast_ofNat]
      exact hx
  have h2 : 2 ≤ {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard := by omega
  unfold Erdos1057.carmichaelCounting
  exact_mod_cast h2

#print axioms carmichael_iff_lambda
#print axioms carmichael_iff_korselt
#print axioms carmichael_iff_all_bases
#print axioms disproof_iff_power_deficit
#print axioms three_primes_carmichael
#print axioms carmichael_561
#print axioms carmichael_1105
#print axioms counting_at_least_two
#print axioms carmichael_iff
#print axioms counting_set_finite
#print axioms counting_le
#print axioms ratio_le_one
#print axioms formal_statement_iff_lower_bound

end Erdos1057Audit
