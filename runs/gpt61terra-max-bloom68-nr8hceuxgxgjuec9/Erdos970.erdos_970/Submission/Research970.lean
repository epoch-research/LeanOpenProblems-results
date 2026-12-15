import Submission.Audit
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.ChineseRemainder

/-! Auxiliary results for Erdős 970, independent of the `sorry`-backed statements. -/
namespace Erdos970Research

open Erdos970 Erdos970Audit

/-- Allowing more prime factors can only increase the uniform gap. -/
theorem function_monotone : Monotone jacobsthalFunction := by
  intro k l hkl
  apply (bound_iff_function_le k (jacobsthalFunction l)).mp
  intro n hn hc a
  exact function_is_bound l n hn (le_trans hc hkl) a

/-- The prime divisors of a factorial are precisely the primes up to its index. -/
theorem primeFactors_factorial (x : ℕ) :
    x.factorial.primeFactors = Nat.primesLE x := by
  ext p
  simp only [Nat.mem_primeFactors, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hpf, _⟩
    exact ⟨hp.dvd_factorial.mp hpf, hp⟩
  · rintro ⟨hpx, hp⟩
    exact ⟨hp, hp.dvd_factorial.mpr hpx, x.factorial_ne_zero⟩

/-- The interval `[2,x]`, with modulus `x!`, yields a lower bound for the
uniform function at the prime-counting index. -/
theorem primeCounting_le_function (x : ℕ) :
    x ≤ jacobsthalFunction (Nat.primeCounting x) := by
  by_contra h
  have hlt : jacobsthalFunction (Nat.primeCounting x) < x := by omega
  have hcard : x.factorial.primeFactors.card ≤ Nat.primeCounting x := by
    rw [primeFactors_factorial, Nat.primesLE_card_eq_primeCounting]
  obtain ⟨i, hi, hci⟩ := function_is_bound (Nat.primeCounting x)
    x.factorial (Nat.factorial_pos x) hcard 2
  have hcNat : (2 + i).Coprime x.factorial := by
    have heq : (2 : ℤ) + (i : ℤ) = ((2 + i : ℕ) : ℤ) := by exact_mod_cast rfl
    rw [heq, Int.natAbs_natCast] at hci
    exact hci
  have hdiv : 2 + i ∣ x.factorial := Nat.dvd_factorial (by omega) (by omega)
  exact (Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2 + i) dvd_rfl hdiv) hcNat

/-- With zero-based `Nat.nth`, this is `p_(k+1) - 1 ≤ h(k)`. -/
theorem nth_prime_pred_le_function (k : ℕ) :
    Nat.nth Nat.Prime k - 1 ≤ jacobsthalFunction k := by
  have h := primeCounting_le_function (Nat.nth Nat.Prime k - 1)
  simpa only [Nat.primeCounting_sub_one, Nat.primeCounting'_nth_eq] using h

/-- A finite residue-class formulation: no assignment of a single forbidden
residue to each of at most `k` distinct primes covers all offsets `< m`. -/
def ResidueSieveBound (k m : ℕ) : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → s.card ≤ k → ∀ r : ℕ → ℕ,
    ∃ i : ℕ, i < m ∧ ∀ p ∈ s, ¬ p ∣ r p + i

/-- The actual Jacobsthal specification is equivalent to arbitrary prime-residue
sieves. The difficult implication uses the Chinese remainder theorem. -/
theorem sieve_bound_iff (k m : ℕ) : ResidueSieveBound k m ↔ IsJacobsthalBound k m := by
  constructor
  · intro h
    apply (int_iff_nat_starts k m).mpr
    intro n hn hcard a
    have hs : ∀ p ∈ n.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
    obtain ⟨i, hi, havoid⟩ := h n.primeFactors hs hcard (fun _ => a)
    refine ⟨i, hi, (coprime_iff_avoids_prime_factors (a + i) n (ne_of_gt hn)).mpr ?_⟩
    exact havoid
  · intro h s hs hcard r
    let N : ℕ := ∏ p ∈ s, p
    have hN : 0 < N := by
      dsimp [N]
      exact Finset.prod_pos (fun p hp => (hs p hp).pos)
    have hNcard : N.primeFactors.card ≤ k := by
      dsimp [N]
      rw [Nat.primeFactors_prod hs]
      exact hcard
    have hne : ∀ p ∈ s, id p ≠ 0 := fun p hp => (hs p hp).ne_zero
    have hpw : (s : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq
    let a := Nat.chineseRemainderOfFinset r id s hne hpw
    obtain ⟨i, hi, hci⟩ := (int_iff_nat_starts k m).mp h N hN hNcard a
    refine ⟨i, hi, ?_⟩
    intro p hp hdiv
    have hpN : p ∣ N := by
      dsimp [N]
      exact Finset.dvd_prod_of_mem id hp
    have hpCoprime : p.Coprime ((a : ℕ) + i) := (hci.coprime_dvd_right hpN).symm
    have hmod : ((a : ℕ) + i) ≡ r p + i [MOD p] := (a.property p hp).add_right i
    have hpdiv : p ∣ (a : ℕ) + i := Nat.modEq_zero_iff_dvd.mp
      (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
    exact ((hs p hp).coprime_iff_not_dvd.mp hpCoprime) hpdiv

/-- A residue-sieve proof at quadratic length would prove the exact supplied
conjecture, and the equivalence also describes the obstruction to a disproof. -/
theorem spec_iff_quadratic_residue_sieve :
    (type_of% @Erdos970.erdos_970) ↔ ∃ A : ℕ, 0 < A ∧
      ∀ k : ℕ, 0 < k → ResidueSieveBound k (A * k ^ 2) := by
  rw [spec_type_iff_nat_interval_bound]
  simp only [sieve_bound_iff]

/-- A stronger, geometric-looking sufficient criterion: each interval contains
`k+1` pairwise-coprime integers. -/
def PairwiseIntervalBound (k m : ℕ) : Prop :=
  ∀ a : ℕ, ∃ v : Fin (k + 1) → ℕ,
    (∀ t, ∃ i : ℕ, i < m ∧ v t = a + i) ∧
    (∀ t u, t ≠ u → (v t).Coprime (v u))

/-- A prime divisor of the modulus can divide at most one of the pairwise-coprime
members, so there is a survivor by pigeonhole. -/
theorem bound_of_pairwise_interval (k m : ℕ) (h : PairwiseIntervalBound k m) :
    IsJacobsthalBound k m := by
  apply (int_iff_nat_starts k m).mpr
  intro n hn hncard a
  obtain ⟨v, hv, hpair⟩ := h a
  obtain ⟨t, ht⟩ := coprime_among_pairwise k n (ne_of_gt hn) hncard v hpair
  obtain ⟨i, hi, heq⟩ := hv t
  exact ⟨i, hi, heq ▸ ht⟩

/-- A quadratic pairwise-coprime-packing theorem would directly imply the
specification's quadratic bound. This is an implication, not a proof that
such a packing theorem holds. -/
theorem spec_of_quadratic_pairwise
    (h : ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k → PairwiseIntervalBound k (A * k ^ 2)) :
    (type_of% @Erdos970.erdos_970) := by
  apply spec_type_iff_nat_interval_bound.mpr
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A, hA, ?_⟩
  intro k hk
  exact bound_of_pairwise_interval k (A * k ^ 2) (h k hk)

/-- A quadratic disproof is equivalent to prime-residue coverings of arbitrarily
large quadratic multiples; a fixed counterexample or a superlinear lower bound
is not enough. -/
theorem neg_spec_iff_residue_coverings :
    (¬ (type_of% @Erdos970.erdos_970)) ↔ ∀ A : ℕ, 0 < A →
      ∃ k : ℕ, 0 < k ∧ ∃ s : Finset ℕ,
        (∀ p ∈ s, p.Prime) ∧ s.card ≤ k ∧ ∃ r : ℕ → ℕ,
          ∀ i : ℕ, i < A * k ^ 2 → ∃ p ∈ s, p ∣ r p + i := by
  rw [spec_iff_quadratic_residue_sieve]
  simp only [ResidueSieveBound]
  push Not
  rfl

/-- If every prime factor is larger than `k`, `k+1` consecutive naturals
already contain an element coprime to the modulus. -/
theorem rough_interval_nat (k n : ℕ) (hn : n ≠ 0)
    (hcard : n.primeFactors.card ≤ k)
    (hlarge : ∀ p ∈ n.primeFactors, k < p) (a : ℕ) :
    ∃ i : ℕ, i < k + 1 ∧ (a + i).Coprime n := by
  classical
  by_contra hno
  have each_prime (t : Fin (k + 1)) : ∃ p ∈ n.primeFactors, p ∣ a + (t : ℕ) := by
    have hnc : ¬ (a + (t : ℕ)).Coprime n := by
      intro hc
      exact hno ⟨t, t.isLt, hc⟩
    obtain ⟨p, hp, hpt, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, hpt⟩
  choose p hp_mem hp_div using each_prime
  have pinj : Function.Injective p := by
    intro t u htu
    have ht0 : a + (t : ℕ) ≡ 0 [MOD p t] := Nat.modEq_zero_iff_dvd.mpr (hp_div t)
    have hu0 : a + (u : ℕ) ≡ 0 [MOD p t] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      simpa [htu] using hp_div u
    have htuN : (t : ℕ) ≡ (u : ℕ) [MOD p t] :=
      Nat.ModEq.add_left_cancel' a (ht0.trans hu0.symm)
    apply Fin.ext
    exact htuN.eq_of_lt_of_lt
      (lt_of_le_of_lt (Nat.le_of_lt_succ t.isLt) (hlarge _ (hp_mem t)))
      (lt_of_le_of_lt (Nat.le_of_lt_succ u.isLt) (hlarge _ (hp_mem t)))
  have hc := Fintype.card_le_of_injective
    (fun t : Fin (k + 1) => (⟨p t, hp_mem t⟩ : ↥n.primeFactors))
    (by
      intro t u h
      apply pinj
      exact congrArg Subtype.val h)
  have hc' : k + 1 ≤ n.primeFactors.card := by simpa using hc
  omega

/-- The same rough-modulus bound for all integer starts. -/
theorem rough_interval_int (k n : ℕ) (hn : 0 < n)
    (hcard : n.primeFactors.card ≤ k)
    (hlarge : ∀ p ∈ n.primeFactors, k < p) (a : ℤ) :
    ∃ i : ℕ, i < k + 1 ∧ (a + i).natAbs.Coprime n := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  let r : ℕ := (a % (n : ℤ)).toNat
  have hr : (r : ℤ) = a % (n : ℤ) := by
    dsimp [r]
    exact Int.toNat_of_nonneg (Int.emod_nonneg a hnz)
  obtain ⟨i, hi, hci⟩ := rough_interval_nat k n (ne_of_gt hn) hcard hlarge r
  refine ⟨i, hi, (coprime_shift_mod a i n).mpr ?_⟩
  rw [← hr]
  simpa only [← Int.natCast_add, Int.natAbs_natCast] using hci

private theorem shifted_dvd_of_left (p q i : ℕ) (hp : 1 ≤ p)
    (hi : i ≤ q - 1) (hdiv : p ∣ (q - 1) - i) :
    p ∣ (p - 1) * (q - 1) + i := by
  have hm : (p - 1) * (q - 1) + (q - 1) = p * (q - 1) := by
    calc
      (p - 1) * (q - 1) + (q - 1) = (p - 1) * (q - 1) + 1 * (q - 1) := by simp
      _ = (p - 1 + 1) * (q - 1) := by rw [Nat.add_mul]
      _ = p * (q - 1) := by rw [Nat.sub_add_cancel hp]
  have hsub : (q - 1) - i + i = q - 1 := Nat.sub_add_cancel hi
  have h := Nat.dvd_sub (dvd_mul_right p (q - 1)) hdiv
  have heq : p * (q - 1) - ((q - 1) - i) = (p - 1) * (q - 1) + i := by omega
  rwa [heq] at h

private theorem shifted_dvd_of_right (p q i : ℕ) (hp : 1 ≤ p)
    (hi : q - 1 ≤ i) (hdiv : p ∣ i - (q - 1)) :
    p ∣ (p - 1) * (q - 1) + i := by
  have hm : (p - 1) * (q - 1) + (q - 1) = p * (q - 1) := by
    calc
      (p - 1) * (q - 1) + (q - 1) = (p - 1) * (q - 1) + 1 * (q - 1) := by simp
      _ = (p - 1 + 1) * (q - 1) := by rw [Nat.add_mul]
      _ = p * (q - 1) := by rw [Nat.sub_add_cancel hp]
  have heq : (p - 1) * (q - 1) + i = p * (q - 1) + (i - (q - 1)) := by omega
  rw [heq]
  exact dvd_add (dvd_mul_right p (q - 1)) hdiv

/-- Two distinct primes `q < r`, with `q` odd, give a covered interval of
length `2q-1` using only primes at most `r`. The two exceptional offsets
`q-2` and `q` are assigned to `q` and `r`; the other offsets are covered by
prime divisors of their distance from the center. -/
theorem two_mul_prime_le_function_primeCounting (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hq3 : 3 ≤ q) (hqr : q < r) :
    2 * q ≤ jacobsthalFunction (Nat.primeCounting r) := by
  classical
  by_contra h
  have hle : jacobsthalFunction (Nat.primeCounting r) ≤ 2 * q - 1 := by omega
  have hsieve : ResidueSieveBound (Nat.primeCounting r) (2 * q - 1) :=
    (sieve_bound_iff _ _).mpr ((bound_iff_function_le _ _).mpr hle)
  let s := Nat.primesLE r
  have hs : ∀ p ∈ s, p.Prime := fun _ hp => Nat.prime_of_mem_primesLE hp
  have hscard : s.card ≤ Nat.primeCounting r := by
    dsimp [s]
    rw [Nat.primesLE_card_eq_primeCounting]
  let res (p : ℕ) := if p = q then 2 else if p = r then r - q else (p - 1) * (q - 1)
  obtain ⟨i, hi, havoid⟩ := hsieve s hs hscard res
  have hqin : q ∈ s := Nat.mem_primesLE.mpr ⟨le_of_lt hqr, hq⟩
  have hrin : r ∈ s := Nat.mem_primesLE.mpr ⟨le_rfl, hr⟩
  have h2in : 2 ∈ s := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  by_cases hminus : i = q - 2
  · have hd : q ∣ res q + i := by
      simp only [res, if_pos rfl]
      have : 2 + i = q := by omega
      rw [this]
    exact havoid q hqin hd
  by_cases hplus : i = q
  · have hd : r ∣ res r + i := by
      have hrq : r ≠ q := by omega
      have hresr : res r = r - q := by simp [res, hrq]
      rw [hresr]
      have : r - q + i = r := by omega
      rw [this]
    exact havoid r hrin hd
  by_cases hcenter : i = q - 1
  · have h2q : 2 ≠ q := by omega
    have h2r : 2 ≠ r := by omega
    have hd : 2 ∣ res 2 + i := by
      simp only [res, if_neg h2q, if_neg h2r]
      refine ⟨q - 1, ?_⟩
      simp only [show (2 : ℕ) - 1 = 1 by decide, one_mul]
      rw [hcenter]
      omega
    exact havoid 2 h2in hd
  by_cases hleft : i < q - 1
  · let d := q - 1 - i
    have hd2 : 2 ≤ d := by dsimp [d]; omega
    have hdlt : d < q := by dsimp [d]; omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
    have hple : p ≤ d := Nat.le_of_dvd (by omega) hpd
    have hplt : p < q := lt_of_le_of_lt hple hdlt
    have hpin : p ∈ s := Nat.mem_primesLE.mpr ⟨by omega, hp⟩
    have hpq : p ≠ q := by omega
    have hpr : p ≠ r := by omega
    have hd : p ∣ res p + i := by
      simp only [res, if_neg hpq, if_neg hpr]
      exact shifted_dvd_of_left p q i (by have := hp.two_le; omega) (by omega) hpd
    exact havoid p hpin hd
  · let d := i - (q - 1)
    have hd2 : 2 ≤ d := by dsimp [d]; omega
    have hdlt : d < q := by dsimp [d]; omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
    have hple : p ≤ d := Nat.le_of_dvd (by omega) hpd
    have hplt : p < q := lt_of_le_of_lt hple hdlt
    have hpin : p ∈ s := Nat.mem_primesLE.mpr ⟨by omega, hp⟩
    have hpq : p ≠ q := by omega
    have hpr : p ≠ r := by omega
    have hd : p ∣ res p + i := by
      simp only [res, if_neg hpq, if_neg hpr]
      exact shifted_dvd_of_right p q i (by have := hp.two_le; omega) (by omega) hpd
    exact havoid p hpin hd

/-- Kanold's elementary primorial lower bound, now for the specification's
uniform function: `2 p_(k-1) ≤ h(k)` for `k ≥ 2`. -/
theorem two_mul_previous_prime_le_function (k : ℕ) (hk : 2 ≤ k) :
    2 * Nat.nth Nat.Prime (k - 2) ≤ jacobsthalFunction k := by
  rcases eq_or_lt_of_le hk with hk2 | hk3
  · subst k
    simp [function_two]
  · let q := Nat.nth Nat.Prime (k - 2)
    let r := Nat.nth Nat.Prime (k - 1)
    have hq : q.Prime := Nat.prime_nth_prime _
    have hr : r.Prime := Nat.prime_nth_prime _
    have hq3 : 3 ≤ q := by
      have hidx : 1 ≤ k - 2 := by omega
      have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hidx
      simpa [q] using hm
    have hqr : q < r := by
      dsimp [q, r]
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
    have hpr : Nat.primeCounting r = k := by
      change Nat.count Nat.Prime (Nat.nth Nat.Prime (k - 1) + 1) = k
      rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
      omega
    have hw := two_mul_prime_le_function_primeCounting q r hq hr hq3 hqr
    rw [hpr] at hw
    exact hw

/-- A simple uniform consequence, sharp at `k = 1,2,3`. -/
theorem two_mul_le_function (k : ℕ) : 2 * k ≤ jacobsthalFunction k := by
  by_cases hk : k < 2
  · interval_cases k <;> simp [function_zero, function_one]
  · have hk2 : 2 ≤ k := by omega
    have hp := Nat.add_two_le_nth_prime (k - 2)
    have hp' : k ≤ Nat.nth Nat.Prime (k - 2) := by omega
    exact (Nat.mul_le_mul_left 2 hp').trans (two_mul_previous_prime_le_function k hk2)

open Filter
open scoped Nat.Prime

/-- Chebyshev's prime-counting estimate turns the factorial construction into a
superlinear lower bound of order `k log k`. -/
theorem eventually_klogk_le :
    ∀ᶠ k : ℕ in atTop,
      (k : ℝ) * Real.log (k : ℝ) ≤ (Real.log 4 + 1) * (jacobsthalFunction k : ℝ) := by
  have hCheb : ∀ᶠ x : ℕ in atTop,
      (x.primeCounting : ℝ) ≤ (Real.log 4 + 1) * (x : ℝ) / Real.log (x : ℝ) := by
    have hh := (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop).eventually
      (Chebyshev.eventually_primeCounting_le (ε := (1 : ℝ)) (by norm_num))
    simpa only [Nat.floor_natCast] using hh
  obtain ⟨N, hN⟩ := (eventually_atTop).mp hCheb
  filter_upwards [eventually_ge_atTop (max N 2)] with k hk
  let x := Nat.nth Nat.Prime k - 1
  have hkx : k + 1 ≤ x := by
    have h := Nat.add_two_le_nth_prime k
    dsimp [x]
    omega
  have hxN : N ≤ x := by omega
  have hk2 : 2 ≤ k := by omega
  have hx2 : 2 ≤ x := by omega
  have hxpi : x.primeCounting = k := by simp [x]
  have hcheb := hN x hxN
  rw [hxpi] at hcheb
  have hxpos : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hbound : (k : ℝ) * Real.log (x : ℝ) ≤ (Real.log 4 + 1) * (x : ℝ) :=
    (le_div_iff₀ hxpos).mp hcheb
  have hlog : Real.log (k : ℝ) ≤ Real.log (x : ℝ) := by
    apply Real.log_le_log (by exact_mod_cast (show 0 < k by omega))
    exact_mod_cast (show k ≤ x by omega)
  have hconst : 0 ≤ Real.log 4 + 1 := by positivity
  have hlower : (x : ℝ) ≤ (jacobsthalFunction k : ℝ) := by
    exact_mod_cast nth_prime_pred_le_function k
  calc
    (k : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
    _ ≤ (Real.log 4 + 1) * (x : ℝ) := hbound
    _ ≤ (Real.log 4 + 1) * (jacobsthalFunction k : ℝ) :=
      mul_le_mul_of_nonneg_left hlower hconst

/-- No linear bound works, even eventually. This is far short of a quadratic disproof. -/
theorem eventually_gt_linear (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, A * (k : ℝ) < (jacobsthalFunction k : ℝ) := by
  have hlog : ∀ᶠ k : ℕ in atTop, (Real.log 4 + 1) * A < Real.log (k : ℝ) :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
        (eventually_gt_atTop _)
  filter_upwards [eventually_klogk_le, hlog, eventually_ge_atTop (1 : ℕ)] with k hkl hklog hk1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hcpos : 0 < Real.log 4 + 1 := by positivity
  have hmul := mul_lt_mul_of_pos_left hklog hkpos
  nlinarith

#print axioms two_mul_le_function
#print axioms two_mul_previous_prime_le_function
#print axioms two_mul_prime_le_function_primeCounting
#print axioms bound_of_pairwise_interval
#print axioms spec_of_quadratic_pairwise
#print axioms sieve_bound_iff
#print axioms neg_spec_iff_residue_coverings
#print axioms spec_iff_quadratic_residue_sieve
#print axioms rough_interval_nat
#print axioms rough_interval_int
#print axioms eventually_gt_linear
#print axioms eventually_klogk_le
#print axioms function_monotone
#print axioms primeFactors_factorial
#print axioms primeCounting_le_function
#print axioms nth_prime_pred_le_function

end Erdos970Research
