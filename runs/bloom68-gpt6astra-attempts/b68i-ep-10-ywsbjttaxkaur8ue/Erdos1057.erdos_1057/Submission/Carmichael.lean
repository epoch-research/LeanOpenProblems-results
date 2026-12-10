import FormalConjecturesUtil

/-!
# Arithmetic certificates for Carmichael numbers

This module relates the project's `IsCarmichael` predicate to the Carmichael function
and to Korselt's criterion, and supplies finite arithmetic certificates. It does not
assert any counting asymptotic or infinitude theorem, and does not import `Submission.Spec`.
-/

namespace CarmichaelCertificates

open scoped BigOperators

/-- A Carmichael number is greater than one, as witnessed by the base-one test. -/
theorem gt_one {n : ℕ} (h : IsCarmichael n) : 1 < n :=
  (h 1 (by norm_num) (by simp)).2.2

/-- A Carmichael number is not prime, as witnessed by the base-one test. -/
theorem not_prime {n : ℕ} (h : IsCarmichael n) : ¬ n.Prime :=
  (h 1 (by norm_num) (by simp)).2.1

/-- The project predicate is the usual composite, positive-modulus Fermat criterion. -/
theorem iff_standard (n : ℕ) :
    IsCarmichael n ↔
      1 < n ∧ ¬ n.Prime ∧
      ∀ b : ℕ, 1 ≤ b → n.Coprime b → b ^ (n - 1) ≡ 1 [MOD n] := by
  constructor
  · intro h
    refine ⟨gt_one h, not_prime h, ?_⟩
    intro b hb hnb
    exact (Nat.probablePrime_iff_modEq n hb).mp (h b hb hnb).1
  · rintro ⟨hn, hnp, hmod⟩ b hb hnb
    exact ⟨(Nat.probablePrime_iff_modEq n hb).mpr (hmod b hb hnb), hnp, hn⟩

/-- For a positive modulus, `λ n ∣ m` is equivalent to every positive coprime base
having its `m`th power congruent to one. The representative `u.val + n` also covers
`n = 1`, without treating a zero representative as a positive base. -/
theorem carmichael_dvd_iff_forall_modEq {n m : ℕ} (hn : 0 < n) :
    ArithmeticFunction.carmichael n ∣ m ↔
      ∀ b : ℕ, 1 ≤ b → n.Coprime b → b ^ m ≡ 1 [MOD n] := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [ArithmeticFunction.carmichael_eq_exponent hn.ne',
    Monoid.exponent_dvd_iff_forall_pow_eq_one]
  constructor
  · intro h b _ hb
    have hu := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n))
      (h (ZMod.unitOfCoprime b hb.symm))
    apply (ZMod.natCast_eq_natCast_iff (b ^ m) 1 n).mp
    simpa using hu
  · intro h u
    have hb : 1 ≤ (u : ZMod n).val + n := by omega
    have hc : n.Coprime ((u : ZMod n).val + n) := by
      simpa only [Nat.coprime_add_self_right] using (ZMod.val_coe_unit_coprime u).symm
    have hu := (ZMod.natCast_eq_natCast_iff _ _ n).mpr (h _ hb hc)
    apply Units.ext
    simpa using hu

/-- The exact lambda criterion for the project's Carmichael predicate. -/
theorem iff_carmichael_dvd (n : ℕ) :
    IsCarmichael n ↔
      1 < n ∧ ¬ n.Prime ∧ ArithmeticFunction.carmichael n ∣ n - 1 := by
  rw [iff_standard]
  constructor
  · rintro ⟨hn, hnp, hpow⟩
    exact ⟨hn, hnp, (carmichael_dvd_iff_forall_modEq (by omega)).mpr hpow⟩
  · rintro ⟨hn, hnp, hdvd⟩
    exact ⟨hn, hnp, (carmichael_dvd_iff_forall_modEq (by omega)).mp hdvd⟩

/-- At a prime, the Carmichael function is `p - 1`, including `p = 2`. -/
theorem carmichael_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.carmichael p = p - 1 := by
  by_cases hp₂ : p = 2
  · subst p
    simpa using ArithmeticFunction.carmichael_two_pow_of_le_two (n := 1) (by decide)
  · simpa only [pow_one, Nat.totient_prime hp] using
      ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp hp₂

/-- Every prime divides the Carmichael function of its square; the prime two uses
`λ(4) = 2` rather than the odd-prime-power formula. -/
theorem prime_dvd_carmichael_sq {p : ℕ} (hp : p.Prime) :
    p ∣ ArithmeticFunction.carmichael (p ^ 2) := by
  by_cases hp₂ : p = 2
  · subst p
    rw [ArithmeticFunction.carmichael_two_pow_of_le_two (by decide)]
    norm_num
  · rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two 2 hp hp₂,
      Nat.totient_prime_pow hp (by decide)]
    simp

/-- The divisibility `λ n ∣ n - 1` forces a positive `n` to be squarefree.
Indeed, a prime square divisor would force that prime to divide both `n` and `n - 1`. -/
theorem squarefree_of_carmichael_dvd {n : ℕ} (hn : 0 < n)
    (hLam : ArithmeticFunction.carmichael n ∣ n - 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hpLam : p ∣ ArithmeticFunction.carmichael n :=
    (prime_dvd_carmichael_sq hp).trans
      (ArithmeticFunction.carmichael_dvd (by simpa only [pow_two] using hsq))
  have hpn : p ∣ n := (dvd_mul_right p p).trans hsq
  have hpred : p ∣ n - 1 := hpLam.trans hLam
  have hdiff : p ∣ n - (n - 1) := Nat.dvd_sub hpn hpred
  have heq : n - (n - 1) = 1 := by omega
  exact hp.not_dvd_one (heq ▸ hdiff)

/-- On squarefree natural numbers, lambda is the lcm of the predecessor of each
prime factor. The empty lcm gives `λ(1) = 1`. -/
theorem carmichael_eq_primeFactors_lcm {n : ℕ} (hn : Squarefree n) :
    ArithmeticFunction.carmichael n = n.primeFactors.lcm (fun p => p - 1) := by
  let : NeZero n := ⟨hn.ne_zero⟩
  rw [ArithmeticFunction.carmichael_factorization]
  apply Finset.lcm_congr rfl
  intro p hp
  have hp' := (Nat.mem_primeFactors_of_ne_zero hn.ne_zero).mp hp
  rw [Nat.factorization_eq_one_of_squarefree hn hp'.1 hp'.2, pow_one,
    carmichael_prime hp'.1]

/-- For squarefree `n`, bounding lambda by divisibility is exactly bounding every
prime-factor predecessor by divisibility. -/
theorem carmichael_dvd_iff_prime_sub_one_dvd {n M : ℕ} (hn : Squarefree n) :
    ArithmeticFunction.carmichael n ∣ M ↔
      ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ M := by
  rw [carmichael_eq_primeFactors_lcm hn, Finset.lcm_dvd_iff]
  constructor
  · intro h p hp hpn
    exact h p ((Nat.mem_primeFactors_of_ne_zero hn.ne_zero).mpr ⟨hp, hpn⟩)
  · intro h p hp
    have hp' := (Nat.mem_primeFactors_of_ne_zero hn.ne_zero).mp hp
    exact h p hp'.1 hp'.2

/-- Full Korselt equivalence, including necessity of squarefreeness, for the
project's `IsCarmichael` predicate. -/
theorem iff_korselt (n : ℕ) :
    IsCarmichael n ↔
      1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  rw [iff_carmichael_dvd]
  constructor
  · rintro ⟨hn, hnp, hLam⟩
    have hsq := squarefree_of_carmichael_dvd (by omega : 0 < n) hLam
    exact ⟨hn, hnp, hsq, (carmichael_dvd_iff_prime_sub_one_dvd hsq).mp hLam⟩
  · rintro ⟨hn, hnp, hsq, hprime⟩
    exact ⟨hn, hnp, (carmichael_dvd_iff_prime_sub_one_dvd hsq).mpr hprime⟩

/-- A product indexed by a finite set of primes is squarefree: distinct primes
are coprime, and finsets do not repeat a prime. -/
theorem squarefree_prime_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (hS p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)

/-- Lambda of a finite distinct-prime product is exactly the lcm of `p - 1`. -/
theorem carmichael_prime_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ArithmeticFunction.carmichael (∏ p ∈ S, p) = S.lcm (fun p => p - 1) := by
  rw [carmichael_eq_primeFactors_lcm (squarefree_prime_prod hS), Nat.primeFactors_prod hS]

/-- Divisibility of lambda for a finite prime product can be checked prime by prime. -/
theorem carmichael_prime_prod_dvd_iff {S : Finset ℕ} {M : ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    ArithmeticFunction.carmichael (∏ p ∈ S, p) ∣ M ↔ ∀ p ∈ S, p - 1 ∣ M := by
  rw [carmichael_prime_prod hS, Finset.lcm_dvd_iff]

/-- A nonempty product of primes is greater than one. -/
theorem one_lt_prime_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hne : S.Nonempty) : 1 < ∏ p ∈ S, p := by
  obtain ⟨p, hp⟩ := hne
  have hpos : 0 < ∏ q ∈ S, q := Finset.prod_pos (fun q hq => (hS q hq).pos)
  exact (hS p hp).one_lt.trans_le (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hp))

/-- A finite product containing at least two distinct primes is not prime. -/
theorem not_prime_prime_prod {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hS : ∀ p ∈ S, p.Prime) : ¬ (∏ p ∈ S, p).Prime := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  intro hprime
  have heqp : (∏ r ∈ S, r) = p :=
    (hprime.dvd_iff_eq (hS p hp).ne_one).mp (Finset.dvd_prod_of_mem id hp)
  have heqq : (∏ r ∈ S, r) = q :=
    (hprime.dvd_iff_eq (hS q hq).ne_one).mp (Finset.dvd_prod_of_mem id hq)
  exact hpq (heqp.symm.trans heqq)

/-- Finite distinct-prime certificate: at least two primes, every `p - 1 ∣ M`,
and `M ∣ (∏ p ∈ S, p) - 1` suffice. No counting theorem is assumed. -/
theorem isCarmichael_finset_prod {S : Finset ℕ} {M : ℕ}
    (hcard : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hshift : ∀ p ∈ S, p - 1 ∣ M) (hprod : M ∣ (∏ p ∈ S, p) - 1) :
    IsCarmichael (∏ p ∈ S, p) := by
  apply (iff_carmichael_dvd _).mpr
  refine ⟨one_lt_prime_prod hS (Finset.card_pos.mp (by omega)),
    not_prime_prime_prod hcard hS, ?_⟩
  exact ((carmichael_prime_prod_dvd_iff hS).mpr hshift).trans hprod

/-- Congruence form of the finite distinct-prime certificate. -/
theorem isCarmichael_finset_prod_modEq {S : Finset ℕ} {M : ℕ}
    (hcard : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hshift : ∀ p ∈ S, p - 1 ∣ M) (hprod : (∏ p ∈ S, p) ≡ 1 [MOD M]) :
    IsCarmichael (∏ p ∈ S, p) :=
  isCarmichael_finset_prod hcard hS hshift hprod.symm.dvd'

/-- Factors of the form `k * d + 1` have product congruent to one modulo `k`,
without primality or coprimality hypotheses. -/
theorem prod_modEq_one_of_common_k {S : Finset ℕ} {k : ℕ}
    (hform : ∀ p ∈ S, ∃ d : ℕ, p = k * d + 1) :
    (∏ p ∈ S, p) ≡ 1 [MOD k] := by
  apply Nat.ModEq.prod_one
  intro p hp
  obtain ⟨d, rfl⟩ := hform p hp
  exact Nat.ModEq.modulus_mul_add

/-- Exact quotient test for the modulus `k * L`. For common-`k` factors and
`k > 0`, it is `L ∣ (product - 1) / k`, not merely `L ∣ product - 1`, that
is equivalent to congruence to one modulo `k * L`. No condition on `gcd k L`
is needed. -/
theorem common_k_modEq_iff_quotient_dvd {S : Finset ℕ} {k L : ℕ} (hk : 0 < k)
    (hform : ∀ p ∈ S, ∃ d : ℕ, p = k * d + 1) :
    (∏ p ∈ S, p) ≡ 1 [MOD k * L] ↔ L ∣ ((∏ p ∈ S, p) - 1) / k := by
  have hpos : 0 < ∏ p ∈ S, p := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨d, rfl⟩ := hform p hp
    omega
  have hdvd : k ∣ (∏ p ∈ S, p) - 1 := (prod_modEq_one_of_common_k hform).symm.dvd'
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hpos]
  calc
    k * L ∣ (∏ p ∈ S, p) - 1 ↔ k * L ∣ k * (((∏ p ∈ S, p) - 1) / k) := by
      rw [Nat.mul_div_cancel' hdvd]
    _ ↔ L ∣ ((∏ p ∈ S, p) - 1) / k := Nat.mul_dvd_mul_iff_left hk

/-- General common-`k` certificate: primes `p = k * d + 1` with `d ∣ L` have
`p - 1 ∣ k * L`. Requiring the product to be one modulo `k * L` works even
when `k` and `L` have a nontrivial gcd. -/
theorem isCarmichael_common_k {S : Finset ℕ} {k L : ℕ}
    (hcard : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hform : ∀ p ∈ S, ∃ d : ℕ, d ∣ L ∧ p = k * d + 1)
    (hprod : (∏ p ∈ S, p) ≡ 1 [MOD k * L]) :
    IsCarmichael (∏ p ∈ S, p) := by
  apply isCarmichael_finset_prod_modEq hcard hS (M := k * L) ?_ hprod
  intro p hp
  obtain ⟨d, hd, rfl⟩ := hform p hp
  simpa only [Nat.add_sub_cancel] using Nat.mul_dvd_mul_left k hd

/-- Quotient-divisibility version of the common-`k` certificate, valid without
assuming `k.Coprime L`. -/
theorem isCarmichael_common_k_of_quotient {S : Finset ℕ} {k L : ℕ}
    (hk : 0 < k) (hcard : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hform : ∀ p ∈ S, ∃ d : ℕ, d ∣ L ∧ p = k * d + 1)
    (hquot : L ∣ ((∏ p ∈ S, p) - 1) / k) : IsCarmichael (∏ p ∈ S, p) := by
  apply isCarmichael_common_k hcard hS hform
  apply (common_k_modEq_iff_quotient_dvd hk ?_).mpr hquot
  intro p hp
  obtain ⟨d, _, hd⟩ := hform p hp
  exact ⟨d, hd⟩

/-- The smaller modulus `L` suffices in the common-`k` construction when the
additional hypothesis `k.Coprime L` is available. Without it, the previous
`k * L` or quotient certificates should be used. -/
theorem isCarmichael_common_k_of_coprime {S : Finset ℕ} {k L : ℕ}
    (hcard : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hform : ∀ p ∈ S, ∃ d : ℕ, d ∣ L ∧ p = k * d + 1)
    (hcop : k.Coprime L) (hprod : (∏ p ∈ S, p) ≡ 1 [MOD L]) :
    IsCarmichael (∏ p ∈ S, p) := by
  apply isCarmichael_common_k hcard hS hform
  apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
  refine ⟨prod_modEq_one_of_common_k ?_, hprod⟩
  intro p hp
  obtain ⟨d, _, hd⟩ := hform p hp
  exact ⟨d, hd⟩

/-- Divisor-indexed common-`k` certificate. Positivity of `k` makes
`d ↦ k * d + 1` injective, so distinct divisors give distinct primes. -/
theorem isCarmichael_prod_common_k {D : Finset ℕ} {k L : ℕ}
    (hk : 0 < k) (hcard : 2 ≤ D.card) (hD : ∀ d ∈ D, d ∣ L)
    (hprime : ∀ d ∈ D, (k * d + 1).Prime)
    (hprod : (∏ d ∈ D, (k * d + 1)) ≡ 1 [MOD k * L]) :
    IsCarmichael (∏ d ∈ D, (k * d + 1)) := by
  have hinj : Set.InjOn (fun d : ℕ => k * d + 1) D := by
    intro d _ e _ h
    exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel h)
  have heq : (∏ p ∈ D.image (fun d => k * d + 1), p) = ∏ d ∈ D, (k * d + 1) :=
    Finset.prod_image hinj
  rw [← heq]
  apply isCarmichael_common_k (k := k) (L := L)
  · simpa only [Finset.card_image_of_injOn hinj] using hcard
  · intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    exact hprime d hd
  · intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨d, hD d hd, rfl⟩
  · simpa only [heq] using hprod

/-- For coprime factors greater than one, Carmichael multiplication is exactly
an inverse-residue test modulo the lcm of their lambda values. Neither factor
is assumed to be a Carmichael number. -/
theorem isCarmichael_mul_iff {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : a.Coprime b) :
    IsCarmichael (a * b) ↔
      a * b ≡ 1 [MOD Nat.lcm (ArithmeticFunction.carmichael a)
        (ArithmeticFunction.carmichael b)] := by
  have hab : 1 < a * b := Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, Or.inl ha⟩
  rw [iff_carmichael_dvd, ArithmeticFunction.carmichael_mul hcop]
  constructor
  · intro h
    exact ((Nat.modEq_iff_dvd' hab.le).mpr h.2.2).symm
  · intro h
    exact ⟨hab, Nat.not_prime_mul ha.ne' hb.ne', h.symm.dvd'⟩

/-- With the same exact lambda value `M` on two coprime nontrivial factors,
being Carmichael is equivalent to their residues being multiplicative inverses
modulo `M`. Squarefreeness need not be assumed separately: it follows from the
resulting lambda criterion. -/
theorem isCarmichael_mul_iff_of_common_lambda {a b M : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b)
    (hLa : ArithmeticFunction.carmichael a = M)
    (hLb : ArithmeticFunction.carmichael b = M) :
    IsCarmichael (a * b) ↔ a * b ≡ 1 [MOD M] := by
  rw [isCarmichael_mul_iff ha hb hcop, hLa, hLb, Nat.lcm_self]

/-- A common divisible bound for the two lambda values is enough for the
multiplication certificate. The residues of the two factors must multiply to
one modulo that bound. -/
theorem isCarmichael_mul_of_lambda_dvd {a b M : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b)
    (hLa : ArithmeticFunction.carmichael a ∣ M)
    (hLb : ArithmeticFunction.carmichael b ∣ M)
    (hres : a * b ≡ 1 [MOD M]) : IsCarmichael (a * b) := by
  apply (iff_carmichael_dvd _).mpr
  refine ⟨Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, Or.inl ha⟩,
    Nat.not_prime_mul ha.ne' hb.ne', ?_⟩
  rw [ArithmeticFunction.carmichael_mul hcop]
  exact (Nat.lcm_dvd hLa hLb).trans hres.symm.dvd'

/-- Unit-valued inverse-residue certificate. A unit `u : (ZMod M)ˣ` specifies
both residues, avoiding any implicit assertion that a residue is invertible.
A common multiple of the lambda values suffices. -/
theorem isCarmichael_mul_of_inverse_residues {a b M : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b)
    (hLa : ArithmeticFunction.carmichael a ∣ M)
    (hLb : ArithmeticFunction.carmichael b ∣ M)
    (u : (ZMod M)ˣ) (hresA : (a : ZMod M) = (u : ZMod M))
    (hresB : (b : ZMod M) = (↑(u⁻¹) : ZMod M)) : IsCarmichael (a * b) := by
  apply isCarmichael_mul_of_lambda_dvd ha hb hcop hLa hLb
  apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
  rw [Nat.cast_mul, Nat.cast_one, hresA, hresB]
  exact Units.mul_inv u

/-- Korselt-data multiplication certificate for two coprime squarefree numbers.
Every prime-factor predecessor divides the common modulus, and the two residues
multiply to one modulo it. -/
theorem isCarmichael_mul_of_squarefree {a b M : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b)
    (hsa : Squarefree a) (hsb : Squarefree b)
    (hpa : ∀ p : ℕ, p.Prime → p ∣ a → p - 1 ∣ M)
    (hpb : ∀ p : ℕ, p.Prime → p ∣ b → p - 1 ∣ M)
    (hres : a * b ≡ 1 [MOD M]) : IsCarmichael (a * b) :=
  isCarmichael_mul_of_lambda_dvd ha hb hcop
    ((carmichael_dvd_iff_prime_sub_one_dvd hsa).mpr hpa)
    ((carmichael_dvd_iff_prime_sub_one_dvd hsb).mpr hpb) hres

/-- Disjoint finite sets of primes have coprime products. -/
theorem coprime_prime_prods {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ p ∈ T, p.Prime) (hdisj : Disjoint S T) :
    (∏ p ∈ S, p).Coprime (∏ p ∈ T, p) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  apply (Nat.coprime_primes (hS p hp) (hT q hq)).mpr
  intro heq
  subst q
  exact Finset.disjoint_left.mp hdisj hp hq

/-- Finite-product multiplication certificate: disjoint nonempty prime sets
provide two coprime squarefree products; predecessor divisibility provides a
common lambda bound; inverse residues complete the certificate. -/
theorem isCarmichael_mul_prime_prods {S T : Finset ℕ} {M : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime)
    (hneS : S.Nonempty) (hneT : T.Nonempty) (hdisj : Disjoint S T)
    (hshiftS : ∀ p ∈ S, p - 1 ∣ M) (hshiftT : ∀ p ∈ T, p - 1 ∣ M)
    (hres : (∏ p ∈ S, p) * (∏ p ∈ T, p) ≡ 1 [MOD M]) :
    IsCarmichael ((∏ p ∈ S, p) * (∏ p ∈ T, p)) :=
  isCarmichael_mul_of_lambda_dvd (one_lt_prime_prod hS hneS) (one_lt_prime_prod hT hneT)
    (coprime_prime_prods hS hT hdisj)
    ((carmichael_prime_prod_dvd_iff hS).mpr hshiftS)
    ((carmichael_prime_prod_dvd_iff hT).mpr hshiftT) hres

/-- Unit-valued inverse-residue version for two disjoint nonempty prime products. -/
theorem isCarmichael_mul_prime_prods_of_inverse_residues {S T : Finset ℕ} {M : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime)
    (hneS : S.Nonempty) (hneT : T.Nonempty) (hdisj : Disjoint S T)
    (hshiftS : ∀ p ∈ S, p - 1 ∣ M) (hshiftT : ∀ p ∈ T, p - 1 ∣ M)
    (u : (ZMod M)ˣ) (hresS : (((∏ p ∈ S, p) : ℕ) : ZMod M) = (u : ZMod M))
    (hresT : (((∏ p ∈ T, p) : ℕ) : ZMod M) = (↑(u⁻¹) : ZMod M)) :
    IsCarmichael ((∏ p ∈ S, p) * (∏ p ∈ T, p)) :=
  isCarmichael_mul_of_inverse_residues (one_lt_prime_prod hS hneS)
    (one_lt_prime_prod hT hneT) (coprime_prime_prods hS hT hdisj)
    ((carmichael_prime_prod_dvd_iff hS).mpr hshiftS)
    ((carmichael_prime_prod_dvd_iff hT).mpr hshiftT) u hresS hresT

/-- A small kernel-checked application of the finite certificate:
`561 = 3 * 11 * 17`, with common predecessor multiple `80`. -/
theorem isCarmichael_561 : IsCarmichael 561 := by
  have h := isCarmichael_finset_prod (S := {3, 11, 17}) (M := 80)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

end CarmichaelCertificates
