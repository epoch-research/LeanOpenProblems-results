import Submission.NonTotientsBridge

/-! A general congruence shield for totient fibers. -/

namespace Erdos821.NonTotients

/-- If every divisor of `u` is one modulo every `d+1` with `d ∣ b`, then a
prime predecessor dividing `b*u` already divides `b`. -/
theorem prime_predecessor_dvd_base_of_shield {b u p : ℕ} (hp : p.Prime)
    (hshield : ∀ d, d ∣ b → ∀ v, v ∣ u → v ≡ 1 [MOD (d + 1)])
    (hpred : p - 1 ∣ b * u) : p - 1 ∣ b := by
  obtain ⟨d, v, hd, hv, hdecomp⟩ := exists_dvd_and_dvd_of_dvd_mul hpred
  have hp2 := hp.two_le
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    simp [hd0] at hdecomp
    omega
  have hvpos : 0 < v := by
    by_contra h
    have hv0 : v = 0 := by omega
    simp [hv0] at hdecomp
    omega
  by_cases hv1 : v = 1
  · rw [hv1, mul_one] at hdecomp
    simpa [hdecomp] using hd
  · have hv2 : 2 ≤ v := by omega
    have hmod : d * v + 1 ≡ d + 1 [MOD (d + 1)] := by
      have h := (Nat.ModEq.refl d).mul (hshield d hd v hv)
      simpa using h.add_right 1
    have hdiv : d + 1 ∣ d * v + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      simpa [Nat.ModEq] using hmod
    have hform : p = d * v + 1 := by omega
    have hdivp : d + 1 ∣ p := by simpa [hform] using hdiv
    rcases (Nat.dvd_prime hp).mp hdivp with h | h
    · omega
    · have hgt : d + 1 < d * v + 1 := by nlinarith
      omega

/-- A shield freezes the entire set of candidate predecessor primes. -/
theorem candidate_predecessor_set_eq_of_shield {b u : ℕ}
    (hshield : ∀ d, d ∣ b → ∀ v, v ∣ u → v ≡ 1 [MOD (d + 1)]) :
    {p : ℕ | p.Prime ∧ p - 1 ∣ b * u} = {p : ℕ | p.Prime ∧ p - 1 ∣ b} := by
  ext p
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨hp, prime_predecessor_dvd_base_of_shield hp hshield hd⟩
  · rintro ⟨hp, hd⟩
    exact ⟨hp, hd.trans (dvd_mul_right b u)⟩

/-- The same spectrum preservation holds for every divisor of the base and
of the shielded multiplier. -/
theorem candidate_predecessor_set_eq_of_divisor_shield {b u e v : ℕ}
    (he : e ∣ b) (hv : v ∣ u)
    (hshield : ∀ d, d ∣ b → ∀ w, w ∣ u → w ≡ 1 [MOD (d + 1)]) :
    {p : ℕ | p.Prime ∧ p - 1 ∣ e * v} = {p : ℕ | p.Prime ∧ p - 1 ∣ e} := by
  apply candidate_predecessor_set_eq_of_shield
  intro d hd w hw
  exact hshield d (hd.trans he) w (hw.trans hv)

/-- A large prime factor of the shielded multiplier cannot occur in a totient
whose other prime predecessors come solely from the base. -/
theorem not_totient_mul_of_shield {b u q : ℕ} (hb : 0 < b)
    (hq : q.Prime) (hqu : q ∣ u) (hqbig : b + 1 < q)
    (hshield : ∀ d, d ∣ b → ∀ v, v ∣ u → v ≡ 1 [MOD (d + 1)]) (m : ℕ) :
    Nat.totient m ≠ b * u := by
  intro hm
  have hsupp : ∀ p : ℕ, p.Prime → p ∣ m → p - 1 ∣ b := by
    intro p hp hpm
    exact prime_predecessor_dvd_base_of_shield hp hshield
      (Erdos821Necessary.prime_predecessor_dvd_fibre hm hp hpm)
  have hqphi : q ∣ Nat.totient m := by rw [hm]; exact hqu.trans (dvd_mul_left u b)
  rcases prime_dvd_totient_or_predecessor hq hqphi with hqm | ⟨p, hpm, hqp⟩
  · have hd := hsupp q hq hqm
    have hle : q - 1 ≤ b := Nat.le_of_dvd hb hd
    omega
  · have hp := Nat.prime_of_mem_primeFactors hpm
    have hpm' := Nat.dvd_of_mem_primeFactors hpm
    have hd := hsupp p hp hpm'
    have hpb : p - 1 ≤ b := Nat.le_of_dvd hb hd
    have hp2 := hp.two_le
    have hqle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hqp
    omega

end Erdos821.NonTotients

namespace Erdos821

/-- The specified inverse-totient count vanishes for any shielded product. -/
theorem g_mul_eq_zero_of_shield {b u q : ℕ} (hb : 0 < b)
    (hq : q.Prime) (hqu : q ∣ u) (hqbig : b + 1 < q)
    (hshield : ∀ d, d ∣ b → ∀ v, v ∣ u → v ≡ 1 [MOD (d + 1)]) :
    g (b * u) = 0 := by
  apply (g_eq_zero_iff_empty _).2
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact NonTotients.not_totient_mul_of_shield hb hq hqu hqbig hshield m

/-- For a nontrivial multiplier the largeness of one of its prime factors is
a consequence of the shield, not an additional hypothesis. -/
theorem g_mul_eq_zero_of_full_shield {b u : ℕ} (hb : 0 < b) (hu : 1 < u)
    (hshield : ∀ d, d ∣ b → ∀ v, v ∣ u → v ≡ 1 [MOD (d + 1)]) :
    g (b * u) = 0 := by
  obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  have hmod : q % (b + 1) = 1 := by
    have h := hshield b (dvd_refl b) q hqu
    have h1 : 1 % (b + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [Nat.ModEq, h1] using h
  have hqbig : b + 1 < q := by
    by_contra hnot
    have hle : q ≤ b + 1 := by omega
    rcases eq_or_lt_of_le hle with h | h
    · rw [h, Nat.mod_self] at hmod
      omega
    · have hqmod := Nat.mod_eq_of_lt h
      have hq2 := hq.two_le
      omega
  exact g_mul_eq_zero_of_shield hb hq hqu hqbig hshield

/-- It suffices to check the shield only on the prime factors of the multiplier. -/
theorem g_mul_eq_zero_of_prime_shield {b u : ℕ} (hb : 0 < b) (hu : 1 < u)
    (hprime : ∀ d, d ∣ b → ∀ p ∈ u.primeFactors, p ≡ 1 [MOD (d + 1)]) :
    g (b * u) = 0 := by
  apply g_mul_eq_zero_of_full_shield hb hu
  intro d hd v hv
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by
    intro h
    subst v
    simp only [zero_dvd_iff] at hv
    omega
  rw [Nat.prod_primeFactors_pow_factorization hv0]
  have h : (∏ p ∈ v.primeFactors, p ^ v.factorization p) ≡
      (∏ _p ∈ v.primeFactors, (1 : ℕ)) [MOD (d + 1)] := by
    apply Nat.ModEq.prod
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpu : p ∣ u := hpd.trans hv
    have hpmem : p ∈ u.primeFactors := (Nat.mem_primeFactors).2 ⟨hpprime, hpu, hu0⟩
    have hm := (hprime d hd p hpmem).pow (v.factorization p)
    simpa using hm
  simpa using h

/-- The lcm of the possible predecessor primes over the base. -/
def shieldModulus (b : ℕ) : ℕ := b.divisors.lcm (fun d => d + 1)

/-- If the multiplier is built from primes congruent to one modulo the lcm
of `d+1` for all `d ∣ b`, then the product has an empty totient fiber. -/
theorem g_mul_eq_zero_of_shield_modulus {b u : ℕ} (hb : 0 < b) (hu : 1 < u)
    (hprime : ∀ p ∈ u.primeFactors, p ≡ 1 [MOD (shieldModulus b)]) :
    g (b * u) = 0 := by
  apply g_mul_eq_zero_of_prime_shield hb hu
  intro d hd p hp
  have hb0 : b ≠ 0 := by omega
  have hdiv : d + 1 ∣ shieldModulus b := by
    unfold shieldModulus
    exact Finset.dvd_lcm (Nat.mem_divisors.mpr ⟨hd, hb0⟩)
  exact (hprime p hp).of_dvd hdiv

/-- The shielding modulus is nonzero. -/
theorem shieldModulus_ne_zero (b : ℕ) : shieldModulus b ≠ 0 := by
  unfold shieldModulus
  apply Finset.lcm_ne_zero_iff.mpr
  intro d hd
  omega

/-- A single prime in the shielding progression produces a non-totient. -/
theorem g_mul_prime_eq_zero_of_shield_modulus {b q : ℕ} (hb : 0 < b)
    (hq : q.Prime) (hmod : q ≡ 1 [MOD (shieldModulus b)]) :
    g (b * q) = 0 := by
  apply g_mul_eq_zero_of_shield_modulus hb hq.one_lt
  intro p hp
  have hpd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.dvd_prime hq).mp hpd with h | h
  · have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  · subst p
    exact hmod

/-- Every positive integer has infinitely many multiples with empty totient
fibers. Dirichlet supplies primes in the required shielding progression. -/
theorem infinite_zeros_among_multiples (b : ℕ) (hb : 0 < b) :
    {n : ℕ | b ∣ n ∧ g n = 0}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨q, hqN, hq, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (q := shieldModulus b) (a := 1)
      (shieldModulus_ne_zero b) (by simp)
  refine ⟨b * q, ⟨dvd_mul_right b q, g_mul_prime_eq_zero_of_shield_modulus hb hq hmod⟩, ?_⟩
  have hle : q ≤ b * q := by
    calc
      q = 1 * q := by simp
      _ ≤ b * q := Nat.mul_le_mul_right q (by omega)
  omega

end Erdos821

#print axioms Erdos821.NonTotients.prime_predecessor_dvd_base_of_shield
#print axioms Erdos821.NonTotients.candidate_predecessor_set_eq_of_shield
#print axioms Erdos821.NonTotients.candidate_predecessor_set_eq_of_divisor_shield
#print axioms Erdos821.NonTotients.not_totient_mul_of_shield
#print axioms Erdos821.g_mul_eq_zero_of_shield

#print axioms Erdos821.g_mul_eq_zero_of_full_shield

#print axioms Erdos821.g_mul_eq_zero_of_prime_shield
#print axioms Erdos821.g_mul_eq_zero_of_shield_modulus
#print axioms Erdos821.infinite_zeros_among_multiples


