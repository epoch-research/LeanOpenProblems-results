import Submission.Audit

/-!
Elementary, independently auditable structural results for Erdős 1057.
These do not use either admitted assertion in `Submission.Spec`.
-/

open Nat

namespace Erdos1057Constructive

/-- If a Carmichael number is `m*p`, then `p-1` divides the cofactor `m-1`. -/
theorem prime_divides_cofactor_sub_one {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hc : IsCarmichael (m * p)) : p - 1 ∣ m - 1 := by
  obtain ⟨_, _, _, hcrit⟩ := (Erdos1057Audit.carmichael_iff_korselt (m * p)).mp hc
  have hdiv : p - 1 ∣ m * p - 1 := hcrit p hp (dvd_mul_left p m)
  have hpmod : p ≡ 1 [MOD p - 1] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hp.one_lt.le).mpr
    exact dvd_refl _
  have hnmod : m * p ≡ 1 [MOD p - 1] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by nlinarith [hp.one_lt] : 1 ≤ m * p)).mpr
    exact hdiv
  have hmprod : m * p ≡ m [MOD p - 1] := by
    simpa using hpmod.mul_left m
  have hmone : m ≡ 1 [MOD p - 1] := hmprod.symm.trans hnmod
  exact (Nat.modEq_iff_dvd' hm).mp hmone.symm

/-- Every proper cofactor has the explicit form `1 + j*(p-1)` with positive `j`. -/
theorem cofactor_form {m p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hc : IsCarmichael (m * p)) : ∃ j : ℕ, 0 < j ∧ m = 1 + j * (p - 1) := by
  obtain ⟨j, hj⟩ := prime_divides_cofactor_sub_one hm.le hp hc
  have hjpos : 0 < j := by
    by_contra h
    have hj0 : j = 0 := by omega
    subst j
    simp at hj
    omega
  refine ⟨j, hjpos, ?_⟩
  calc
    m = (m - 1) + 1 := by omega
    _ = (p - 1) * j + 1 := by rw [hj]
    _ = 1 + j * (p - 1) := by ring

/-- A product of two distinct primes cannot be a Carmichael number. -/
theorem not_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ IsCarmichael (p * q) := by
  intro h
  have hpdiv : p - 1 ∣ q - 1 :=
    prime_divides_cofactor_sub_one hq.one_lt.le hp (by simpa [mul_comm] using h)
  have hqdiv : q - 1 ∣ p - 1 :=
    prime_divides_cofactor_sub_one hp.one_lt.le hq h
  have heq : p - 1 = q - 1 := Nat.dvd_antisymm hpdiv hqdiv
  have hpp := hp.one_lt
  have hqq := hq.one_lt
  have : p = q := by omega
  exact hpq this

/-- Squarefreeness eliminates the repeated-prime case as well. -/
theorem not_two_prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ IsCarmichael (p * q) := by
  by_cases hpq : p = q
  · subst q
    intro h
    obtain ⟨_, _, hs, _⟩ := (Erdos1057Audit.carmichael_iff_korselt (p * p)).mp h
    exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (dvd_refl (p * p))
  · exact not_semiprime hp hq hpq

/-- Every prime factor is strictly smaller than its cofactor. -/
theorem prime_lt_cofactor {m p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hc : IsCarmichael (m * p)) : p < m := by
  obtain ⟨j, hjpos, hj⟩ := cofactor_form hm hp hc
  have hmul : p - 1 ≤ j * (p - 1) := Nat.le_mul_of_pos_left _ hjpos
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have hle : p ≤ m := by omega
  have hne : p ≠ m := by
    intro h
    have hc' : IsCarmichael (p * p) := by simpa only [← h] using hc
    exact (not_two_prime_product hp hp) hc'
  exact Nat.lt_of_le_of_ne hle hne

/-- In particular, a prime factor of a Carmichael number has square less than the number. -/
theorem prime_square_lt {m p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hc : IsCarmichael (m * p)) : p * p < m * p :=
  Nat.mul_lt_mul_of_pos_right (prime_lt_cofactor hm hp hc) hp.pos

/-- Chernick's three-linear-form construction, with no primality assumption hidden. -/
theorem chernick (k : ℕ) (hk : 0 < k)
    (hp : Nat.Prime (6 * k + 1)) (hq : Nat.Prime (12 * k + 1))
    (hr : Nat.Prime (18 * k + 1)) :
    IsCarmichael ((6 * k + 1) * (12 * k + 1) * (18 * k + 1)) := by
  have hpq : (6 * k + 1).Coprime (12 * k + 1) :=
    (Nat.coprime_primes hp hq).mpr (by omega)
  have hpr : (6 * k + 1).Coprime (18 * k + 1) :=
    (Nat.coprime_primes hp hr).mpr (by omega)
  have hqr : (12 * k + 1).Coprime (18 * k + 1) :=
    (Nat.coprime_primes hq hr).mpr (by omega)
  have hcomp : ¬ Nat.Prime ((6 * k + 1) * (12 * k + 1) * (18 * k + 1)) := by
    apply Nat.not_prime_mul _ hr.ne_one
    have hle : 6 * k + 1 ≤ (6 * k + 1) * (12 * k + 1) :=
      Nat.le_mul_of_pos_right _ hq.pos
    have hgt := hp.one_lt
    omega
  have hexp : (6 * k + 1) * (12 * k + 1) * (18 * k + 1) =
      36 * k * (36 * k ^ 2 + 11 * k + 1) + 1 := by ring
  have hsub : (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 =
      36 * k * (36 * k ^ 2 + 11 * k + 1) := by rw [hexp]; omega
  have h6 : 6 * k + 1 - 1 ∣ (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 := by
    simp only [Nat.add_sub_cancel]
    rw [hsub]
    refine ⟨6 * (36 * k ^ 2 + 11 * k + 1), ?_⟩
    ring
  have h12 : 12 * k + 1 - 1 ∣ (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 := by
    simp only [Nat.add_sub_cancel]
    rw [hsub]
    refine ⟨3 * (36 * k ^ 2 + 11 * k + 1), ?_⟩
    ring
  have h18 : 18 * k + 1 - 1 ∣ (6 * k + 1) * (12 * k + 1) * (18 * k + 1) - 1 := by
    simp only [Nat.add_sub_cancel]
    rw [hsub]
    refine ⟨2 * (36 * k ^ 2 + 11 * k + 1), ?_⟩
    ring
  exact Erdos1057Audit.three_primes_carmichael hp hq hr hpq (hpr.mul_left hqr)
    hcomp h6 h12 h18

/-- The `k=1` instance is the classical Carmichael number 1729. -/
theorem carmichael_1729 : IsCarmichael 1729 := by
  have h := chernick 1 (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- The `k=6` instance is another genuine Carmichael number. -/
theorem carmichael_294409 : IsCarmichael 294409 := by
  have h := chernick 6 (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- A concrete radimichael number need not be Carmichael. -/
theorem not_carmichael_85 : ¬ IsCarmichael 85 := by
  intro h
  obtain ⟨_, _, _, hcrit⟩ := (Erdos1057Audit.carmichael_iff_korselt 85).mp h
  have hbad := hcrit 17 (by norm_num) (by norm_num)
  norm_num at hbad
/-- The radical of Euler's totient at 85 divides 84, unlike λ(85). -/
theorem radimichael_85 : UniqueFactorizationMonoid.radical (Nat.totient 85) ∣ 85 - 1 := by
  have hphi : Nat.totient 85 = 64 := by
    rw [show 85 = 5 * 17 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 17)]
  have hrad : UniqueFactorizationMonoid.radical (64 : ℕ) = 2 := by
    calc
      UniqueFactorizationMonoid.radical (64 : ℕ) =
          UniqueFactorizationMonoid.radical ((2 : ℕ) ^ 6) := by norm_num
      _ = 2 := by
        simpa using (UniqueFactorizationMonoid.radical_pow_of_prime Nat.prime_two.prime
          (by decide : (6 : ℕ) ≠ 0))
  rw [hphi, hrad]
  norm_num

/-- The Novak-Carmichael exponent condition holds at 6, while `IsCarmichael 6` fails. -/
theorem novak_not_carmichael_6 : ArithmeticFunction.carmichael 6 ∣ 6 ∧ ¬ IsCarmichael 6 := by
  have hlam : ArithmeticFunction.carmichael 6 = 2 := by
    rw [show 6 = 2 * 3 by norm_num, ArithmeticFunction.carmichael_mul (by norm_num),
      Erdos1057Audit.lambda_prime (by norm_num : Nat.Prime 2),
      Erdos1057Audit.lambda_prime (by norm_num : Nat.Prime 3)]
    norm_num
  constructor
  · rw [hlam]
    norm_num
  · simpa using (not_semiprime (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num))


/-- Dropping the coprimality restriction from the exponent `n-1` definition makes it empty. -/
theorem no_all_base_fermat_exponent {n : ℕ} (hn : 1 < n) :
    ¬ ∀ b : ℕ, b ^ (n - 1) ≡ 1 [MOD n] := by
  intro h
  have hmod := h n
  have hp : n ∣ n ^ (n - 1) := dvd_pow_self n (by omega)
  have hz : n ^ (n - 1) % n = 0 := Nat.mod_eq_zero_of_dvd hp
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt hn
  unfold Nat.ModEq at hmod
  rw [hz, h1] at hmod
  omega

#print axioms prime_divides_cofactor_sub_one
#print axioms cofactor_form
#print axioms not_semiprime
#print axioms not_two_prime_product
#print axioms prime_lt_cofactor
#print axioms prime_square_lt
#print axioms chernick
#print axioms carmichael_1729
#print axioms carmichael_294409
#print axioms not_carmichael_85
#print axioms radimichael_85
#print axioms novak_not_carmichael_6
#print axioms no_all_base_fermat_exponent

end Erdos1057Constructive
