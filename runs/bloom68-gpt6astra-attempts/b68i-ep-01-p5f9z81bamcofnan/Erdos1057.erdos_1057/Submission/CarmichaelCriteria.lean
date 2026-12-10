import FormalConjecturesUtil

/-! Elementary Carmichael criteria. -/
open Nat

namespace Erdos1057.Auxiliary

theorem isCarmichael_iff_lambda_dvd {n : ℕ} :
    IsCarmichael n ↔ 1 < n ∧ ¬ n.Prime ∧ ArithmeticFunction.carmichael n ∣ n - 1 := by
  constructor
  · intro h
    have hn : 1 < n := (h 1 le_rfl (by simp)).2.2
    refine ⟨hn, (h 1 le_rfl (by simp)).2.1, ?_⟩
    have hn0 : n ≠ 0 := by omega
    let : NeZero n := ⟨hn0⟩
    rw [ArithmeticFunction.carmichael_eq_exponent hn0,
      Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro u
    have hc := ZMod.val_coe_unit_coprime u
    have hv : 1 ≤ (u : ZMod n).val := by
      by_contra! hv
      have hz : (u : ZMod n).val = 0 := by omega
      simp only [hz, Nat.coprime_zero_left] at hc
      omega
    have hp := (h (u : ZMod n).val hv hc.symm).1
    have hm := (Nat.probablePrime_iff_modEq n hv).mp hp
    have he := (ZMod.natCast_eq_natCast_iff _ _ n).mpr hm
    apply Units.ext
    simpa using he
  · rintro ⟨hn, hc, hd⟩ b hb hcop
    refine ⟨?_, hc, hn⟩
    apply (Nat.probablePrime_iff_modEq n hb).mpr
    apply (ZMod.natCast_eq_natCast_iff _ _ n).mp
    have hn0 : n ≠ 0 := by omega
    rw [ArithmeticFunction.carmichael_eq_exponent hn0,
      Monoid.exponent_dvd_iff_forall_pow_eq_one] at hd
    have hh := congrArg (fun u : (ZMod n)ˣ ↦ (u : ZMod n))
      (hd (ZMod.unitOfCoprime b hcop.symm))
    simpa using hh

lemma lambda_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.carmichael p = p - 1 := by
  by_cases hp2 : p = 2
  · subst p
    simpa using (ArithmeticFunction.carmichael_two_pow_of_le_two (n := 1) (by omega))
  · simpa [Nat.totient_prime hp] using
      (ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp hp2)

lemma prime_dvd_lambda_sq {p : ℕ} (hp : p.Prime) :
    p ∣ ArithmeticFunction.carmichael (p ^ 2) := by
  by_cases hp2 : p = 2
  · subst p
    rw [ArithmeticFunction.carmichael_two_pow_of_le_two (n := 2) (by omega)]
    norm_num
  · rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two 2 hp hp2,
      Nat.totient_prime_pow hp (by omega)]
    simp

lemma lambda_dvd_pred_squarefree {n : ℕ} (hn : 1 < n)
    (hd : ArithmeticFunction.carmichael n ∣ n - 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have hpsq : p ^ 2 ∣ n := by simpa only [pow_two] using hpp
  have hpd : p ∣ n - 1 := (prime_dvd_lambda_sq hp).trans
    ((ArithmeticFunction.carmichael_dvd hpsq).trans hd)
  have hp1 : p ∣ 1 := by
    have h := Nat.dvd_sub hpn hpd
    simpa only [Nat.sub_sub_self hn.le] using h
  exact hp.not_dvd_one hp1

/-- Korselt's criterion in the exact predicate used in the problem. -/
theorem isCarmichael_iff_korselt {n : ℕ} :
    IsCarmichael n ↔ 1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  rw [isCarmichael_iff_lambda_dvd]
  constructor
  · rintro ⟨hn, hnp, hd⟩
    refine ⟨hn, hnp, lambda_dvd_pred_squarefree hn hd, ?_⟩
    intro p hp hpn
    rw [← lambda_prime hp]
    exact (ArithmeticFunction.carmichael_dvd hpn).trans hd
  · rintro ⟨hn, hnp, hsq, hp⟩
    refine ⟨hn, hnp, ?_⟩
    let : NeZero n := ⟨by omega⟩
    rw [ArithmeticFunction.carmichael_factorization]
    apply Finset.lcm_dvd
    intro p hpn
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hpn
    rw [Nat.factorization_eq_one_of_squarefree hsq hprime hdiv, pow_one,
      lambda_prime hprime]
    exact hp p hprime hdiv

lemma isCarmichael_561 : IsCarmichael 561 := by
  apply isCarmichael_iff_lambda_dvd.mpr
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h3 : ArithmeticFunction.carmichael 3 = 2 := by
    have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 (by norm_num : Nat.Prime 3)
      (by norm_num : 3 ≠ 2)
    simpa [Nat.totient_prime (by norm_num : Nat.Prime 3)] using h
  have h11 : ArithmeticFunction.carmichael 11 = 10 := by
    have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 (by norm_num : Nat.Prime 11)
      (by norm_num : 11 ≠ 2)
    simpa [Nat.totient_prime (by norm_num : Nat.Prime 11)] using h
  have h17 : ArithmeticFunction.carmichael 17 = 16 := by
    have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 (by norm_num : Nat.Prime 17)
      (by norm_num : 17 ≠ 2)
    simpa [Nat.totient_prime (by norm_num : Nat.Prime 17)] using h
  have h561 : ArithmeticFunction.carmichael 561 = 80 := by
    rw [show 561 = 3 * (11 * 17) by norm_num,
      ArithmeticFunction.carmichael_mul (by norm_num : Nat.Coprime 3 (11 * 17)),
      ArithmeticFunction.carmichael_mul (by norm_num : Nat.Coprime 11 17), h3, h11, h17]
    norm_num
  rw [h561]
  norm_num


end Erdos1057.Auxiliary
