import FormalConjecturesForMathlib.NumberTheory.Carmichael

namespace Erdos1057

open ArithmeticFunction (carmichael carmichael_dvd)

private theorem carmichael_dvd_pred {z : ℕ} (h : IsCarmichael z) (hz : 1 < z) :
    carmichael z ∣ z - 1 := by
  let : NeZero z := ⟨by omega⟩
  let : Fact (1 < z) := ⟨hz⟩
  rw [ArithmeticFunction.carmichael_eq_exponent', Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro u
  have hv : 1 ≤ (u : ZMod z).val := ZMod.val_pos.mpr u.ne_zero
  have hpr := (h _ hv (ZMod.val_coe_unit_coprime u).symm).1
  have hmod := (Nat.probablePrime_iff_modEq z hv).mp hpr
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one] at hmod
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact hmod

private theorem carmichael_small_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≤ 2) :
    carmichael (p ^ k) = (p ^ k).totient := by
  rcases eq_or_ne p 2 with rfl | hp₂
  · exact ArithmeticFunction.carmichael_two_pow_of_le_two_eq_totient hk
  · exact ArithmeticFunction.carmichael_pow_of_prime_ne_two k hp hp₂

private theorem prime_pred_dvd_carmichael {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    p - 1 ∣ carmichael n := by
  have hc := carmichael_small_prime_pow hp (show 1 ≤ 2 by decide)
  rw [pow_one, Nat.totient_prime hp] at hc
  rw [← hc]
  exact carmichael_dvd hpn

private theorem squarefree_of_carmichael_dvd {z : ℕ} (hz : 1 < z) (hc : carmichael z ∣ z - 1) :
    Squarefree z := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  have hpz : p ∣ z := dvd_of_mul_right_dvd hsq
  rw [← sq] at hsq
  have hdiv := (carmichael_dvd hsq).trans hc
  rw [carmichael_small_prime_pow hp le_rfl, Nat.totient_prime_pow_succ hp 1, pow_one] at hdiv
  have hpred : p ∣ z - 1 := dvd_of_mul_right_dvd hdiv
  apply hp.not_dvd_one
  rw [Nat.dvd_add_iff_right hpred, Nat.sub_add_cancel hz.le]
  exact hpz

private theorem prime_sq_le_of_carmichael_dvd {z p : ℕ} (hz : 1 < z) (hnp : ¬z.Prime)
    (hc : carmichael z ∣ z - 1) (hp : p.Prime) (hpz : p ∣ z) : p ^ 2 ≤ z := by
  have hmod : 1 ≡ z [MOD p - 1] :=
    (Nat.modEq_iff_dvd' hz.le).mpr ((prime_pred_dvd_carmichael hp hpz).trans hc)
  obtain ⟨m, rfl⟩ := hpz
  have hm : 1 < m := by
    by_contra! hm
    interval_cases m
    · simp at hz
    · simp [hp] at hnp
  -- The cofactor is congruent to 1 modulo p - 1, so it is at least p.
  have hmmod : 1 ≡ m [MOD p - 1] := by
    simpa only [one_mul] using hmod.trans ((Nat.modEq_sub hp.one_le).mul_right m)
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hm) hmmod.dvd'
  rw [sq]
  exact Nat.mul_le_mul_left p (by omega)

theorem necessary_divisor {z D : ℕ} (h : IsCarmichael z) (hD : 1 < D) (hl : D ≤ z)
    (hu : z ≤ D^8) : ∃ d : ℕ, d ∣ z ∧ D ≤ d ∧ d ≤ D^5 ∧ Squarefree d ∧
      0 < ArithmeticFunction.carmichael d ∧ ArithmeticFunction.carmichael d ∣ z-1 ∧
      ∀ p ∈ d.primeFactors, p-1 ∣ ArithmeticFunction.carmichael d := by
  have hz := hD.trans_le hl
  have hnp : ¬z.Prime := (h 1 le_rfl (Nat.coprime_one_right z)).2.1
  have hc := carmichael_dvd_pred h hz
  have hex : ∃ d : ℕ, d ∣ z ∧ D ≤ d := ⟨z, dvd_rfl, hl⟩
  let d := Nat.find hex
  obtain ⟨hdz, hDd⟩ : d ∣ z ∧ D ≤ d := Nat.find_spec hex
  have hcd := (carmichael_dvd hdz).trans hc
  refine ⟨d, hdz, hDd, ?_, (squarefree_of_carmichael_dvd hz hc).squarefree_of_dvd hdz,
    Nat.pos_of_dvd_of_pos hcd (Nat.sub_pos_of_lt hz), hcd, ?_⟩
  · -- Removing any prime factor from this least divisor makes it smaller than D.
    have hd := hD.trans_le hDd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd.ne'
    have hm : d / p < D := by
      have hlt : d / p < d := Nat.div_lt_self (by omega) hp.one_lt
      exact lt_of_not_ge fun hge =>
        Nat.find_min hex hlt ⟨(Nat.div_dvd_of_dvd hpd).trans hdz, hge⟩
    have hpD : p ≤ D ^ 4 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [← pow_mul]
      exact (prime_sq_le_of_carmichael_dvd hz hnp hc hp (hpd.trans hdz)).trans hu
    calc
      d = d / p * p := (Nat.div_mul_cancel hpd).symm
      _ ≤ D * D ^ 4 := Nat.mul_le_mul hm.le hpD
      _ = D ^ 5 := (pow_succ' D 4).symm
  · intro p hp
    exact prime_pred_dvd_carmichael (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)

end Erdos1057
