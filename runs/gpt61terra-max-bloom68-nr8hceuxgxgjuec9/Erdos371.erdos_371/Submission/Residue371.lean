import FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-!
# Rises and falls of the greatest prime factor in every residue class

This file is independent of the Erdős 371 specification.  It uses Dirichlet's
primes-in-progressions theorem to construct arbitrarily large rises and falls
in each arithmetic progression with positive modulus.  It does not prove a
density result.
-/

namespace Erdos371Residue

/-- A positive multiple of `d` less than `d * p` has all its prime factors
below `p`, provided `d < p`. -/
lemma maxPrimeFac_lt_of_dvd_of_lt_mul {N d p : ℕ}
    (hN : 0 < N) (hd : 0 < d) (hdp : d < p)
    (hdiv : d ∣ N) (hbound : N < d * p) : Nat.maxPrimeFac N < p := by
  obtain ⟨k, hk⟩ := hdiv
  subst N
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left hN
  have hklt : k < p := Nat.lt_of_mul_lt_mul_left hbound
  rw [Nat.maxPrimeFac_mul (by omega) (by omega)]
  exact max_lt (Nat.maxPrimeFac_le.trans_lt hdp) (Nat.maxPrimeFac_le.trans_lt hklt)

/-- A prime multiplied by a smaller positive factor has itself as largest
prime factor. -/
lemma maxPrimeFac_mul_prime {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hap : a < p) :
    Nat.maxPrimeFac (a * p) = p := by
  rw [Nat.maxPrimeFac_mul (by omega) hp.ne_zero, hp.maxPrimeFac_eq_self, max_eq_right]
  exact Nat.maxPrimeFac_le.trans hap.le

/-- A CRT and Dirichlet lemma.  Let `a = gcd r M`.  For any unit `t` modulo a
prime `d > M`, there are arbitrarily large primes `p` such that `a*p` is
congruent to `r` modulo `M` and to `t` modulo `d`. -/
theorem exists_prime_mul_in_residue_with_aux
    (M r d : ℕ) (hM : 0 < M) (hd : d.Prime) (hMd : M < d)
    (t : ZMod d) (ht : IsUnit t) (B : ℕ) :
    ∃ p > B, p.Prime ∧ (r.gcd M * p ≡ r [MOD M]) ∧
      ((r.gcd M * p : ℕ) : ZMod d) = t := by
  let a := r.gcd M
  let q := M / a
  have ha : 0 < a := Nat.gcd_pos_of_pos_right r hM
  have haM : a ≤ M := Nat.gcd_le_right r hM
  have haq : a < d := lt_of_le_of_lt haM hMd
  have ha_dvd_r : a ∣ r := Nat.gcd_dvd_left r M
  have ha_dvd_M : a ∣ M := Nat.gcd_dvd_right r M
  have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hM ha_dvd_M) ha
  have hqd : q < d := lt_of_le_of_lt (Nat.div_le_self M a) hMd
  have hq_coprime_d : q.Coprime d :=
    ((hd.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hqpos hqd)).symm
  have ha_coprime_d : a.Coprime d :=
    ((hd.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt ha haq)).symm
  have hr_coprime_q : (r / a).Coprime q := Nat.coprime_div_gcd_div_gcd ha
  have : NeZero d := ⟨hd.ne_zero⟩
  let b : ℕ := ((a : ZMod d)⁻¹ * t).val
  have hbcast : (b : ZMod d) = (a : ZMod d)⁻¹ * t :=
    ZMod.natCast_zmod_val _
  have hab : (a : ZMod d) * (b : ZMod d) = t := by
    rw [hbcast, ← mul_assoc, ZMod.coe_mul_inv_eq_one a ha_coprime_d, one_mul]
  have hb_coprime_d : b.Coprime d := by
    apply (ZMod.isUnit_iff_coprime b d).1
    apply isUnit_of_mul_isUnit_right (x := (a : ZMod d))
    rw [hab]
    exact ht
  let x := Nat.chineseRemainder hq_coprime_d (r / a) b
  have hxq : (x : ℕ) ≡ r / a [MOD q] := x.property.1
  have hxd : (x : ℕ) ≡ b [MOD d] := x.property.2
  have hxcq : (x : ℕ).Coprime q := by
    unfold Nat.Coprime at *
    rw [hxq.gcd_eq]
    exact hr_coprime_q
  have hxcd : (x : ℕ).Coprime d := by
    unfold Nat.Coprime at *
    rw [hxd.gcd_eq]
    exact hb_coprime_d
  obtain ⟨p, hpB, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (Nat.mul_ne_zero (by omega : q ≠ 0) hd.ne_zero) (hxcq.mul_right hxcd)
  have hpq : p ≡ r / a [MOD q] := (hpmod.of_mul_right d).trans hxq
  have hpd : p ≡ b [MOD d] := (hpmod.of_mul_left q).trans hxd
  have hpa : a * p ≡ r [MOD M] := by
    have h := hpq.mul_left' a
    rw [Nat.mul_div_cancel' ha_dvd_r, Nat.mul_div_cancel' ha_dvd_M] at h
    exact h
  have hpcast : (p : ZMod d) = (b : ZMod d) :=
    (ZMod.natCast_eq_natCast_iff p b d).2 hpd
  refine ⟨p, hpB, hp, hpa, ?_⟩
  change ((a * p : ℕ) : ZMod d) = t
  rw [Nat.cast_mul, hpcast, hab]

/-- Every residue class modulo a positive integer contains arbitrarily large
indices at which the greatest prime factor falls. -/
theorem fall_unbounded_in_residue (M r : ℕ) (hM : 0 < M) (B : ℕ) :
    ∃ n > B, (n ≡ r [MOD M]) ∧
      Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n := by
  obtain ⟨d, hdge, hd⟩ := Nat.exists_infinite_primes (M + 1)
  have hMd : M < d := by omega
  let a := r.gcd M
  have ha : 0 < a := Nat.gcd_pos_of_pos_right r hM
  have haM : a ≤ M := Nat.gcd_le_right r hM
  obtain ⟨p, hpbound, hp, hpmod, hpaux⟩ :=
    exists_prime_mul_in_residue_with_aux M r d hM hd hMd (-1) isUnit_neg_one (max d (B + 1))
  have hdp : d < p := lt_of_le_of_lt (le_max_left _ _) hpbound
  have hBp : B + 1 < p := lt_of_le_of_lt (le_max_right _ _) hpbound
  have hap : a < p := lt_trans (lt_of_le_of_lt haM hMd) hdp
  have hapge : p ≤ a * p := Nat.le_mul_of_pos_left p ha
  have hdiv : d ∣ a * p + 1 := by
    apply (ZMod.natCast_eq_zero_iff (a * p + 1) d).1
    rw [Nat.cast_add, Nat.cast_one, hpaux]
    simp
  have hle : (a + 1) * p ≤ d * p := Nat.mul_le_mul_right p (by omega)
  have hsize : a * p + 1 < d * p := by
    have hp2 := hp.two_le
    nlinarith
  have hless := maxPrimeFac_lt_of_dvd_of_lt_mul (N := a * p + 1) (by omega)
    hd.pos hdp hdiv hsize
  have heq := maxPrimeFac_mul_prime ha hp hap
  exact ⟨a * p, by omega, hpmod, by simpa only [heq] using hless⟩

/-- Every residue class modulo a positive integer contains arbitrarily large
indices at which the greatest prime factor rises. -/
theorem rise_unbounded_in_residue (M r : ℕ) (hM : 0 < M) (B : ℕ) :
    ∃ n > B, (n ≡ r [MOD M]) ∧
      Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) := by
  obtain ⟨d, hdge, hd⟩ := Nat.exists_infinite_primes (M + 1)
  have hMd : M < d := by omega
  let a := (r + 1).gcd M
  have ha : 0 < a := Nat.gcd_pos_of_pos_right (r + 1) hM
  have haM : a ≤ M := Nat.gcd_le_right (r + 1) hM
  obtain ⟨p, hpbound, hp, hpmod, hpaux⟩ :=
    exists_prime_mul_in_residue_with_aux M (r + 1) d hM hd hMd 1 isUnit_one (max d (B + 1))
  have hdp : d < p := lt_of_le_of_lt (le_max_left _ _) hpbound
  have hBp : B + 1 < p := lt_of_le_of_lt (le_max_right _ _) hpbound
  have hap : a < p := lt_trans (lt_of_le_of_lt haM hMd) hdp
  have hapge : p ≤ a * p := Nat.le_mul_of_pos_left p ha
  have hp2 := hp.two_le
  have hapos : 0 < a * p - 1 := by omega
  have hsuc : a * p - 1 + 1 = a * p := by omega
  have hdiv : d ∣ a * p - 1 := by
    apply (ZMod.natCast_eq_zero_iff (a * p - 1) d).1
    rw [Nat.cast_sub (by omega : 1 ≤ a * p), Nat.cast_one]
    rw [hpaux]
    exact sub_self _
  have hle : (a + 1) * p ≤ d * p := Nat.mul_le_mul_right p (by omega)
  have hsize : a * p - 1 < d * p := by nlinarith
  have hless := maxPrimeFac_lt_of_dvd_of_lt_mul (N := a * p - 1) hapos
    hd.pos hdp hdiv hsize
  have heq := maxPrimeFac_mul_prime ha hp hap
  have hmod : a * p - 1 ≡ r [MOD M] := by
    have h := hpmod.sub_right (by omega : 1 ≤ a * p) (by omega : 1 ≤ r + 1)
    simpa using h
  refine ⟨a * p - 1, by omega, hmod, ?_⟩
  simpa only [hsuc, heq] using hless

/-- Infinitely many falls in each residue class. -/
theorem fall_infinite_in_residue (M r : ℕ) (hM : 0 < M) :
    {n : ℕ | (n ≡ r [MOD M]) ∧ Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨n, hn, hmod, hfall⟩ := fall_unbounded_in_residue M r hM B
  exact ⟨n, ⟨hmod, hfall⟩, hn⟩

/-- Infinitely many rises in each residue class. -/
theorem rise_infinite_in_residue (M r : ℕ) (hM : 0 < M) :
    {n : ℕ | (n ≡ r [MOD M]) ∧ Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨n, hn, hmod, hrise⟩ := rise_unbounded_in_residue M r hM B
  exact ⟨n, ⟨hmod, hrise⟩, hn⟩

end Erdos371Residue

#print axioms Erdos371Residue.fall_infinite_in_residue
#print axioms Erdos371Residue.rise_infinite_in_residue
