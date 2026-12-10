import FormalConjecturesUtil

/-! A large valuation outside the common factor with twice a fixed pivot. -/

namespace Erdos126
open Real Finset

lemma sum_excess_height15 {a b : ℕ} {S : Finset ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hs : (a+b).primeFactors ⊆ S) :
    Real.log (((a+b : ℕ) : ℝ) / a.gcd b) ≤
      2 * ∑ p ∈ S, (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p := by
  let z := a+b
  let g := a.gcd b
  let d := z.gcd (2*a)
  let q := z / d
  have hz : 0 < z := by dsimp [z]; omega
  have hda : 0 < 2*a := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hd : d ∣ z := Nat.gcd_dvd_left _ _
  have hd' : d ∣ 2*a := Nat.gcd_dvd_right _ _
  have hq : q*d=z := Nat.div_mul_cancel hd
  have hposq : 0<q := Nat.div_pos (Nat.le_of_dvd hz hd) (Nat.gcd_pos_of_pos_left _ hz)
  have hdg : d ∣ 2*g := by
    have : d ∣ (2*z).gcd (2*a) := Nat.dvd_gcd (dvd_mul_of_dvd_right hd _) hd'
    simpa [Nat.gcd_mul_left, g, z, Nat.add_comm b a, Nat.gcd_comm] using this
  have hle : d ≤ 2*g := Nat.le_of_dvd (by omega) hdg
  have hq2 : 2 ≤ q := by
    by_contra! h
    have hq1 : q=1 := by omega
    have hzeq : z=d := by simpa [hq1, eq_comm] using hq
    have hza : z ∣ 2*a := hzeq ▸ hd'
    obtain ⟨t,ht⟩ := hza
    have hZ : a+b=z := rfl
    by_cases ht' : 2 ≤ t
    · nlinarith only [Nat.mul_le_mul_left z ht', hZ, ht, hb]
    · have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl|rfl <;> simp at ht <;> omega
  have hz_bound : z ≤ q ^ 2 * g := calc
    z = q*d := hq.symm
    _ ≤ q*(2*g) := Nat.mul_le_mul_left _ hle
    _ = q*2*g := (mul_assoc ..).symm
    _ ≤ q^2*g := Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.mul_le_mul_left _ hq2)
  have hr : (z:ℝ)/(g:ℝ) ≤ (q:ℝ)^2 := (div_le_iff₀ (by exact_mod_cast hg)).2 (by exact_mod_cast hz_bound)
  have hrlog := Real.log_le_log (by positivity : (0:ℝ)<(z:ℝ)/(g:ℝ)) hr
  rw [Real.log_pow, Real.log_nat_eq_sum_factorization q] at hrlog
  have hS : q.factorization.support ⊆ S := (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hz.ne').trans hs
  rw [Finsupp.sum_of_support_subset _ hS _ (by simp)] at hrlog
  have hex (p : ℕ) : q.factorization p = z.factorization p - (2*a).factorization p := by
    dsimp [q,d]; rw [Nat.factorization_div hd, Nat.factorization_gcd hz.ne' hda.ne', Finsupp.tsub_apply,
      Finsupp.inf_apply]; omega
  simp_rw [hex] at hrlog
  exact_mod_cast hrlog

end Erdos126
