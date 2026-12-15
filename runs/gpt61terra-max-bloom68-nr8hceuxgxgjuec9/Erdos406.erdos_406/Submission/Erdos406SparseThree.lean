import Submission.Erdos406SparseObstructions

/-!
# Complete classification for exponents with at most three ternary digits

For every natural `m`, if the sum of the ternary digits of `m` is at most
three, then `4^m` has only ternary digits zero and one exactly when
`m = 0, 1, 4`. The class of exponents considered is infinite and unbounded.
This theorem is strictly weaker than the unrestricted Erdős 406 conjecture.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Erdos406SparseThree

open Erdos406Partial Erdos406PrefixCount Erdos406Progressions
open Erdos406SparseExponents Erdos406SparseCertificates Erdos406Normalized
open Erdos406SparseObstructions

lemma digit_sum_mul_three_pow (v u : ℕ) (hu : 0 < u) :
    (Nat.digits 3 (3^v*u)).sum = (Nat.digits 3 u).sum := by
  rw [Nat.digits_base_pow_mul (by decide) hu]
  simp

lemma unit_tail (u : ℕ) (h : u%3=1) :
    u = 1+3*(u/3) ∧ (Nat.digits 3 u).sum = 1+(Nat.digits 3 (u/3)).sum := by
  have hu : 0 < u := by
    by_contra hn
    have hz : u = 0 := by omega
    simp [hz] at h
  have hsplit : u = 1+3*(u/3) := by
    have hh := Nat.mod_add_div u 3
    omega
  have hd := Nat.digits_def' (by decide : 1 < 3) hu
  rw [h] at hd
  exact ⟨hsplit, by rw [hd]; simp⟩

/-- If the old number occupies fewer than `v+1` digits, its next new digit
is the unit part of the exponent modulo three. -/
lemma changed_unit_one (v a u : ℕ) (ha : 4^a < 3^(v+1)) (hu : ¬ 3 ∣ u)
    (hc : Cantor (4^(a+3^v*u))) : u%3=1 := by
  have hne : u%3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hu
  have hold : 4^a / 3^(v+1) = 0 := Nat.div_eq_of_lt ha
  have hlift := four_next_digit_lift v a u
  have hnew : (4^(a+3^v*u) / 3^(v+1))%3 = u%3 := by
    simpa only [Nat.mul_comm u (3^v), hold, Nat.zero_mod, zero_add] using hlift
  have hgood := cantor_digit _ (v+1) hc
  rw [hnew] at hgood
  omega

lemma four_lt_three_pow (v : ℕ) (hv : 1 ≤ v) : 4^1 < 3^(v+1) := by
  have hp := Nat.pow_le_pow_right (n := 3) (by decide) (show 2 ≤ v+1 by omega)
  norm_num at hp ⊢
  omega

/-- If the shifted form has only one further ternary digit, the unique
admissible case is the exponent 4. -/
theorem shifted_sparse_class (v q : ℕ) (hv : 1 ≤ v)
    (hq : (Nat.digits 3 q).sum ≤ 1)
    (hc : Cantor (4^(1+3^v*(1+3*q)))) : v=1 ∧ q=0 := by
  have hv1 : v=1 := by
    by_contra hne
    exact no_shifted_sparse v q (by omega) hq hc
  subst v
  rcases ternary_sum_le_one q hq with hz | ⟨k,hk⟩
  · exact ⟨rfl, hz⟩
  · subst q
    have he : 1+3^1*(1+3*3^k) = 4 + 3^(k+2) := by
      rw [pow_add]
      norm_num
      ring
    rw [he] at hc
    exact False.elim (no_four_plus_three_power (k+2) hc)

/-- Global exact bound for all exponents whose ternary digit sum is at most
three. All modular tables and the symbolic unbounded-tail reduction are kernel
checked; this does not bound exponents with larger digit sum. -/
theorem sparse_three_exponent_class (m : ℕ) :
    ((Nat.digits 3 m).sum ≤ 3 ∧ Cantor (4^m)) ↔ m=0 ∨ m=1 ∨ m=4 := by
  constructor
  · rintro ⟨hpop,hc⟩
    by_cases hm0 : m=0
    · exact Or.inl hm0
    obtain ⟨v, u, hu, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by decide)
    have hu0 : u ≠ 0 := by
      intro hz
      apply hu
      simp [hz]
    have hup : 0 < u := Nat.pos_of_ne_zero hu0
    have hpopu : (Nat.digits 3 u).sum ≤ 3 := by
      rw [hm, digit_sum_mul_three_pow v u hup] at hpop
      exact hpop
    have hc0 : Cantor (4^(0+3^v*u)) := by simpa [hm] using hc
    have hu1 := changed_unit_one v 0 u (by simpa using three_pow_gt_one v) hu hc0
    obtain ⟨huform, husum⟩ := unit_tail u hu1
    let q := u/3
    have hpopq : (Nat.digits 3 q).sum ≤ 2 := by
      dsimp [q]
      omega
    have huform' : u = 1+3*q := by simpa [q] using huform
    by_cases hv0 : v=0
    · have hmform : m = 1+3*q := by simpa [hv0, huform'] using hm
      by_cases hq0 : q=0
      · right; left
        simpa [hq0] using hmform
      · obtain ⟨w, t, ht, hqform⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0 3 (by decide)
        have ht0 : t ≠ 0 := by
          intro hz
          apply ht
          simp [hz]
        have htp : 0 < t := Nat.pos_of_ne_zero ht0
        have hpopt : (Nat.digits 3 t).sum ≤ 2 := by
          rw [hqform, digit_sum_mul_three_pow w t htp] at hpopq
          exact hpopq
        have hmshift : m = 1+3^(w+1)*t := by
          rw [hmform, hqform, pow_succ]
          ring
        have hcshift : Cantor (4^(1+3^(w+1)*t)) := by simpa [hmshift] using hc
        have ht1 := changed_unit_one (w+1) 1 t (four_lt_three_pow (w+1) (by omega))
          ht hcshift
        obtain ⟨htform, htsum⟩ := unit_tail t ht1
        let r := t/3
        have hpopr : (Nat.digits 3 r).sum ≤ 1 := by
          dsimp [r]
          omega
        have htform' : t = 1+3*r := by simpa [r] using htform
        have hcshift' : Cantor (4^(1+3^(w+1)*(1+3*r))) := by simpa [htform'] using hcshift
        obtain ⟨hw, hr⟩ := shifted_sparse_class (w+1) r (by omega) hpopr hcshift'
        right; right
        rw [hmshift, htform', hr]
        have hw0 : w=0 := by omega
        simp [hw0]
    · have hvpos : 1 ≤ v := by omega
      have hcform : Cantor (4^(3^v*(1+3*q))) := by simpa [hm, huform'] using hc
      exact False.elim (no_positive_valuation_sparse v q hvpos hpopq hcform)
  · rintro (rfl | rfl | rfl) <;> constructor <;> decide

#print axioms sparse_three_exponent_class

end Erdos406SparseThree
