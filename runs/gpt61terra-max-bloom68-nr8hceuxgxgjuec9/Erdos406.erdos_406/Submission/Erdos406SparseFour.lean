import Submission.Erdos406SparseFourObstructions

/-!
# Exact classification for exponents with ternary digit sum at most four

For every natural `m`, if the sum of the ternary digits of `m` is at most
four, then `4^m` has only ternary digits zero and one exactly for
`m = 0, 1, 4`. The class covered is infinite and unbounded. The proof uses
finite, kernel-checked modular tables plus separately proved symbolic
stabilization for the unbounded tail; it is not the unrestricted conjecture.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Erdos406SparseFour

open Erdos406Partial Erdos406PrefixCount Erdos406Progressions
open Erdos406SparseExponents Erdos406SparseCertificates Erdos406Normalized
open Erdos406SparseObstructions Erdos406SparseThree Erdos406SparseFourAux
open Erdos406SparseFourObstructions

lemma unit_two_with_sum_le_two (u : ℕ) (hmod : u%3=2)
    (hpop : (Nat.digits 3 u).sum ≤ 2) : u=2 := by
  have hu : 0 < u := by
    by_contra hn
    have hz : u=0 := by omega
    simp [hz] at hmod
  have hd := Nat.digits_def' (by decide : 1 < 3) hu
  rw [hmod] at hd
  have hsum : 2 + (Nat.digits 3 (u/3)).sum ≤ 2 := by
    simpa [hd] using hpop
  have htail : (Nat.digits 3 (u/3)).sum = 0 := by omega
  have hz := digits_sum_zero_implies_zero (u/3) htail
  have hsplit := Nat.mod_add_div u 3
  omega

/-- Two units in the first changed ternary exponent digit are impossible at
offset four; the finitely many short offsets are kernel-checked separately. -/
lemma no_offset_four_double (v : ℕ) (hv : 2 ≤ v) :
    ¬ Cantor (4^(4+2*3^v)) := by
  intro hc
  by_cases hvsmall : v ≤ 4
  · interval_cases v
    · exact (show ¬ Cantor (4^(4+2*3^2)) from by decide) hc
    · exact (show ¬ Cantor (4^(4+2*3^3)) from by decide) hc
    · exact (show ¬ Cantor (4^(4+2*3^4)) from by decide) hc
  · have hlarge : 5 ≤ v := by omega
    have hsmall : 4^4 < 3^(v+1) := by
      have h := Nat.pow_le_pow_right (n := 3) (by decide) (show 6 ≤ v+1 by omega)
      norm_num at h ⊢
      omega
    have hc' : Cantor (4^(4+3^v*2)) := by simpa [Nat.mul_comm] using hc
    have htwo := changed_unit_one v 4 2 hsmall (by decide) hc'
    norm_num at htwo

/-- The only admissible exponent of the form `4+9r` with ternary digit sum
of `r` at most two is `4` itself. -/
theorem four_plus_nine_sparse_class (r : ℕ)
    (hr : (Nat.digits 3 r).sum ≤ 2) (hc : Cantor (4^(4+9*r))) : r=0 := by
  by_contra hr0
  obtain ⟨w,u,hu,hrform⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr0 3 (by decide)
  have hu0 : u ≠ 0 := by
    intro hz
    apply hu
    simp [hz]
  have hup : 0 < u := Nat.pos_of_ne_zero hu0
  have hpopu : (Nat.digits 3 u).sum ≤ 2 := by
    rw [hrform, digit_sum_mul_three_pow w u hup] at hr
    exact hr
  have hne : u%3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hu
  have hlt : u%3 < 3 := Nat.mod_lt _ (by decide)
  have hunit : u%3=1 ∨ u%3=2 := by omega
  rcases hunit with hu1 | hu2
  · obtain ⟨huform, husum⟩ := unit_tail u hu1
    let q := u/3
    have hpopq : (Nat.digits 3 q).sum ≤ 1 := by
      dsimp [q]
      omega
    have huform' : u = 1+3*q := by simpa [q] using huform
    have he : 4+9*r = 4+3^(w+2)*(1+3*q) := by
      rw [hrform, huform', pow_add]
      norm_num
      ring
    rw [he] at hc
    exact no_offset_four_sparse_one (w+2) q (by omega) hpopq hc
  · have huform : u=2 := unit_two_with_sum_le_two u hu2 hpopu
    have he : 4+9*r = 4+2*3^(w+2) := by
      rw [hrform, huform, pow_add]
      norm_num
      ring
    rw [he] at hc
    exact no_offset_four_double (w+2) (by omega) hc

/-- The shifted branch with up to two further units also has only exponent 4. -/
theorem shifted_sparse_two_class (v q : ℕ) (hv : 1 ≤ v)
    (hq : (Nat.digits 3 q).sum ≤ 2)
    (hc : Cantor (4^(1+3^v*(1+3*q)))) : v=1 ∧ q=0 := by
  have hv1 : v=1 := by
    by_contra hne
    exact no_shift_sparse_two v q (by omega) hq hc
  subst v
  have he : 1+3^1*(1+3*q) = 4+9*q := by ring
  rw [he] at hc
  exact ⟨rfl, four_plus_nine_sparse_class q hq hc⟩

/-- A global finite bound for the infinite class of exponents whose ternary
digit sum is at most four. This does not bound larger digit sums. -/
theorem sparse_four_exponent_class (m : ℕ) :
    ((Nat.digits 3 m).sum ≤ 4 ∧ Cantor (4^m)) ↔ m=0 ∨ m=1 ∨ m=4 := by
  constructor
  · rintro ⟨hpop,hc⟩
    by_cases hm0 : m=0
    · exact Or.inl hm0
    obtain ⟨v,u,hu,hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by decide)
    have hu0 : u ≠ 0 := by
      intro hz
      apply hu
      simp [hz]
    have hup : 0 < u := Nat.pos_of_ne_zero hu0
    have hpopu : (Nat.digits 3 u).sum ≤ 4 := by
      rw [hm, digit_sum_mul_three_pow v u hup] at hpop
      exact hpop
    have hc0 : Cantor (4^(0+3^v*u)) := by simpa [hm] using hc
    have hu1 := changed_unit_one v 0 u (by simpa using three_pow_gt_one v) hu hc0
    obtain ⟨huform, husum⟩ := unit_tail u hu1
    let q := u/3
    have hpopq : (Nat.digits 3 q).sum ≤ 3 := by
      dsimp [q]
      omega
    have huform' : u = 1+3*q := by simpa [q] using huform
    by_cases hv0 : v=0
    · have hmform : m = 1+3*q := by simpa [hv0, huform'] using hm
      by_cases hq0 : q=0
      · right; left
        simpa [hq0] using hmform
      · obtain ⟨w,t,ht,hqform⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0 3 (by decide)
        have ht0 : t ≠ 0 := by
          intro hz
          apply ht
          simp [hz]
        have htp : 0 < t := Nat.pos_of_ne_zero ht0
        have hpopt : (Nat.digits 3 t).sum ≤ 3 := by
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
        have hpopr : (Nat.digits 3 r).sum ≤ 2 := by
          dsimp [r]
          omega
        have htform' : t = 1+3*r := by simpa [r] using htform
        have hcshift' : Cantor (4^(1+3^(w+1)*(1+3*r))) := by simpa [htform'] using hcshift
        obtain ⟨hw, hr⟩ := shifted_sparse_two_class (w+1) r (by omega) hpopr hcshift'
        right; right
        rw [hmshift, htform', hr]
        have hw0 : w=0 := by omega
        simp [hw0]
    · have hvpos : 1 ≤ v := by omega
      have hcform : Cantor (4^(3^v*(1+3*q))) := by simpa [hm, huform'] using hc
      exact False.elim (no_positive_sparse_three v q hvpos hpopq hcform)
  · rintro (rfl | rfl | rfl) <;> constructor <;> decide

#print axioms no_offset_four_double
#print axioms four_plus_nine_sparse_class
#print axioms sparse_four_exponent_class

end Erdos406SparseFour
