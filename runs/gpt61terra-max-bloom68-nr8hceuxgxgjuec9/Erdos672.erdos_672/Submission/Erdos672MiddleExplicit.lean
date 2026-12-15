import Submission.Erdos672MiddleTwoPrime
import Mathlib.Tactic

/-!
# An explicit infinite primitive family at every length at least six

Choose primes `m < p < 2m` and `m/2 < q < m`, where `m=floor(k/2)`.
For any `u : ℕ`, put `M=p^3*q^2`, `d=M*u+1`,
`A=M*(M*d+1)`, `j=floor((k-1)/2)` and `n=A-j*d`.
This module proves positivity and primitivity as well as the two exact
valuation hypotheses, and applies the middle two-prime obstruction.
-/
open scoped BigOperators
namespace Erdos672MiddleExplicit

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- Explicit parametrization for any prime pair satisfying the middle
interval conditions.  The step is unbounded as `u` ranges over the naturals. -/
theorem explicit_family {k p q j : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hpk : k ≤ 2*p) (hj : j < k) (hjp : j < p) (hpend : k ≤ j+p)
    (hqj : q ≤ j) (hjq : j+q < k) (hleft : j < 2*q) (hright : k ≤ j+2*q)
    (u : ℕ) :
    let M := p^3*q^2
    let d := M*u+1
    let A := M*(M*d+1)
    let n := A-j*d
    0<n ∧ 0<d ∧ n.Coprime d ∧ n+j*d=A ∧
      padicValNat p (n+j*d)=3 ∧ padicValNat q (n+j*d)=2 ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l) := by
  dsimp only
  let M := p^3*q^2
  let d := M*u+1
  let A := M*(M*d+1)
  let n := A-j*d
  change 0<n ∧ 0<d ∧ n.Coprime d ∧ n+j*d=A ∧
    padicValNat p (n+j*d)=3 ∧ padicValNat q (n+j*d)=2 ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l)
  have hneq : p ≠ q := by omega
  have hpq : ¬p ∣ q := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h | h
    · exact hp.ne_one h
    · exact hneq h
  have hqp : ¬q ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h
    · exact hq.ne_one h
    · exact hneq h.symm
  have hMpos : 0 < M := by
    dsimp [M]
    exact mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hdpos : 0 < d := by dsimp [d]; omega
  have hpM : p ∣ M := by
    dsimp [M]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num : 3 ≠ 0)) _
  have hqM : q ∣ M := by
    dsimp [M]
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by norm_num : 2 ≠ 0)) _
  have hp_le_M : p ≤ M := Nat.le_of_dvd hMpos hpM
  have hjM : j < M := lt_of_lt_of_le hjp hp_le_M
  have hleftlt : j*d < M*d := Nat.mul_lt_mul_of_pos_right hjM hdpos
  have hdM : d ≤ M*d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ M by omega)
  have hMd_le_A : M*d ≤ A := by
    dsimp [A]
    exact Nat.mul_le_mul_left M (by omega : d ≤ M*d+1)
  have hAgt : j*d < A := lt_of_lt_of_le hleftlt hMd_le_A
  have hnpos : 0 < n := by dsimp [n]; omega
  have hanchor : n+j*d=A := by dsimp [n]; exact Nat.sub_add_cancel (by omega)
  have hMcopd : M.Coprime d := by
    dsimp [d]
    rw [Nat.add_comm (M*u) 1, Nat.coprime_add_mul_left_right]
    simp
  have hBcopd : (M*d+1).Coprime d := by
    rw [Nat.add_comm (M*d) 1, Nat.coprime_add_mul_right_left]
    simp
  have hAcopd : A.Coprime d := by
    dsimp [A]
    exact hMcopd.mul_left hBcopd
  have hcop : n.Coprime d := by
    apply (Nat.coprime_add_mul_right_left n d j).mp
    rw [hanchor]
    exact hAcopd
  have hpB : ¬p ∣ M*d+1 := by
    intro h
    have hsub := Nat.dvd_sub h (dvd_mul_of_dvd_left hpM d)
    have hp1 : p ∣ 1 := by simpa using hsub
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hqB : ¬q ∣ M*d+1 := by
    intro h
    have hsub := Nat.dvd_sub h (dvd_mul_of_dvd_left hqM d)
    have hq1 : q ∣ 1 := by simpa using hsub
    exact hq.ne_one (Nat.dvd_one.mp hq1)
  have hpval : padicValNat p A = 3 := by
    let : Fact p.Prime := ⟨hp⟩
    have hvM : padicValNat p M = 3 := by
      dsimp [M]
      rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        padicValNat.pow, padicValNat.pow, padicValNat.self hp.one_lt,
        padicValNat.eq_zero_of_not_dvd hpq]
    dsimp [A]
    rw [padicValNat.mul hMpos.ne' (by omega), hvM, padicValNat.eq_zero_of_not_dvd hpB]
  have hqval : padicValNat q A = 2 := by
    let : Fact q.Prime := ⟨hq⟩
    have hvM : padicValNat q M = 2 := by
      dsimp [M]
      rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        padicValNat.pow, padicValNat.pow, padicValNat.self hq.one_lt,
        padicValNat.eq_zero_of_not_dvd hqp]
    dsimp [A]
    rw [padicValNat.mul hMpos.ne' (by omega), hvM, padicValNat.eq_zero_of_not_dvd hqB]
  have hpc : padicValNat p (n+j*d) = 3 := by rw [hanchor]; exact hpval
  have hqc : padicValNat q (n+j*d) = 2 := by rw [hanchor]; exact hqval
  refine ⟨hnpos,hdpos,hcop,hanchor,hpc,hqc,?_⟩
  intro l z hl
  exact Erdos672MiddleTwoPrime.two_prime_middle_cut hnpos hdpos hp hq hcop hpk hj hjp hpend
    hqj hjq hleft hright (by norm_num : 3 ≤ 3) hpc (by simpa using hqc) l hl z

/-- The middle-prime conditions also hold at length five, using 3 and 2. -/
theorem middle_primes_from_five {k : ℕ} (hk : 5 ≤ k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k ≤ 2*p ∧
      (k-1)/2 < p ∧ k ≤ (k-1)/2+p ∧
      q ≤ (k-1)/2 ∧ (k-1)/2+q < k ∧
      (k-1)/2 < 2*q ∧ k ≤ (k-1)/2+2*q := by
  by_cases hk6 : 6 ≤ k
  · exact Erdos672MiddleTwoPrime.middle_primes_exist hk6
  · have hk5 : k=5 := by omega
    subst k
    refine ⟨3,2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num

/-- Every length at least five has an explicitly described, infinite family
of primitive positive progressions whose product is no nontrivial power. -/
theorem every_length_explicit (k u : ℕ) (hk : 5 ≤ k) :
    ∃ p q n d : ℕ,
      p.Prime ∧ q.Prime ∧
      d = (p^3*q^2)*u+1 ∧
      n = (p^3*q^2)*((p^3*q^2)*d+1) - ((k-1)/2)*d ∧
      0<n ∧ 0<d ∧ n.Coprime d ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l) := by
  obtain ⟨p,q,hp,hq,hpk,hjp,hpend,hqj,hjq,hleft,hright⟩ :=
    middle_primes_from_five hk
  let j := (k-1)/2
  let M := p^3*q^2
  let d := M*u+1
  let n := M*(M*d+1)-j*d
  have hj : j < k := by dsimp [j]; omega
  have hf := explicit_family hp hq hpk hj hjp hpend hqj hjq hleft hright u
  dsimp only at hf
  change 0<n ∧ 0<d ∧ n.Coprime d ∧ _ at hf
  refine ⟨p,q,n,d,hp,hq,rfl,rfl,hf.1,hf.2.1,hf.2.2.1,?_⟩
  exact hf.2.2.2.2.2.2

/-- Length four: the prime 2 hits twice, and the prime 3 only once.
These explicit values are primitive and their product has valuations 4 and 3. -/
theorem explicit_four_family (u : ℕ) :
    let d := 216*u+1
    let n := 216+46655*d
    0<n ∧ 0<d ∧ n.Coprime d ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range 4, (n+i*d)) ≠ z^l) := by
  dsimp only
  let d := 216*u+1
  let n := 216+46655*d
  change 0<n ∧ 0<d ∧ n.Coprime d ∧ _
  have hd : 0 < d := by dsimp [d]; omega
  have hn : 0 < n := by dsimp [n]; omega
  have hcd : (216 : ℕ).Coprime d := by
    dsimp [d]
    rw [Nat.add_comm (216*u) 1, Nat.coprime_add_mul_left_right]
    simp
  have hcop : n.Coprime d := by
    dsimp [n]
    exact (Nat.coprime_add_mul_right_left 216 d 46655).2 hcd
  have hanchor : n+1*d = 216*(216*d+1) := by dsimp [n]; ring
  have h2B : ¬2 ∣ 216*d+1 := by
    intro h
    have hdiv : 2 ∣ 216*d := dvd_mul_of_dvd_left (by norm_num : 2 ∣ 216) d
    have h1 : 2 ∣ 1 := by simpa using Nat.dvd_sub h hdiv
    norm_num at h1
  have h3B : ¬3 ∣ 216*d+1 := by
    intro h
    have hdiv : 3 ∣ 216*d := dvd_mul_of_dvd_left (by norm_num : 3 ∣ 216) d
    have h1 : 3 ∣ 1 := by simpa using Nat.dvd_sub h hdiv
    norm_num at h1
  have h2M : padicValNat 2 216 = 3 := by
    apply Erdos672MiddleTwoPrime.valuation_of_dvd_not_next (by norm_num) (by norm_num)
    · norm_num
    · norm_num
  have h3M : padicValNat 3 216 = 3 := by
    apply Erdos672MiddleTwoPrime.valuation_of_dvd_not_next (by norm_num) (by norm_num)
    · norm_num
    · norm_num
  have h2 : padicValNat 2 (n+1*d) = 3 := by
    let : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    rw [hanchor, padicValNat.mul (by norm_num) (by omega), h2M,
      padicValNat.eq_zero_of_not_dvd h2B]
  have h3 : padicValNat 3 (n+1*d) = 3 := by
    let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [hanchor, padicValNat.mul (by norm_num) (by omega), h3M,
      padicValNat.eq_zero_of_not_dvd h3B]
  have h2div : 2 ∣ n+1*d := dvd_of_one_le_padicValNat (by rw [h2]; omega)
  have h3div : 3 ∣ n+1*d := dvd_of_one_le_padicValNat (by rw [h3]; omega)
  have h2nd : ¬2 ∣ d := Erdos672AnchorCut.prime_not_step_of_term hcop (by norm_num) h2div
  have h3nd : ¬3 ∣ d := Erdos672AnchorCut.prime_not_step_of_term hcop (by norm_num) h3div
  refine ⟨hn,hd,hcop,?_⟩
  intro l z hl
  exact Erdos672AnchorCut.two_prime_cut_no_power hn hd (by norm_num : Nat.Prime 2)
    (by norm_num : Nat.Prime 3) (by norm_num) (by norm_num) h2nd h3nd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h2 h3 (by norm_num) l hl z

/-- For each relevant length and each bound, an explicit member has larger
step, is positive and primitive, and has no nontrivial perfect-power product. -/
theorem all_k_unbounded_obstruction (k u : ℕ) (hk : 4 ≤ k) :
    ∃ n d : ℕ, u < d ∧ 0<n ∧ 0<d ∧ n.Coprime d ∧
      (∀ l z : ℕ, 1 < l → (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l) := by
  by_cases hk5 : 5 ≤ k
  · obtain ⟨p,q,n,d,hp,hq,hdformula,hnformula,hn,hd,hcop,hno⟩ :=
      every_length_explicit k u hk5
    refine ⟨n,d,?_,hn,hd,hcop,hno⟩
    have hM : 1 ≤ p^3*q^2 := by
      exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
    have hmul := Nat.mul_le_mul_right u hM
    rw [hdformula]
    nlinarith
  · have hk4 : k=4 := by omega
    subst k
    have hh := explicit_four_family u
    dsimp only at hh
    refine ⟨216+46655*(216*u+1),216*u+1,?_,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2⟩
    omega

#print axioms explicit_family
#print axioms middle_primes_from_five
#print axioms every_length_explicit
#print axioms explicit_four_family
#print axioms all_k_unbounded_obstruction
end Erdos672MiddleExplicit
