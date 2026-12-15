import Submission.Erdos672FourCubicStepPrime
import Submission.Erdos672FourCubicStepResidues

/-!
# Positive finite models surviving all step-prime tests

Dirichlet's theorem supplies, for any positive modulus `m`, a prime
`p > 5` congruent to `-1` modulo `3*15561*m`; in particular `p ≡ 2 mod 3`.
Cubing is surjective on `ZMod p`, and it is also surjective on `ZMod 5`.
Consequently every prime factor of `5*p³` admits cube roots of both 2 and 3.

This file constructs positive primitive models of the mixed-profile equations
and of the exact square-system side conditions modulo **every fixed modulus**,
with the step `5*p³` and with the entire variable-prime restriction satisfied
exactly.  The AP and square equations are congruences, **not** equations over
`ℕ`.  The result is a barrier for this collection of local tests, not a proof
or disproof of the missing global theorem.
-/
namespace Erdos672FourCubicStrongLocal

/-- Cubing is onto in every prime field of size 2 modulo 3. -/
theorem cube_surjective_mod_three_two (p : ℕ) (hp : p.Prime) (hmod : p%3=2)
    (a : ZMod p) : ∃ x : ZMod p, x^3=a := by
  let : Fact p.Prime := ⟨hp⟩
  let k := 2*((p-2)/3)+1
  have hk : 3*k=2*(p-1)+1 := by dsimp [k]; omega
  refine ⟨a^k,?_⟩
  by_cases ha : a=0
  · simp [ha,k]
  · calc
      (a^k)^3 = a^(3*k) := by rw [show 3*k=k*3 by omega, pow_mul]
      _ = a^(2*(p-1)+1) := by rw [hk]
      _ = (a^(p-1))^2*a := by
        rw [show 2*(p-1)+1=(p-1)*2+1 by omega, pow_add, pow_mul, pow_one]
      _ = a := by rw [ZMod.pow_card_sub_one_eq_one ha]; simp

/-- Every positive modulus admits a large prime congruent to -1 modulo it. -/
theorem prime_congruent_neg_one (M : ℕ) (hM : 0<M) (N : ℕ) :
    ∃ p : ℕ, N<p ∧ p.Prime ∧ (p:ZMod M)= -1 := by
  let : NeZero M := ⟨ne_of_gt hM⟩
  exact Nat.forall_exists_prime_gt_and_eq_mod (q:=M) (a:=(-1:ZMod M)) isUnit_one.neg N

/-- Simultaneously approximate `-1` modulo an arbitrary modulus and the
four-prime modulus, while requiring the prime to be 2 modulo 3. -/
theorem prime_approximates_neg_one (m : ℕ) (hm : 0 < m) :
    ∃ p : ℕ, 5<p ∧ p.Prime ∧ p%3=2 ∧
      (p:ZMod m)= -1 ∧ (p:ZMod 15561)= -1 := by
  let M := 3*15561*m
  have hM : 0<M := by dsimp [M]; positivity
  obtain ⟨p,hpgt,hp,hcast⟩ := prime_congruent_neg_one M hM 5
  have hcast' (k : ℕ) (hk : k∣M) : (p:ZMod k)= -1 := by
    let f : ZMod M →+* ZMod k := ZMod.castHom hk (ZMod k)
    have hh := congrArg f hcast
    simpa only [map_natCast,map_neg,map_one] using hh
  have hmM : m∣M := by dsimp [M]; exact dvd_mul_left m _
  have h3M : 3∣M := by dsimp [M]; refine ⟨15561*m,?_⟩; ring
  have h15M : 15561∣M := by dsimp [M]; refine ⟨3*m,?_⟩; ring
  have hp3 := hcast' 3 h3M
  have hpmod : p%3=2 := by
    have heq : (p:ZMod 3)=2 := by rw [hp3]; decide
    have hh := (ZMod.natCast_eq_natCast_iff p 2 3).mp heq
    simpa [Nat.ModEq] using hh
  exact ⟨p,hpgt,hp,hpmod,hcast' m hmM,hcast' 15561 h15M⟩

/-- A prime power of a prime congruent to 2 modulo 3 and the factor 5
satisfy the universal variable-prime test. -/
theorem step_five_prime_cube_has_local_prime_property (p : ℕ)
    (hp : p.Prime) (hmod : p%3=2) :
    ∀ r : ℕ, r.Prime → r∣5*p^3 →
      (∃ x : ZMod r, x^3=2) ∧ (∃ y : ZMod r, y^3=3) := by
  intro r hr hrd
  rcases hr.dvd_mul.mp hrd with h5 | hp3
  · have heq : r=5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hr.ne_one
    subst r
    exact ⟨⟨3,by decide⟩,⟨2,by decide⟩⟩
  · have hpr : r∣p := hr.dvd_of_dvd_pow hp3
    have heq : r=p := ((Nat.dvd_prime hp).mp hpr).resolve_left hr.ne_one
    subst r
    exact ⟨cube_surjective_mod_three_two p hp hmod 2,
      cube_surjective_mod_three_two p hp hmod 3⟩

/-- For every modulus, construct a positive primitive progression satisfying
all four mixed equations modulo that modulus, with step exactly `5*p^3` for
a prime `p ≡ 2 (mod 3)`.  Consequently the step meets *all* of the
variable-prime cubic-residue restrictions, not merely those at a fixed list
of primes.  The four equations here are congruences, not exact equalities. -/
theorem positive_primitive_finite_models_with_all_step_prime_tests (m : ℕ) (hm : 0 < m) :
    ∃ n d a b c e p : ℕ,
      0<n ∧ 0<d ∧ n.Coprime d ∧ 0<a ∧ 0<b ∧ 0<c ∧ 0<e ∧
      p.Prime ∧ p%3=2 ∧ d=5*p^3 ∧
      IsUnit (a:ZMod m) ∧ IsUnit (b:ZMod m) ∧
      IsUnit (c:ZMod m) ∧ IsUnit (e:ZMod m) ∧
      (n:ZMod m)=9*(a:ZMod m)^3 ∧
      ((n+d:ℕ):ZMod m)=4*(b:ZMod m)^3 ∧
      ((n+2*d:ℕ):ZMod m)=(c:ZMod m)^3 ∧
      ((n+3*d:ℕ):ZMod m)=6*(e:ZMod m)^3 ∧
      (n:ZMod m)*((n+d:ℕ):ZMod m)*((n+2*d:ℕ):ZMod m)*
        ((n+3*d:ℕ):ZMod m)=(6:ZMod m)^3 ∧
      IsUnit (p:ZMod 15561) ∧
      (d:ZMod 15561)=5*(p:ZMod 15561)^3 ∧
      ∀ r : ℕ, r.Prime → r∣d →
        (∃ x : ZMod r, x^3=2) ∧ (∃ y : ZMod r, y^3=3) := by
  obtain ⟨p,hpgt,hp,hpmod,hpm,hp15⟩ := prime_approximates_neg_one m hm
  have hp3not : ¬3∣p := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  have hd3 : ¬3∣5*p^3 := Nat.prime_three.not_dvd_mul (by norm_num)
    (by intro h; exact hp3not (Nat.prime_three.dvd_of_dvd_pow h))
  have hcop9 : (9:ℕ).Coprime (5*p^3) := by
    have hh := (Nat.prime_three.coprime_iff_not_dvd.mpr hd3).pow_left 2
    simpa using hh
  have hpunit : IsUnit (p:ZMod m) := by rw [hpm]; exact isUnit_one.neg
  have hpunit15 : IsUnit (p:ZMod 15561) := by rw [hp15]; exact isUnit_one.neg
  refine ⟨9,5*p^3,1,1,p,p,p,by norm_num,by positivity,hcop9,
    by norm_num,by norm_num,by omega,by omega,hp,hpmod,rfl,
    (by simp),
    (by simp),hpunit,hpunit,?_,?_,?_,?_,?_,
    hpunit15,?_,?_⟩
  · ring
  · push_cast; rw [hpm]; ring
  · push_cast; rw [hpm]; ring
  · push_cast; rw [hpm]; ring
  · push_cast; rw [hpm]; ring
  · push_cast; ring
  · exact step_five_prime_cube_has_local_prime_property p hp hpmod

/-- The exact square-system side conditions and the universal step-prime
restriction also admit positive primitive solutions modulo every fixed
modulus.  The two square equations are only asserted modulo `m`. -/
theorem primitive_square_finite_models_with_all_step_prime_tests (m : ℕ) (hm : 0 < m) :
    ∃ A B S T p : ℕ,
      0<A ∧ 0<B ∧ 0<T ∧ T<S ∧ ¬2∣A ∧ A.Coprime B ∧ ¬3∣B ∧
      S.Coprime T ∧ ¬2∣S ∧ ¬2∣T ∧ ¬3∣T ∧
      (A:ZMod 3)=2 ∧ (B:ZMod 3)=2 ∧
      IsUnit (A:ZMod 15561) ∧ IsUnit (B:ZMod 15561) ∧
      (A:ZMod 15561)^3=(B:ZMod 15561)^3 ∧
      27*A^3 < 2*B^3 ∧ p.Prime ∧ p%3=2 ∧ T=5*p^3 ∧
      IsUnit (p:ZMod 15561) ∧
      2*(B:ZMod m)^3=3*(A:ZMod m)^3+(S:ZMod m)^2 ∧
      2*(B:ZMod m)^3=27*(A:ZMod m)^3+(T:ZMod m)^2 ∧
      ∀ r : ℕ, r.Prime → r∣T →
        (∃ x : ZMod r, x^3=2) ∧ (∃ y : ZMod r, y^3=3) := by
  obtain ⟨p,hpgt,hp,hpmod,hpm,hp15⟩ := prime_approximates_neg_one m hm
  let M := 15561*m
  let A := 2*M-1
  let B := 2+3*A
  let T := 5*p^3
  let S := T+6
  have hM : 1 ≤ M := by dsimp [M]; nlinarith
  have hM3 : 3∣M := by dsimp [M]; exact ⟨5187*m,by ring⟩
  have hMm : m∣M := by dsimp [M]; exact dvd_mul_left m _
  have hM15 : 15561∣M := by dsimp [M]; exact dvd_mul_right 15561 m
  have hAeq : A+1=2*M := by dsimp [A]; omega
  have hApos : 0<A := by omega
  have hBpos : 0<B := by dsimp [B]; omega
  have hTpos : 0<T := by dsimp [T]; positivity
  have hTS : T<S := by dsimp [S]; omega
  have haodd : ¬2∣A := by
    intro h
    obtain ⟨x,hx⟩ := h
    omega
  have hA2 : A.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr haodd).symm
  have hAB : A.Coprime B := by
    dsimp [B]
    exact (Nat.coprime_add_mul_right_right A 2 3).mpr hA2
  have hp2not : ¬2∣p := by
    intro h
    have hh := (Nat.dvd_prime hp).mp h
    rcases hh with hh | hh <;> omega
  have hp3not : ¬3∣p := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  have hT2 : ¬2∣T := by
    dsimp [T]
    exact Nat.prime_two.not_dvd_mul (by norm_num)
      (by intro h; exact hp2not (Nat.prime_two.dvd_of_dvd_pow h))
  have hT3 : ¬3∣T := by
    dsimp [T]
    exact Nat.prime_three.not_dvd_mul (by norm_num)
      (by intro h; exact hp3not (Nat.prime_three.dvd_of_dvd_pow h))
  have hS2 : ¬2∣S := by
    intro h
    have hh : 2∣T := by
      have h6 : 2∣6 := by decide
      have hh := Nat.dvd_sub h h6
      simpa [S] using hh
    exact hT2 hh
  have hT2c : T.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hT2).symm
  have hT3c : T.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hT3).symm
  have hT6 : T.Coprime 6 := by simpa using hT2c.mul_right hT3c
  have hST : S.Coprime T := by
    apply Nat.Coprime.symm
    dsimp [S]
    rw [Nat.add_comm]
    exact Nat.coprime_add_self_right.mpr hT6
  have castA (k : ℕ) (hk : k∣M) : (A:ZMod k)= -1 := by
    have hzero : (M:ZMod k)=0 := (ZMod.natCast_eq_zero_iff M k).mpr hk
    have heq : (A:ZMod k)+1=2*(M:ZMod k) := by
      simpa using congrArg (fun z : ℕ => (z:ZMod k)) hAeq
    rw [hzero] at heq
    linear_combination heq
  have castB (k : ℕ) (hk : k∣M) : (B:ZMod k)= -1 := by
    have ha := castA k hk
    dsimp [B]
    push_cast
    rw [ha]
    ring
  have castT : (T:ZMod m)= -5 := by
    dsimp [T]
    push_cast
    rw [hpm]
    ring
  have castS : (S:ZMod m)=1 := by
    dsimp [S]
    push_cast
    rw [castT]
    ring
  have hB3 : ¬3∣B := by
    intro hh
    have hzero : (B:ZMod 3)=0 := (ZMod.natCast_eq_zero_iff B 3).mpr hh
    rw [castB 3 hM3] at hzero
    norm_num at hzero
  have hA3 : (A:ZMod 3)=2 := by rw [castA 3 hM3]; decide
  have hB3' : (B:ZMod 3)=2 := by rw [castB 3 hM3]; decide
  have hAunit : IsUnit (A:ZMod 15561) := by rw [castA 15561 hM15]; exact isUnit_one.neg
  have hBunit : IsUnit (B:ZMod 15561) := by rw [castB 15561 hM15]; exact isUnit_one.neg
  have hpunit : IsUnit (p:ZMod 15561) := by rw [hp15]; exact isUnit_one.neg
  have hAB15 : (A:ZMod 15561)^3=(B:ZMod 15561)^3 := by
    rw [castA 15561 hM15,castB 15561 hM15]
  have hbound : 27*A^3 < 2*B^3 := by
    have hle : 3*A ≤ B := by dsimp [B]; omega
    have hpow := Nat.pow_le_pow_left hle 3
    have hBpow : 0<B^3 := pow_pos hBpos _
    nlinarith only [hpow,hBpow]
  refine ⟨A,B,S,T,p,hApos,hBpos,hTpos,hTS,haodd,hAB,hB3,hST,hS2,hT2,hT3,
    hA3,hB3',hAunit,hBunit,hAB15,hbound,hp,hpmod,rfl,hpunit,?_,?_,?_⟩
  · rw [castA m hMm,castB m hMm,castS]
    ring
  · rw [castA m hMm,castB m hMm,castT]
    ring
  · exact step_five_prime_cube_has_local_prime_property p hp hpmod

#print axioms cube_surjective_mod_three_two
#print axioms prime_congruent_neg_one
#print axioms prime_approximates_neg_one
#print axioms step_five_prime_cube_has_local_prime_property
#print axioms positive_primitive_finite_models_with_all_step_prime_tests
#print axioms primitive_square_finite_models_with_all_step_prime_tests
end Erdos672FourCubicStrongLocal
