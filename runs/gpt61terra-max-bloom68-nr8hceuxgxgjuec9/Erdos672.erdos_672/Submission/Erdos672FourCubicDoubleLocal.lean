import Submission.Erdos672FourCubicCenterPrime
import Submission.Erdos672FourCubicStrongLocal
/-!
# Finite models surviving the restrictions on both square roots

For every `m>0`, Dirichlet's theorem supplies primes `p,s ≡ -1` modulo
`3*15561*m`, with `5<p` and `5*p<s`.  Set

* `A=2*(15561*m)-1`, `B=2+3*A`;
* `T=5*p`, `S=s²`.

All positivity, coprimality, parity, fixed-modulus cubeclass, non-square,
positive-oval, and universal prime-divisor side conditions below hold exactly.
Every prime factor of either `S` or `T` admits cube roots of 2 and 3, and the
other root is a cubic residue at that prime.  In addition `T` is not a
rational cube, twice a rational cube, or five times a rational cube.

The two square-system equations hold **only modulo `m`**, not over `ℕ`.
These are finite approximations, not counterexamples to the Erdős statement.
-/
namespace Erdos672FourCubicDoubleLocal
open Erdos672FourCubicStrongLocal Erdos672FourCubicSquareStep

/-- Dirichlet gives primes in the `-1` class above any prescribed bound. -/
theorem prime_approximates_neg_one_above (m : ℕ) (hm : 0 < m) (N : ℕ) :
    ∃ p : ℕ, N<p ∧ p.Prime ∧ p%3=2 ∧
      (p:ZMod m)= -1 ∧ (p:ZMod 15561)= -1 := by
  let M := 3*15561*m
  have hM : 0<M := by dsimp [M]; positivity
  obtain ⟨p,hpgt,hp,hcast⟩ := prime_congruent_neg_one M hM N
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

/-- The only prime divisors of `5*p` are 5 and `p`. -/
private lemma prime_dvd_five_mul_prime {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hdiv : r∣5*p) : r=5 ∨ r=p := by
  rcases hr.dvd_mul.mp hdiv with h5 | hpp
  · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hr.ne_one)
  · exact Or.inr (((Nat.dvd_prime hp).mp hpp).resolve_left hr.ne_one)

/-- Every prime factor of `5*p`, with `p ≡ 2 mod 3`, has a bijective cube map. -/
private lemma every_factor_cube_surjective (p : ℕ) (hp : p.Prime) (hpmod : p%3=2)
    (r : ℕ) (hr : r.Prime) (hdiv : r∣5*p) (a : ZMod r) : ∃ x : ZMod r, x^3=a := by
  rcases prime_dvd_five_mul_prime hp hr hdiv with hr5 | hrp
  · subst r
    exact cube_surjective_mod_three_two 5 (by decide) (by decide) a
  · subst r
    exact cube_surjective_mod_three_two p hp hpmod a

/-- A model step `5*p` is not in any rational cubeclass represented by
`c<p`; this includes `c=1,2,5`. -/
theorem five_mul_prime_not_small_multiple_cube (p c : ℕ) (hp : p.Prime) (hp5 : 5<p)
    (hc : 0<c) (hclt : c<p) : ∀ t : ℚ, (5*(p:ℚ)) ≠ (c:ℚ)*t^3 := by
  let : Fact p.Prime := ⟨hp⟩
  have hv5 : padicValRat p (5:ℚ)=0 := by
    rw [show (5:ℚ)=((5:ℕ):ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp5)]
    norm_num
  have hvc : padicValRat p (c:ℚ)=0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hc hclt)]
    norm_num
  have hvp : padicValRat p (p:ℚ)=1 := padicValRat.self hp.one_lt
  have hpq : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have hcq : (c:ℚ)≠0 := by exact_mod_cast (ne_of_gt hc)
  intro t heq
  have ht : t≠0 := by
    intro ht
    rw [ht] at heq
    simp at heq
    exact hp.ne_zero heq
  have hv := congrArg (padicValRat p) heq
  rw [padicValRat.mul (by norm_num) hpq, hv5,hvp,
    padicValRat.mul hcq (pow_ne_zero _ ht), hvc,padicValRat.pow] at hv
  norm_num at hv
  omega

/-- For every fixed modulus there are positive primitive finite models of the
square equations with all the displayed exact side conditions, including the
universal prime tests for **both** roots and their mutual cubic residuosity.
The two square equations are congruences modulo `m`, not equalities in `ℕ`. -/
theorem square_finite_models_with_all_root_prime_tests_explicit (m : ℕ) (hm : 0 < m) :
    ∃ A B S T p s : ℕ,
      0<A ∧ 0<B ∧ 0<T ∧ T<S ∧ ¬2∣A ∧ A.Coprime B ∧ ¬3∣B ∧
      S.Coprime T ∧ ¬2∣S ∧ ¬3∣S ∧ ¬2∣T ∧ ¬3∣T ∧
      (A:ZMod 3)=2 ∧ (B:ZMod 3)=2 ∧
      IsUnit (A:ZMod 15561) ∧ IsUnit (B:ZMod 15561) ∧
      (A:ZMod 15561)^3=(B:ZMod 15561)^3 ∧
      ¬IsSquare A ∧ ¬IsSquare B ∧ ¬IsSquare (A*B) ∧
      ¬IsSquare ((A:ℚ)/(B:ℚ)) ∧
      27*A^3 < 2*B^3 ∧
      p.Prime ∧ p%3=2 ∧ s.Prime ∧ s%3=2 ∧ T=5*p ∧ S=s^2 ∧
      (S:ZMod 15561)=1 ∧ (T:ZMod 15561)= -5 ∧
      (S:ZMod m)=1 ∧ (T:ZMod m)= -5 ∧
      (∀ t : ℚ, (T:ℚ)≠t^3 ∧ (T:ℚ)≠2*t^3 ∧ (T:ℚ)≠5*t^3) ∧
      2*(B:ZMod m)^3=3*(A:ZMod m)^3+(S:ZMod m)^2 ∧
      2*(B:ZMod m)^3=27*(A:ZMod m)^3+(T:ZMod m)^2 ∧
      (∀ r : ℕ, r.Prime → (r∣S ∨ r∣T) →
        (∃ x : ZMod r, x^3=2) ∧ (∃ y : ZMod r, y^3=3)) ∧
      (∀ r : ℕ, r.Prime → r∣S → ∃ x : ZMod r, x^3=(T:ZMod r)) ∧
      (∀ r : ℕ, r.Prime → r∣T → ∃ x : ZMod r, x^3=(S:ZMod r)) ∧
      (A:ZMod m)= -1 ∧ (B:ZMod m)= -1 ∧ A=2*(15561*m)-1 ∧ B=2+3*A := by
  obtain ⟨p,hpgt,hp,hpmod,hpm,hp15⟩ := prime_approximates_neg_one m hm
  let M := 15561*m
  let A := 2*M-1
  let B := 2+3*A
  let T := 5*p
  obtain ⟨s,hsgt,hs,hsmod,hsm,hs15⟩ := prime_approximates_neg_one_above m hm T
  let S := s^2
  have hM : 1 ≤ M := by dsimp [M]; nlinarith
  have hM3 : 3∣M := by dsimp [M]; exact ⟨5187*m,by ring⟩
  have hMm : m∣M := by dsimp [M]; exact dvd_mul_left m _
  have hM15 : 15561∣M := by dsimp [M]; exact dvd_mul_right 15561 m
  have hAeq : A+1=2*M := by dsimp [A]; omega
  have hApos : 0<A := by omega
  have hBpos : 0<B := by dsimp [B]; omega
  have hTpos : 0<T := by dsimp [T]; positivity
  have hTS : T<S := by
    have hspos : 0<s := by omega
    have hsle : s ≤ s^2 := by nlinarith
    dsimp [S]
    omega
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
  have hs2not : ¬2∣s := by
    intro h
    have hh := (Nat.dvd_prime hs).mp h
    rcases hh with hh | hh <;> omega
  have hs3not : ¬3∣s := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  have hT2 : ¬2∣T := by
    dsimp [T]
    exact Nat.prime_two.not_dvd_mul (by norm_num) hp2not
  have hT3 : ¬3∣T := by
    dsimp [T]
    exact Nat.prime_three.not_dvd_mul (by norm_num) hp3not
  have hS2 : ¬2∣S := by
    dsimp [S]
    intro h
    exact hs2not (Nat.prime_two.dvd_of_dvd_pow h)
  have hS3 : ¬3∣S := by
    dsimp [S]
    intro h
    exact hs3not (Nat.prime_three.dvd_of_dvd_pow h)
  have hsT : s.Coprime T := (hs.coprime_iff_not_dvd).mpr (by
    intro hh
    have hle := Nat.le_of_dvd hTpos hh
    omega)
  have hST : S.Coprime T := by simpa [S] using hsT.pow_left 2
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
  have castT : (T:ZMod m)= -5 := by dsimp [T]; push_cast; rw [hpm]; ring
  have castS : (S:ZMod m)=1 := by dsimp [S]; push_cast; rw [hsm]; ring
  have hB3 : ¬3∣B := by
    intro hh
    have hzero : (B:ZMod 3)=0 := (ZMod.natCast_eq_zero_iff B 3).mpr hh
    rw [castB 3 hM3] at hzero
    norm_num at hzero
  have hA3 : (A:ZMod 3)=2 := by rw [castA 3 hM3]; decide
  have hB3' : (B:ZMod 3)=2 := by rw [castB 3 hM3]; decide
  have hAunit : IsUnit (A:ZMod 15561) := by rw [castA 15561 hM15]; exact isUnit_one.neg
  have hBunit : IsUnit (B:ZMod 15561) := by rw [castB 15561 hM15]; exact isUnit_one.neg
  have hAB15 : (A:ZMod 15561)^3=(B:ZMod 15561)^3 := by
    rw [castA 15561 hM15,castB 15561 hM15]
  have hS15 : (S:ZMod 15561)=1 := by dsimp [S]; push_cast; rw [hs15]; ring
  have hT15 : (T:ZMod 15561)= -5 := by dsimp [T]; push_cast; rw [hp15]; ring
  obtain ⟨hAnsq,hBnsq,hABnsq,hratnsq⟩ := coprime_mod_three_nonsquares A B hAB hA3 hB3'
  have hbound : 27*A^3 < 2*B^3 := by
    have hle : 3*A ≤ B := by dsimp [B]; omega
    have hpow := Nat.pow_le_pow_left hle 3
    have hBpow : 0<B^3 := pow_pos hBpos _
    nlinarith only [hpow,hBpow]
  have hnocube : ∀ t : ℚ, (T:ℚ)≠t^3 ∧ (T:ℚ)≠2*t^3 ∧ (T:ℚ)≠5*t^3 := by
    intro t
    have h1 := five_mul_prime_not_small_multiple_cube p 1 hp hpgt (by decide) (by omega) t
    have h2 := five_mul_prime_not_small_multiple_cube p 2 hp hpgt (by decide) (by omega) t
    have h5 := five_mul_prime_not_small_multiple_cube p 5 hp hpgt (by decide) hpgt t
    dsimp [T]
    push_cast
    exact ⟨by simpa using h1,by simpa using h2,by simpa using h5⟩
  have hsdiv (r : ℕ) (hr : r.Prime) (hd : r∣S) : r=s := by
    have hh : r∣s := hr.dvd_of_dvd_pow (by simpa [S] using hd)
    exact ((Nat.dvd_prime hs).mp hh).resolve_left hr.ne_one
  have hroots : ∀ r : ℕ, r.Prime → (r∣S ∨ r∣T) →
        (∃ x : ZMod r, x^3=2) ∧ (∃ y : ZMod r, y^3=3) := by
    intro r hr hrST
    rcases hrST with hrS | hrT
    · have hrs := hsdiv r hr hrS
      subst r
      exact ⟨cube_surjective_mod_three_two s hs hsmod 2,
        cube_surjective_mod_three_two s hs hsmod 3⟩
    · exact ⟨every_factor_cube_surjective p hp hpmod r hr (by simpa [T] using hrT) 2,
        every_factor_cube_surjective p hp hpmod r hr (by simpa [T] using hrT) 3⟩
  have hmutS : ∀ r : ℕ, r.Prime → r∣S → ∃ x : ZMod r, x^3=(T:ZMod r) := by
    intro r hr hrS
    have hrs := hsdiv r hr hrS
    subst r
    exact cube_surjective_mod_three_two s hs hsmod (T:ZMod s)
  have hmutT : ∀ r : ℕ, r.Prime → r∣T → ∃ x : ZMod r, x^3=(S:ZMod r) := by
    intro r hr hrT
    exact every_factor_cube_surjective p hp hpmod r hr (by simpa [T] using hrT) (S:ZMod r)
  refine ⟨A,B,S,T,p,s,hApos,hBpos,hTpos,hTS,haodd,hAB,hB3,hST,hS2,hS3,hT2,hT3,
    hA3,hB3',hAunit,hBunit,hAB15,hAnsq,hBnsq,hABnsq,hratnsq,hbound,
    hp,hpmod,hs,hsmod,rfl,rfl,hS15,hT15,castS,castT,hnocube,?_,?_,hroots,hmutS,hmutT,
    castA m hMm,castB m hMm,rfl,rfl⟩
  · rw [castA m hMm,castB m hMm,castS]
    ring
  · rw [castA m hMm,castB m hMm,castT]
    ring


/-- The original finite-model statement, retaining its public interface. -/
theorem square_finite_models_with_all_root_prime_tests (m : ℕ) (hm : 0 < m) :
    ∃ A B S T p s : ℕ,
      0<A ∧ 0<B ∧ 0<T ∧ T<S ∧ ¬2∣A ∧ A.Coprime B ∧ ¬3∣B ∧
      S.Coprime T ∧ ¬2∣S ∧ ¬3∣S ∧ ¬2∣T ∧ ¬3∣T ∧
      (A:ZMod 3)=2 ∧ (B:ZMod 3)=2 ∧
      IsUnit (A:ZMod 15561) ∧ IsUnit (B:ZMod 15561) ∧
      (A:ZMod 15561)^3=(B:ZMod 15561)^3 ∧
      ¬IsSquare A ∧ ¬IsSquare B ∧ ¬IsSquare (A*B) ∧
      ¬IsSquare ((A:ℚ)/(B:ℚ)) ∧
      27*A^3 < 2*B^3 ∧
      p.Prime ∧ p%3=2 ∧ s.Prime ∧ s%3=2 ∧ T=5*p ∧ S=s^2 ∧
      (S:ZMod 15561)=1 ∧ (T:ZMod 15561)= -5 ∧
      (S:ZMod m)=1 ∧ (T:ZMod m)= -5 ∧
      (∀ t : ℚ, (T:ℚ)≠t^3 ∧ (T:ℚ)≠2*t^3 ∧ (T:ℚ)≠5*t^3) ∧
      2*(B:ZMod m)^3=3*(A:ZMod m)^3+(S:ZMod m)^2 ∧
      2*(B:ZMod m)^3=27*(A:ZMod m)^3+(T:ZMod m)^2 ∧
      (∀ r : ℕ, r.Prime → (r∣S ∨ r∣T) →
        (∃ x : ZMod r, x^3=2) ∧ (∃ y : ZMod r, y^3=3)) ∧
      (∀ r : ℕ, r.Prime → r∣S → ∃ x : ZMod r, x^3=(T:ZMod r)) ∧
      (∀ r : ℕ, r.Prime → r∣T → ∃ x : ZMod r, x^3=(S:ZMod r)) := by
  obtain ⟨A,B,S,T,p,s,hApos,hBpos,hTpos,hTS,haodd,hAB,hB3,hST,hS2,hS3,hT2,hT3,
    hA3,hB3',hAunit,hBunit,hAB15,hAnsq,hBnsq,hABnsq,hratnsq,hbound,
    hp,hpmod,hs,hsmod,hTp,hSs,hS15,hT15,castS,castT,hnocube,heq1,heq2,hroots,hmutS,hmutT,
    _,_,_,_⟩ := square_finite_models_with_all_root_prime_tests_explicit m hm
  exact ⟨A,B,S,T,p,s,hApos,hBpos,hTpos,hTS,haodd,hAB,hB3,hST,hS2,hS3,hT2,hT3,
    hA3,hB3',hAunit,hBunit,hAB15,hAnsq,hBnsq,hABnsq,hratnsq,hbound,
    hp,hpmod,hs,hsmod,hTp,hSs,hS15,hT15,castS,castT,hnocube,heq1,heq2,hroots,hmutS,hmutT⟩

#print axioms prime_approximates_neg_one_above
#print axioms five_mul_prime_not_small_multiple_cube
#print axioms square_finite_models_with_all_root_prime_tests_explicit
#print axioms square_finite_models_with_all_root_prime_tests
end Erdos672FourCubicDoubleLocal
