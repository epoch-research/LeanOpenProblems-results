import Submission.Erdos672FourCubicSquareSystem

/-!
# Exact lifting of the restricted positive genus-two oval

For relatively prime positive naturals `A,B`, with `A` odd and `3 ∤ B`,
the two integers

```
P = 2*B^3 - 3*A^3,  Q = 2*B^3 - 27*A^3
```

are coprime when `27*A^3 < 2*B^3`.  A rational point on
`v² = (2-3(A/B)³)(2-27(A/B)³)` makes `P*Q` an integer square.
Hence each factor is an integer square.  The resulting primitive square
system reconstructs a positive primitive four-term cube-product witness.
This proves an *equivalence* with the complement of the length-four cubic
specification; it does not prove that the restricted oval is empty.
-/
namespace Erdos672FourCubicGenusTwoExact
open Erdos672FourCubicSquareSystem

/-- The positive component, with a reduced numerator/denominator of the
primitive parity type forced by a length-four counterexample. -/
def RestrictedPositiveGenusTwoPoint : Prop :=
  ∃ A B : ℕ,
    0 < A ∧ 0 < B ∧ ¬ 2 ∣ A ∧ A.Coprime B ∧ ¬ 3 ∣ B ∧
    27*A^3 < 2*B^3 ∧ ∃ v : ℚ,
      v^2=81*((A:ℚ)/(B:ℚ))^6-60*((A:ℚ)/(B:ℚ))^3+4

/-- The two positive natural factors of the genus-two sextic are coprime. -/
theorem genus_two_factors_coprime (A B : ℕ)
    (hodd : ¬ 2 ∣ A) (hAB : A.Coprime B) (hB3 : ¬ 3 ∣ B)
    (hbd : 27*A^3 < 2*B^3) :
    (2*B^3-3*A^3).Coprime (2*B^3-27*A^3) := by
  let P := 2*B^3-3*A^3
  let Q := 2*B^3-27*A^3
  have hPa : 3*A^3 ≤ 2*B^3 := by omega
  have hQa : 27*A^3 ≤ 2*B^3 := by omega
  have hP : P+3*A^3=2*B^3 := by dsimp [P]; omega
  have hQ : Q+27*A^3=2*B^3 := by dsimp [Q]; omega
  have hPodd : ¬ 2 ∣ P := by
    intro h
    have hsum : 2 ∣ P+3*A^3 := by rw [hP]; exact dvd_mul_right 2 (B^3)
    have hh : 2 ∣ 3*A^3 := by
      have hh := Nat.dvd_sub hsum h
      simpa using hh
    have hA3 : 2 ∣ A^3 := (Nat.prime_two.dvd_mul.mp hh).resolve_left (by decide)
    exact hodd (Nat.prime_two.dvd_of_dvd_pow hA3)
  have hP3 : ¬ 3 ∣ P := by
    intro h
    have hsum : 3 ∣ P+3*A^3 := dvd_add h (dvd_mul_right 3 (A^3))
    rw [hP] at hsum
    have hBpow : 3 ∣ B^3 := (Nat.prime_three.dvd_mul.mp hsum).resolve_left (by decide)
    exact hB3 (Nat.prime_three.dvd_of_dvd_pow hBpow)
  change P.Coprime Q
  by_contra hh
  obtain ⟨p,hp,hpP,hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hp2 : ¬ p ∣ 2 := by
    intro h
    have heq : p=2 := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
    subst p
    exact hPodd hpP
  have hp3 : ¬ p ∣ 3 := by
    intro h
    have heq : p=3 := ((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one
    subst p
    exact hP3 hpP
  have hp24 : ¬ p ∣ 24 := by
    intro h
    have hh : p ∣ (2:ℕ)^3*3 := by norm_num at h ⊢; exact h
    rcases hp.dvd_mul.mp hh with h | h
    · exact hp2 (hp.dvd_of_dvd_pow h)
    · exact hp3 h
  have hdiff : Q+24*A^3=P := by omega
  have hpA : p ∣ A := by
    rw [←hdiff] at hpP
    have hh : p ∣ 24*A^3 := by
      have hh := Nat.dvd_sub hpP hpQ
      simpa using hh
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hh).resolve_left hp24)
  have hpB : p ∣ B := by
    have hh : p ∣ 2*B^3 := by
      rw [←hP]
      exact dvd_add hpP (dvd_mul_of_dvd_right (dvd_pow hpA (by decide)) _)
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hh).resolve_left hp2)
  have hh := Nat.dvd_gcd hpA hpB
  rw [hAB.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

/-- A restricted positive genus-two point lifts to the exact integral square
system, not just to a necessary condition. -/
theorem restricted_genus_two_gives_square_system
    (h : RestrictedPositiveGenusTwoPoint) : PrimitivePositiveSquareSystem := by
  obtain ⟨A,B,hA,hB,hodd,hAB,hB3,hbd,v,hv⟩ := h
  let P := 2*B^3-3*A^3
  let Q := 2*B^3-27*A^3
  have hP : P+3*A^3=2*B^3 := by dsimp [P]; omega
  have hQ : Q+27*A^3=2*B^3 := by dsimp [Q]; omega
  have hQpos : 0<Q := by dsimp [Q]; omega
  have hcopPQ : P.Coprime Q := genus_two_factors_coprime A B hodd hAB hB3 hbd
  have hBq : (B:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hB)
  have hPq : (P:ℚ)=2*(B:ℚ)^3-3*(A:ℚ)^3 := by
    have hh : (P:ℚ)+3*(A:ℚ)^3=2*(B:ℚ)^3 := by exact_mod_cast hP
    linarith
  have hQq : (Q:ℚ)=2*(B:ℚ)^3-27*(A:ℚ)^3 := by
    have hh : (Q:ℚ)+27*(A:ℚ)^3=2*(B:ℚ)^3 := by exact_mod_cast hQ
    linarith
  have hprod : (((B:ℚ)^3)*v)^2=(P:ℚ)*(Q:ℚ) := by
    rw [mul_pow,hv,hPq,hQq]
    field_simp
    ring
  have hsq : IsSquare (P*Q) := by
    apply Rat.isSquare_natCast_iff.mp
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨(B:ℚ)^3*v, by simpa using hprod.symm⟩
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hg : IsUnit (gcd P Q) := by simpa [hcopPQ.gcd_eq_one]
  obtain ⟨S,hS⟩ := exists_eq_pow_of_mul_eq_pow hg hz
  have hz' : Q*P=z^2 := by simpa [Nat.mul_comm] using hz
  have hg' : IsUnit (gcd Q P) := by rw [gcd_comm]; exact hg
  obtain ⟨T,hT⟩ := exists_eq_pow_of_mul_eq_pow hg' hz'
  have hTpos : 0<T := by rw [hT] at hQpos; nlinarith
  have hdiff : Q+24*A^3=P := by omega
  rw [hS,hT] at hdiff
  have hlt : T<S := by
    by_contra h
    have hh : S ≤ T := by omega
    have hp := Nat.pow_le_pow_left hh 2
    have hA3 : 0<A^3 := pow_pos hA _
    nlinarith only [hdiff,hp,hA3]
  refine ⟨A,B,S,T,hA,hB,hTpos,hlt,hodd,hAB,hB3,?_,?_⟩
  · rw [hS] at hP
    omega
  · rw [hT] at hQ
    omega

/-- The square system produces the restricted positive genus-two point. -/
theorem square_system_gives_restricted_genus_two
    (h : PrimitivePositiveSquareSystem) : RestrictedPositiveGenusTwoPoint := by
  obtain ⟨A,B,S,T,hA,hB,hTpos,hlt,hodd,hAB,hB3,hS,hT⟩ := h
  have hBq : (B:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hB)
  have hbd : 27*A^3 < 2*B^3 := by
    have ht : 0<T^2 := pow_pos hTpos _
    omega
  have hSq : (S:ℚ)^2=2*(B:ℚ)^3-3*(A:ℚ)^3 := by
    have hh : 2*(B:ℚ)^3=3*(A:ℚ)^3+(S:ℚ)^2 := by exact_mod_cast hS
    linarith
  have hTq : (T:ℚ)^2=2*(B:ℚ)^3-27*(A:ℚ)^3 := by
    have hh : 2*(B:ℚ)^3=27*(A:ℚ)^3+(T:ℚ)^2 := by exact_mod_cast hT
    linarith
  have hprod : ((S:ℚ)*(T:ℚ))^2 =
      (2*(B:ℚ)^3-3*(A:ℚ)^3)*(2*(B:ℚ)^3-27*(A:ℚ)^3) := by
    rw [mul_pow,hSq,hTq]
  refine ⟨A,B,hA,hB,hodd,hAB,hB3,hbd,(S:ℚ)*(T:ℚ)/(B:ℚ)^3,?_⟩
  field_simp
  nlinarith only [hprod]

/-- The restricted positive genus-two point and the primitive integral
square system are equivalent. -/
theorem restricted_genus_two_iff_square_system :
    RestrictedPositiveGenusTwoPoint ↔ PrimitivePositiveSquareSystem :=
  ⟨restricted_genus_two_gives_square_system, square_system_gives_restricted_genus_two⟩

/-- The exact cubic case is equivalent to nonexistence of the restricted
positive genus-two point. -/
theorem erdos672_four_cubed_iff_no_restricted_genus_two :
    Erdos672.Erdos672With 4 3 ↔ ¬ RestrictedPositiveGenusTwoPoint := by
  rw [erdos672_four_cubed_iff_no_square_system]
  constructor
  · intro h hp
    exact h (restricted_genus_two_gives_square_system hp)
  · intro h hs
    exact h (square_system_gives_restricted_genus_two hs)

#print axioms restricted_genus_two_iff_square_system
#print axioms genus_two_factors_coprime
#print axioms restricted_genus_two_gives_square_system
#print axioms square_system_gives_restricted_genus_two
#print axioms erdos672_four_cubed_iff_no_restricted_genus_two
end Erdos672FourCubicGenusTwoExact
