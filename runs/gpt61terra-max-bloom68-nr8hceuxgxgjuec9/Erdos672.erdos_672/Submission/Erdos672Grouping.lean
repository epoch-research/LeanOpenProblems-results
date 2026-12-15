import Submission.ConcordantDescent
import Submission.ExploreAP

/-!
# Factor grouping and two squareclasses

These unconditional lemmas use the already-proved Euler four-factor theorem.
They do not assert the unrestricted Erdős 672 conjecture.
-/

open scoped BigOperators

namespace Erdos672Grouping

/-- Eight distinct terms of a positive AP can be paired into four products
which themselves form a nonconstant AP. Consequently their product is not a
square. The index pattern is `0,3,5,6,9,10,12,15`. -/
theorem grouped_eight_not_square (x d q : ℕ) (hx : 0 < x) (hd : 0 < d) :
    (x*(x+9*d))*((x+3*d)*(x+10*d))*
      ((x+5*d)*(x+12*d))*((x+6*d)*(x+15*d)) ≠ q^2 := by
  let A := x*(x+9*d)
  let D := 4*x*d+30*d^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hgroup :
      (x*(x+9*d))*((x+3*d)*(x+10*d))*
        ((x+5*d)*(x+12*d))*((x+6*d)*(x+15*d)) =
      A*(A+D)*(A+2*D)*(A+3*D) := by
    dsimp [A,D]
    ring
  intro h
  apply ConcordantDescent.euler_four_square_product A D q hA hD
  rw [← hgroup]
  exact h


/-- A square product of the eight grouped terms would explicitly produce
four nonconstant integer squares in AP. -/
theorem grouped_eight_produces_four_squares (x d q : ℕ) (hx : 0 < x) (hd : 0 < d)
    (h : (x*(x+9*d))*((x+3*d)*(x+10*d))*
      ((x+5*d)*(x+12*d))*((x+6*d)*(x+15*d)) = q^2) :
    ∃ a b c e : ℤ, a^2+c^2=2*b^2 ∧ b^2+e^2=2*c^2 ∧ a^2 ≠ b^2 := by
  let A := x*(x+9*d)
  let D := 4*x*d+30*d^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  apply EulerFourPartial.ap4_square_produces_four_squares hA hD
  calc
    A*(A+D)*(A+2*D)*(A+3*D) =
        (x*(x+9*d))*((x+3*d)*(x+10*d))*
          ((x+5*d)*(x+12*d))*((x+6*d)*(x+15*d)) := by dsimp [A,D]; ring
    _ = q^2 := h

/-- Four Boolean colours can be split into two equal-coloured pairs. -/
def Pairable (a b c e : Bool) : Prop :=
  (a=b ∧ c=e) ∨ (a=c ∧ b=e) ∨ (a=e ∧ b=c)

/-- Among seven two-coloured positions, one of the five four-term APs
`0123`, `1234`, `2345`, `3456`, `0246` is pairable. -/
theorem seven_two_colour_pairing (f : Fin 7 → Bool) :
    Pairable (f 0) (f 1) (f 2) (f 3) ∨
    Pairable (f 1) (f 2) (f 3) (f 4) ∨
    Pairable (f 2) (f 3) (f 4) (f 5) ∨
    Pairable (f 3) (f 4) (f 5) (f 6) ∨
    Pairable (f 0) (f 2) (f 4) (f 6) := by
  have h : ∀ a b c e g h j : Bool,
    Pairable a b c e ∨ Pairable b c e g ∨ Pairable c e g h ∨
    Pairable e g h j ∨ Pairable a c g j := by
      unfold Pairable
      decide
  exact h (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)

/-- A product is a square when its four squareclass coefficients pair up. -/
theorem square_of_pairable (C : Bool → ℕ) (a b c e : Bool)
    (r s t u : ℕ) (hp : Pairable a b c e) :
    IsSquare ((C a*r^2)*(C b*s^2)*(C c*t^2)*(C e*u^2)) := by
  rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h1,h2]
    refine ⟨C b*C e*r*s*t*u, ?_⟩
    ring
  · rw [h1,h2]
    refine ⟨C c*C e*r*s*t*u, ?_⟩
    ring
  · rw [h1,h2]
    refine ⟨C e*C c*r*s*t*u, ?_⟩
    ring

/-- Euler's theorem forbids pairable squareclasses on any positive 4-term AP. -/
theorem not_pairable_of_four_terms (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (C : Bool → ℕ) (a b c e : Bool) (r s t u : ℕ)
    (h0 : n = C a*r^2) (h1 : n+d = C b*s^2)
    (h2 : n+2*d = C c*t^2) (h3 : n+3*d = C e*u^2) :
    ¬ Pairable a b c e := by
  intro hp
  have hs := square_of_pairable C a b c e r s t u hp
  rw [← h0, ← h1, ← h2, ← h3] at hs
  obtain ⟨q,hq⟩ := hs.exists_sq
  exact ConcordantDescent.euler_four_square_product n d q hn hd hq

/-- A length-seven positive AP cannot be represented using only two fixed
squareclasses. No assumption about its full product or gcd is needed. -/
theorem two_squareclasses_cannot_seven (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (C : Bool → ℕ) (f : Fin 7 → Bool) (r : Fin 7 → ℕ)
    (hrepr : ∀ i, n+(i.val)*d = C (f i)*(r i)^2) : False := by
  have h0 : n = C (f 0)*(r 0)^2 := by simpa using hrepr 0
  have h1 : n+d = C (f 1)*(r 1)^2 := by simpa using hrepr 1
  have h2 : n+2*d = C (f 2)*(r 2)^2 := by simpa using hrepr 2
  have h3 : n+3*d = C (f 3)*(r 3)^2 := by simpa using hrepr 3
  have h4 : n+4*d = C (f 4)*(r 4)^2 := by simpa using hrepr 4
  have h5 : n+5*d = C (f 5)*(r 5)^2 := by simpa using hrepr 5
  have h6 : n+6*d = C (f 6)*(r 6)^2 := by simpa using hrepr 6
  have z0 := not_pairable_of_four_terms n d hn hd C
    (f 0) (f 1) (f 2) (f 3) (r 0) (r 1) (r 2) (r 3) h0 h1 h2 h3
  have z1 := not_pairable_of_four_terms (n+d) d (by omega) hd C
    (f 1) (f 2) (f 3) (f 4) (r 1) (r 2) (r 3) (r 4) h1
    (by convert h2 using 1 ; ring) (by convert h3 using 1 ; ring)
    (by convert h4 using 1 ; ring)
  have z2 := not_pairable_of_four_terms (n+2*d) d (by positivity) hd C
    (f 2) (f 3) (f 4) (f 5) (r 2) (r 3) (r 4) (r 5) h2
    (by convert h3 using 1 ; ring) (by convert h4 using 1 ; ring)
    (by convert h5 using 1 ; ring)
  have z3 := not_pairable_of_four_terms (n+3*d) d (by positivity) hd C
    (f 3) (f 4) (f 5) (f 6) (r 3) (r 4) (r 5) (r 6) h3
    (by convert h4 using 1 ; ring) (by convert h5 using 1 ; ring)
    (by convert h6 using 1 ; ring)
  have z4 := not_pairable_of_four_terms n (2*d) hn (by positivity) C
    (f 0) (f 2) (f 4) (f 6) (r 0) (r 2) (r 4) (r 6) h0
    (by simpa using h2) (by convert h4 using 1; ring)
    (by convert h6 using 1; ring)
  rcases seven_two_colour_pairing f with h | h | h | h | h
  · exact z0 h
  · exact z1 h
  · exact z2 h
  · exact z3 h
  · exact z4 h

/-- The eight-index obstruction in an arbitrary index subprogression. -/
theorem indexed_eight_not_square (n d a h q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hh : 0 < h) :
    ((n+a*d)*(n+(a+9*h)*d))*
      ((n+(a+3*h)*d)*(n+(a+10*h)*d))*
      ((n+(a+5*h)*d)*(n+(a+12*h)*d))*
      ((n+(a+6*h)*d)*(n+(a+15*h)*d)) ≠ q^2 := by
  have H := grouped_eight_not_square (n+a*d) (h*d) q (by positivity) (by positivity)
  convert H using 1 ; ring

/-- A nonzero square factor cannot turn a nonsquare natural number into a square. -/
theorem nonsquare_mul_square {a b : ℕ} (hb : b ≠ 0)
    (ha : ¬ IsSquare a) (hsb : IsSquare b) : ¬ IsSquare (a*b) := by
  intro hab
  have habq : IsSquare ((a : ℚ)*(b : ℚ)) := by
    simpa only [Nat.cast_mul] using (Rat.isSquare_natCast_iff.mpr hab)
  have hbq : IsSquare (b : ℚ) := Rat.isSquare_natCast_iff.mpr hsb
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hdiv := habq.div hbq
  have haq : IsSquare (a : ℚ) := by simpa [hb0] using hdiv
  exact ha (Rat.isSquare_natCast_iff.mp haq)

/-- If the remaining factors form a nonzero square, the eight-index pattern
prevents the entire product from being a square. -/
theorem grouped_eight_with_square_complement (x d b q : ℕ)
    (hx : 0 < x) (hd : 0 < d) (hb : b ≠ 0) (hsb : IsSquare b) :
    ((x*(x+9*d))*((x+3*d)*(x+10*d))*
      ((x+5*d)*(x+12*d))*((x+6*d)*(x+15*d)))*b ≠ q^2 := by
  intro h
  have ha : ¬ IsSquare ((x*(x+9*d))*((x+3*d)*(x+10*d))*
      ((x+5*d)*(x+12*d))*((x+6*d)*(x+15*d))) := by
    intro ha
    obtain ⟨r,hr⟩ := ha.exists_sq
    exact grouped_eight_not_square x d r hx hd hr
  have hab : IsSquare (((x*(x+9*d))*((x+3*d)*(x+10*d))*
      ((x+5*d)*(x+12*d))*((x+6*d)*(x+15*d)))*b) := ⟨q, by simpa [pow_two] using h⟩
  exact nonsquare_mul_square hb ha hsb hab

/-- The five-term square-product example is genuinely nonprimitive, and its
primitive normalization does not have a square product. -/
theorem nonprimitive_five_square_example :
    120*240*360*480*600 = 1728000^2 ∧ Nat.gcd 120 120 = 120 ∧
      1*2*3*4*5 = 120 ∧ ¬ IsSquare (1*2*3*4*5 : ℕ) := by
  norm_num


/-- A term is isolated if it is coprime to the product of all the others. -/
def Isolated (k n d i : ℕ) : Prop :=
  (n+i*d).Coprime (∏ j ∈ (Finset.range k).erase i, (n+j*d))

/-- In a square product, an isolated term is a square. -/
theorem isolated_term_is_square {k n d i q : ℕ} (hi : i < k)
    (hiso : Isolated k n d i) (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    IsSquare (n+i*d) := by
  have himem : i ∈ Finset.range k := Finset.mem_range.mpr hi
  have heq : (n+i*d) * (∏ j ∈ (Finset.range k).erase i, (n+j*d)) = q^2 :=
    (Finset.mul_prod_erase (Finset.range k) (fun j => n+j*d) himem).trans hprod
  obtain ⟨r, _, hr, _⟩ := ConcordantDescent.coprime_factors_of_square hiso heq
  exact ⟨r, by simpa [pow_two] using hr⟩

/-- Four isolated positions forming an index AP are enough. The remaining
terms need not be pairwise coprime to each other, and no primitivity or
positivity assumption on the first term is required. -/
theorem ap_not_square_of_four_isolated {k n d a h : ℕ}
    (hd : 0 < d) (hh : 0 < h) (hbound : a+3*h < k)
    (hiso : ∀ j : Fin 4, Isolated k n d (a+j.val*h)) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^2 := by
  intro hp
  have h0 : IsSquare (n+a*d) := isolated_term_is_square (by omega)
    (by simpa using hiso 0) hp
  have h1 : IsSquare (n+(a+h)*d) := isolated_term_is_square (by omega)
    (by simpa using hiso 1) hp
  have h2 : IsSquare (n+(a+2*h)*d) := isolated_term_is_square (by omega)
    (by simpa using hiso 2) hp
  have h3 : IsSquare (n+(a+3*h)*d) := isolated_term_is_square hbound
    (by simpa using hiso 3) hp
  obtain ⟨r0,hr0⟩ := h0.exists_sq
  obtain ⟨r1,hr1⟩ := h1.exists_sq
  obtain ⟨r2,hr2⟩ := h2.exists_sq
  obtain ⟨r3,hr3⟩ := h3.exists_sq
  have ha : r0^2+r2^2 = 2*r1^2 := by rw [←hr0,←hr1,←hr2]; ring
  have hb : r1^2+r3^2 = 2*r2^2 := by rw [←hr1,←hr2,←hr3]; ring
  have he := ConcordantDescent.fermat_four_squares r0 r1 r2 r3 ha hb
  rw [←hr0, ←hr1] at he
  have hpos : 0 < h*d := Nat.mul_pos hh hd
  nlinarith

/-- Every even exponent is excluded under the same four-isolated-term criterion. -/
theorem ap_not_even_power_of_four_isolated {k n d a h l : ℕ}
    (hd : 0 < d) (hh : 0 < h) (hbound : a+3*h < k)
    (hiso : ∀ j : Fin 4, Isolated k n d (a+j.val*h))
    (hl : 2 ∣ l) (q : ℕ) : (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  obtain ⟨r, rfl⟩ := hl
  simpa only [← pow_mul, Nat.mul_comm] using
    ap_not_square_of_four_isolated hd hh hbound hiso (q^r)

/-- The same criterion in the specification's finset/AP language. -/
theorem spec_even_of_four_isolated {k l : ℕ} (hl : 2 ∣ l) :
    ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
      (∃ a h, 0 < h ∧ a+3*h < k ∧
        ∀ j : Fin 4, Isolated k n d (a+j.val*h)) →
      Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q^l := by
  intro s _ n _ d hd _ ⟨a,h,hh,hbound,hiso⟩ hap q
  have heq : s = ExploreAP.ap k n d := ((ExploreAP.ap_spec_iff s k n d).mp hap).2
  rw [heq, ExploreAP.ap_prod k n d hd]
  exact ap_not_even_power_of_four_isolated hd hh hbound hiso hl q

/-- At length eight, the four even-indexed terms are isolated, although the
two even-valued terms at indices 1 and 3 share a factor of 2. Thus the
four-isolated criterion is strictly weaker than pairwise coprimality. -/
theorem isolated_not_pairwise_example :
    (∀ j : Fin 4, Isolated 8 1 105 (j.val*2)) ∧ ¬ Nat.Coprime 106 316 := by
  constructor
  · intro j
    fin_cases j <;> unfold Isolated Nat.Coprime <;> decide
  · norm_num [Nat.Coprime]

/-- The explicit primitive progression `1,106,...,736` is covered for all
even exponents, although its step is not divisible by the length-8 primorial. -/
theorem eight_step_105_not_even_power (l q : ℕ) (hl : 2 ∣ l) :
    (∏ j ∈ Finset.range 8, (1+j*105)) ≠ q^l := by
  apply ap_not_even_power_of_four_isolated (a := 0) (h := 2) (by decide)
    (by decide) (by decide) ?_ hl q
  intro j
  simpa using isolated_not_pairwise_example.1 j




#print axioms grouped_eight_not_square
#print axioms grouped_eight_produces_four_squares
#print axioms seven_two_colour_pairing
#print axioms square_of_pairable
#print axioms not_pairable_of_four_terms
#print axioms two_squareclasses_cannot_seven
#print axioms indexed_eight_not_square
#print axioms nonsquare_mul_square
#print axioms grouped_eight_with_square_complement
#print axioms nonprimitive_five_square_example
#print axioms isolated_term_is_square
#print axioms ap_not_square_of_four_isolated
#print axioms ap_not_even_power_of_four_isolated
#print axioms spec_even_of_four_isolated
#print axioms isolated_not_pairwise_example
#print axioms eight_step_105_not_even_power

end Erdos672Grouping
