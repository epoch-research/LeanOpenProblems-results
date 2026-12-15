import Submission.ConcordantDescent
import Submission.Erdos672Attack

/-!
# Additional product groupings for Erdős 672

This file does not use either placeholder in `Spec.lean`.  It establishes a
second eight-index obstruction using the four-squares theorem, and reduces a
five-index odd-power pattern to the *separately stated* no-three-powers-in-AP
property.  The latter property is not assumed as an axiom here.
-/

open scoped BigOperators

namespace Erdos672PairGrouping

set_option maxHeartbeats 2000000

/-- A repeated square coefficient controls the actual integer root gap, not
just the square of the index gap.  No square-product or coprimality
hypothesis is required. -/
theorem repeated_square_coefficient_gap
    {n d i j a x y : ℕ} (hn : 0 < n) (hd : 0 < d) (hij : i < j)
    (hi : n+i*d = a*x^2) (hj : n+j*d = a*y^2) :
    a*(2*x+1) ≤ (j-i)*d := by
  have hterm : n+i*d < n+j*d :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hd) n
  have ha : 0 < a := by
    by_contra h
    have : a = 0 := by omega
    simp [this] at hi
    omega
  have hsq : x^2 < y^2 := (Nat.mul_lt_mul_left ha).mp (by simpa [hi,hj] using hterm)
  have hxy : x < y := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  have hspacing : x^2+2*x+1 ≤ y^2 := by
    have hh := Nat.pow_le_pow_left (show x+1 ≤ y by omega) 2
    nlinarith
  have hspacing' := Nat.mul_le_mul_left a hspacing
  have hdecomp : n+j*d = (n+i*d)+(j-i)*d := by
    have hindex : i+(j-i)=j := Nat.add_sub_of_le (Nat.le_of_lt hij)
    calc
      n+j*d = n+(i+(j-i))*d := by rw [hindex]
      _ = (n+i*d)+(j-i)*d := by ring
  nlinarith [hi,hj,hdecomp,hspacing']

/-- A coefficient-sensitive strengthening of the repeated-core height:
`4*a*(n+i*d) < ((j-i)*d)^2`. -/
theorem repeated_square_coefficient_strong_height
    {n d i j a x y : ℕ} (hn : 0 < n) (hd : 0 < d) (hij : i < j)
    (hi : n+i*d = a*x^2) (hj : n+j*d = a*y^2) :
    4*a*(n+i*d) < ((j-i)*d)^2 := by
  have ha : 0 < a := by
    by_contra h
    have : a = 0 := by omega
    simp [this] at hi
    omega
  have hgap := repeated_square_coefficient_gap hn hd hij hi hj
  have hs : 2*a*x < (j-i)*d := by nlinarith
  calc
    4*a*(n+i*d) = (2*a*x)^2 := by rw [hi]; ring
    _ < ((j-i)*d)^2 := Nat.pow_lt_pow_left hs (by decide)

/-- Four pairs with the same product of indices and sums in arithmetic
progression give four term-products in arithmetic progression. -/
theorem four_pair_identity (n d : ℕ) :
    ((n+28*d)*(n+36*d))*((n+21*d)*(n+48*d))*
        ((n+18*d)*(n+56*d))*((n+16*d)*(n+63*d)) =
      ((n+28*d)*(n+36*d))*
        (((n+28*d)*(n+36*d))+5*n*d)*
        (((n+28*d)*(n+36*d))+2*(5*n*d))*
        (((n+28*d)*(n+36*d))+3*(5*n*d)) := by
  ring

/-- The product at indices `16,18,21,28,36,48,56,63` cannot be a square.
This is a different pattern from the minimal-width pattern in
`Erdos672Grouping.lean`. -/
theorem equal_index_product_eight_not_square (n d q : ℕ)
    (hn : 0 < n) (hd : 0 < d) :
    ((n+28*d)*(n+36*d))*((n+21*d)*(n+48*d))*
      ((n+18*d)*(n+56*d))*((n+16*d)*(n+63*d)) ≠ q^2 := by
  let A := (n+28*d)*(n+36*d)
  let D := 5*n*d
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hi := four_pair_identity n d
  change _ = A*(A+D)*(A+2*D)*(A+3*D) at hi
  intro h
  apply ConcordantDescent.euler_four_square_product A D q hA hD
  rw [← hi]
  exact h

/-- Translating and dilating the eight indices preserves the obstruction. -/
theorem indexed_equal_product_eight_not_square (n d a h q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hh : 0 < h) :
    ((n+(a+28*h)*d)*(n+(a+36*h)*d))*
      ((n+(a+21*h)*d)*(n+(a+48*h)*d))*
      ((n+(a+18*h)*d)*(n+(a+56*h)*d))*
      ((n+(a+16*h)*d)*(n+(a+63*h)*d)) ≠ q^2 := by
  have H := equal_index_product_eight_not_square (n+a*d) (h*d) q (by positivity)
    (by positivity)
  convert H using 1 <;> ring

/-- At the excluded zero-start boundary, the grouped products coincide.
Consequently the same eight positive index values have a square product;
strict positivity of the *original* start in the theorem above is essential. -/
theorem eight_boundary_identity :
    (28*36)*(21*48)*(18*56)*(16*63) = (1008^2)^2 := by
  norm_num

/-- The boundary coefficient pattern `T_i = i*x_i^2` cannot occur at these
indices in any positive rational AP.  It is enough to use the four-squares
theorem, with no global-product or coprimality hypothesis. -/
theorem no_positive_rational_square_boundary_pattern (n d : ℚ)
    (hn : 0 < n) (hd : 0 < d) (f : ℕ → ℚ)
    (hrepr : ∀ i ∈ ({16,18,21,28,36,48,56,63} : Finset ℕ),
      n+(i : ℚ)*d = (i : ℚ)*(f i)^2) : False := by
  have h16 : n+16*d = 16*(f 16)^2 := by simpa using hrepr 16 (by norm_num)
  have h18 : n+18*d = 18*(f 18)^2 := by simpa using hrepr 18 (by norm_num)
  have h21 : n+21*d = 21*(f 21)^2 := by simpa using hrepr 21 (by norm_num)
  have h28 : n+28*d = 28*(f 28)^2 := by simpa using hrepr 28 (by norm_num)
  have h36 : n+36*d = 36*(f 36)^2 := by simpa using hrepr 36 (by norm_num)
  have h48 : n+48*d = 48*(f 48)^2 := by simpa using hrepr 48 (by norm_num)
  have h56 : n+56*d = 56*(f 56)^2 := by simpa using hrepr 56 (by norm_num)
  have h63 : n+63*d = 63*(f 63)^2 := by simpa using hrepr 63 (by norm_num)
  let a := f 28 * f 36
  let b := f 21 * f 48
  let c := f 18 * f 56
  let e := f 16 * f 63
  have hp0 : (n+28*d)*(n+36*d) = 1008*a^2 := by
    rw [h28,h36]; dsimp [a]; ring
  have hp1 : (n+21*d)*(n+48*d) = 1008*b^2 := by
    rw [h21,h48]; dsimp [b]; ring
  have hp2 : (n+18*d)*(n+56*d) = 1008*c^2 := by
    rw [h18,h56]; dsimp [c]; ring
  have hp3 : (n+16*d)*(n+63*d) = 1008*e^2 := by
    rw [h16,h63]; dsimp [e]; ring
  have hAP1 : a^2+c^2=2*b^2 := by nlinarith [hp0,hp1,hp2]
  have hAP2 : b^2+e^2=2*c^2 := by nlinarith [hp1,hp2,hp3]
  have heq : a^2=b^2 := ConcordantDescent.fermat_four_squares_rat a b c e hAP1 hAP2
  have hnd : 0 < n*d := mul_pos hn hd
  nlinarith [hp0,hp1]

/-- The square boundary obstruction also works for a reversed AP:
only nonzero base and difference are needed. -/
theorem no_nonzero_rational_square_boundary_pattern (n d : ℚ)
    (hn : n ≠ 0) (hd : d ≠ 0) (f : ℕ → ℚ)
    (hrepr : ∀ i ∈ ({16,18,21,28,36,48,56,63} : Finset ℕ),
      n+(i : ℚ)*d = (i : ℚ)*(f i)^2) : False := by
  have h16 : n+16*d = 16*(f 16)^2 := by simpa using hrepr 16 (by norm_num)
  have h18 : n+18*d = 18*(f 18)^2 := by simpa using hrepr 18 (by norm_num)
  have h21 : n+21*d = 21*(f 21)^2 := by simpa using hrepr 21 (by norm_num)
  have h28 : n+28*d = 28*(f 28)^2 := by simpa using hrepr 28 (by norm_num)
  have h36 : n+36*d = 36*(f 36)^2 := by simpa using hrepr 36 (by norm_num)
  have h48 : n+48*d = 48*(f 48)^2 := by simpa using hrepr 48 (by norm_num)
  have h56 : n+56*d = 56*(f 56)^2 := by simpa using hrepr 56 (by norm_num)
  have h63 : n+63*d = 63*(f 63)^2 := by simpa using hrepr 63 (by norm_num)
  let a := f 28 * f 36
  let b := f 21 * f 48
  let c := f 18 * f 56
  let e := f 16 * f 63
  have hp0 : (n+28*d)*(n+36*d) = 1008*a^2 := by
    rw [h28,h36]; dsimp [a]; ring
  have hp1 : (n+21*d)*(n+48*d) = 1008*b^2 := by
    rw [h21,h48]; dsimp [b]; ring
  have hp2 : (n+18*d)*(n+56*d) = 1008*c^2 := by
    rw [h18,h56]; dsimp [c]; ring
  have hp3 : (n+16*d)*(n+63*d) = 1008*e^2 := by
    rw [h16,h63]; dsimp [e]; ring
  have hAP1 : a^2+c^2=2*b^2 := by nlinarith [hp0,hp1,hp2]
  have hAP2 : b^2+e^2=2*c^2 := by nlinarith [hp1,hp2,hp3]
  have heq : a^2=b^2 := ConcordantDescent.fermat_four_squares_rat a b c e hAP1 hAP2
  have hnd : n*d ≠ 0 := mul_ne_zero hn hd
  apply hnd
  nlinarith [hp0,hp1,heq]


/-- A power-free coefficient for an index can be absorbed into the root.
The exponent is arbitrary, and all quantities may be rational. -/
lemma absorb_index_power {T I A B X : ℚ} {l : ℕ}
    (hB : B ≠ 0) (hI : I = A*B^l) (hT : T = A*X^l) :
    T = I*(X/B)^l := by
  rw [hT,hI,div_pow]
  field_simp

/-- The square boundary obstruction also applies to arbitrary coefficients
`A_i` as soon as the index `i` is `A_i` times a rational square.  In
particular, one may take `A_i` to be the squarefree kernel of `i`. -/
theorem no_positive_rational_squarefree_coefficient_pattern (n d : ℚ)
    (hn : 0 < n) (hd : 0 < d) (A B X : ℕ → ℚ)
    (hB : ∀ i ∈ ({16,18,21,28,36,48,56,63} : Finset ℕ), B i ≠ 0)
    (hindex : ∀ i ∈ ({16,18,21,28,36,48,56,63} : Finset ℕ),
      (i : ℚ) = A i*(B i)^2)
    (hterm : ∀ i ∈ ({16,18,21,28,36,48,56,63} : Finset ℕ),
      n+(i : ℚ)*d = A i*(X i)^2) : False := by
  apply no_positive_rational_square_boundary_pattern n d hn hd (fun i => X i/B i)
  intro i hi
  exact absorb_index_power (hB i hi) (hindex i hi) (hterm i hi)

/-- The positive, nonconstant three-powers theorem for a given exponent.
For odd prime exponents this is the theorem of Darmon--Merel, but it is an
explicit hypothesis here and is not added as a Lean axiom. -/
def NoPositiveThreePowerAP (l : ℕ) : Prop :=
  ∀ a b c : ℚ, 0 < a^l → a^l < b^l → a^l+c^l=2*b^l → False

/-- A universal five-index necessary condition: the three grouped products
cannot all lie in a single `l`th-power class. -/
theorem five_groups_not_one_power_class (n d C : ℚ)
    (hn : 0 < n) (hd : 0 < d) (hC : 0 < C)
    (l : ℕ) (hno : NoPositiveThreePowerAP l) (a b c : ℚ)
    (h0 : (n+12*d)^2 = C*a^l)
    (h1 : (n+9*d)*(n+16*d) = C*b^l)
    (h2 : (n+8*d)*(n+18*d) = C*c^l) : False := by
  have hpos : 0 < (n+12*d)^2 := sq_pos_of_pos (by positivity)
  have hnd : 0 < n*d := mul_pos hn hd
  have ha : 0 < a^l := by nlinarith [h0]
  have hab : a^l < b^l := by nlinarith [h0,h1]
  have heq : a^l+c^l=2*b^l := by nlinarith [h0,h1,h2]
  exact hno a b c ha hab heq

/-- The same obstruction also applies to a decreasing index progression.
The first and third grouped products must be positive, but `d` may have
 either sign. -/
theorem five_groups_not_one_power_class_either_direction (n d C : ℚ)
    (hn : n ≠ 0) (hd : d ≠ 0) (hC : 0 < C)
    (hpos0 : 0 < (n+12*d)^2) (hpos2 : 0 < (n+8*d)*(n+18*d))
    (l : ℕ) (hno : NoPositiveThreePowerAP l) (a b c : ℚ)
    (h0 : (n+12*d)^2 = C*a^l)
    (h1 : (n+9*d)*(n+16*d) = C*b^l)
    (h2 : (n+8*d)*(n+18*d) = C*c^l) : False := by
  have hnd : n*d ≠ 0 := mul_ne_zero hn hd
  have ha : 0 < a^l := by nlinarith [h0]
  have hc : 0 < c^l := by nlinarith [h2]
  have heq : a^l+c^l=2*b^l := by nlinarith [h0,h1,h2]
  have hne : a^l ≠ b^l := by
    intro hab
    apply hnd
    nlinarith [h0,h1,hab]
  rcases lt_or_gt_of_ne hne with hab | hab
  · exact hno a b c ha hab heq
  · have hcb : c^l < b^l := by linarith
    have heq' : c^l+a^l=2*b^l := by linarith
    exact hno c b a hc hcb heq'

/-- At five indices, the boundary-type equations give a strictly increasing
three-term AP of rational `l`th powers.  The term at index 12 is used twice. -/
theorem five_indices_force_three_power_ap (n d : ℚ)
    (hn : 0 < n) (hd : 0 < d) (l : ℕ) (f : ℕ → ℚ)
    (hrepr : ∀ i ∈ ({8,9,12,16,18} : Finset ℕ),
      n+(i : ℚ)*d = (i : ℚ)*(f i)^l) :
    ∃ a b c : ℚ, 0 < a^l ∧ a^l < b^l ∧ a^l+c^l=2*b^l := by
  have h8 : n+8*d = 8*(f 8)^l := by simpa using hrepr 8 (by norm_num)
  have h9 : n+9*d = 9*(f 9)^l := by simpa using hrepr 9 (by norm_num)
  have h12 : n+12*d = 12*(f 12)^l := by simpa using hrepr 12 (by norm_num)
  have h16 : n+16*d = 16*(f 16)^l := by simpa using hrepr 16 (by norm_num)
  have h18 : n+18*d = 18*(f 18)^l := by simpa using hrepr 18 (by norm_num)
  let a := f 12 * f 12
  let b := f 9 * f 16
  let c := f 8 * f 18
  have hp0 : (n+12*d)^2 = 144*a^l := by
    rw [h12]; dsimp [a]; rw [mul_pow]; ring
  have hp1 : (n+9*d)*(n+16*d) = 144*b^l := by
    rw [h9,h16]; dsimp [b]; rw [mul_pow]; ring
  have hp2 : (n+8*d)*(n+18*d) = 144*c^l := by
    rw [h8,h18]; dsimp [c]; rw [mul_pow]; ring
  have hpos : 0 < (n+12*d)^2 := sq_pos_of_pos (by positivity)
  have hnd : 0 < n*d := mul_pos hn hd
  refine ⟨a,b,c,?_,?_,?_⟩
  · nlinarith [hp0]
  · nlinarith [hp0,hp1]
  · nlinarith [hp0,hp1,hp2]

/-- Conditional on the no-three-powers theorem, the five-index boundary
pattern is impossible.  The assumption is explicit in the theorem type. -/
theorem no_positive_rational_power_boundary_pattern (n d : ℚ)
    (hn : 0 < n) (hd : 0 < d) (l : ℕ) (hno : NoPositiveThreePowerAP l)
    (f : ℕ → ℚ)
    (hrepr : ∀ i ∈ ({8,9,12,16,18} : Finset ℕ),
      n+(i : ℚ)*d = (i : ℚ)*(f i)^l) : False := by
  obtain ⟨a,b,c,ha,hab,heq⟩ := five_indices_force_three_power_ap n d hn hd l f hrepr
  exact hno a b c ha hab heq

/-- The same reduction covers `l`-power-free index coefficients, including
those at the boundary points in `Erdos672LocalModels.md`. -/
theorem coefficient_pattern_forces_three_power_ap (n d : ℚ)
    (hn : 0 < n) (hd : 0 < d) (l : ℕ) (A B X : ℕ → ℚ)
    (hB : ∀ i ∈ ({8,9,12,16,18} : Finset ℕ), B i ≠ 0)
    (hindex : ∀ i ∈ ({8,9,12,16,18} : Finset ℕ),
      (i : ℚ) = A i*(B i)^l)
    (hterm : ∀ i ∈ ({8,9,12,16,18} : Finset ℕ),
      n+(i : ℚ)*d = A i*(X i)^l) :
    ∃ a b c : ℚ, 0 < a^l ∧ a^l < b^l ∧ a^l+c^l=2*b^l := by
  apply five_indices_force_three_power_ap n d hn hd l (fun i => X i/B i)
  intro i hi
  exact absorb_index_power (hB i hi) (hindex i hi) (hterm i hi)

/-- A genuine primitive positive AP can have a nonconstant 3-AP of equal
squareclasses; such a triple alone is not a four-squares contradiction. -/
theorem primitive_triple_example :
    Nat.gcd 44 5 = 1 ∧ 44+1*5 = 7^2 ∧ 44+25*5 = 13^2 ∧
      44+49*5 = 17^2 ∧ 1+49=2*25 := by
  norm_num

/-- The preceding example is not a counterexample even at length 110: the
term at index 19 is the prime 139, which divides no other term. -/
theorem primitive_triple_example_110_not_power (l q : ℕ) (hl : 1 < l) :
    (∏ i ∈ Finset.range 110, (44+i*5)) ≠ q^l := by
  apply Erdos672Attack.ap_prod_ne_pow_of_large_prime_term (i := 19)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact hl

#print axioms repeated_square_coefficient_gap
#print axioms repeated_square_coefficient_strong_height
#print axioms four_pair_identity
#print axioms equal_index_product_eight_not_square
#print axioms indexed_equal_product_eight_not_square
#print axioms eight_boundary_identity
#print axioms no_positive_rational_square_boundary_pattern
#print axioms no_nonzero_rational_square_boundary_pattern
#print axioms absorb_index_power
#print axioms no_positive_rational_squarefree_coefficient_pattern
#print axioms five_groups_not_one_power_class
#print axioms five_groups_not_one_power_class_either_direction
#print axioms five_indices_force_three_power_ap
#print axioms no_positive_rational_power_boundary_pattern
#print axioms coefficient_pattern_forces_three_power_ap
#print axioms primitive_triple_example
#print axioms primitive_triple_example_110_not_power

end Erdos672PairGrouping
