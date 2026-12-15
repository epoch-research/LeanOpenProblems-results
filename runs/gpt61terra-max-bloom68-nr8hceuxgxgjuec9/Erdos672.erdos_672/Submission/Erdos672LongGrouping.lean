import Submission.ConcordantDescent
import Submission.Erdos672Grouping

/-!
# A twelve-index grouping for Erdős 672

The four products of three terms below form a strictly increasing arithmetic
progression.  Euler's theorem consequently forbids their twelve-factor
product from being a square.  These theorems do not use the placeholders in
`Spec.lean`, and do not assert the unrestricted conjecture.
-/

namespace Erdos672LongGrouping

/-- Four explicitly grouped cubic products form an arithmetic progression. -/
theorem cubic_four_group_identity (n d : ℕ) :
    let A := n*(n+49*d)*(n+62*d)
    let D := 10*n^2*d + 840*n*d^2 + 21560*d^3
    (n+7*d)*(n+44*d)*(n+70*d) = A+D ∧
    (n+14*d)*(n+40*d)*(n+77*d) = A+2*D ∧
    (n+22*d)*(n+35*d)*(n+84*d) = A+3*D := by
  dsimp
  constructor
  · ring
  · constructor <;> ring

/-- The product at twelve distinct indices is never a square. -/
theorem cubic_twelve_not_square (n d q : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (n*(n+49*d)*(n+62*d))*
      ((n+7*d)*(n+44*d)*(n+70*d))*
      ((n+14*d)*(n+40*d)*(n+77*d))*
      ((n+22*d)*(n+35*d)*(n+84*d)) ≠ q^2 := by
  let A := n*(n+49*d)*(n+62*d)
  let D := 10*n^2*d + 840*n*d^2 + 21560*d^3
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hgroup :
      (n*(n+49*d)*(n+62*d))*
        ((n+7*d)*(n+44*d)*(n+70*d))*
        ((n+14*d)*(n+40*d)*(n+77*d))*
        ((n+22*d)*(n+35*d)*(n+84*d)) =
        A*(A+D)*(A+2*D)*(A+3*D) := by
    dsimp [A,D]
    ring
  intro h
  apply ConcordantDescent.euler_four_square_product A D q hA hD
  rw [← hgroup]
  exact h

/-- Every translate and positive dilation of the twelve-index pattern works. -/
theorem indexed_cubic_twelve_not_square (n d a h q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hh : 0 < h) :
    ((n+(a+0*h)*d)*(n+(a+49*h)*d)*(n+(a+62*h)*d))*
      ((n+(a+7*h)*d)*(n+(a+44*h)*d)*(n+(a+70*h)*d))*
      ((n+(a+14*h)*d)*(n+(a+40*h)*d)*(n+(a+77*h)*d))*
      ((n+(a+22*h)*d)*(n+(a+35*h)*d)*(n+(a+84*h)*d)) ≠ q^2 := by
  have H := cubic_twelve_not_square (n+a*d) (h*d) q (by positivity) (by positivity)
  convert H using 1
  ring

/-- Two mirror pairs cannot both have square products when their four terms
form a nonconstant positive AP.  This is useful for excluding an interior
common squareclass anchor. -/
theorem no_mirror_pair_squares (x d : ℕ) (hx : 0 < x) (hd : 0 < d)
    (houter : IsSquare (x*(x+6*d)))
    (hinner : IsSquare ((x+2*d)*(x+4*d))) : False := by
  obtain ⟨a,ha⟩ := houter.exists_sq
  obtain ⟨b,hb⟩ := hinner.exists_sq
  have hp : x*(x+2*d)*(x+4*d)*(x+6*d) = (a*b)^2 := by
    calc
      x*(x+2*d)*(x+4*d)*(x+6*d) = (x*(x+6*d))*((x+2*d)*(x+4*d)) := by ring
      _ = a^2*b^2 := by rw [ha,hb]
      _ = (a*b)^2 := by ring
  have H := ConcordantDescent.euler_four_square_product x (2*d) (a*b) hx (by positivity)
  apply H
  convert hp using 1
  ring


/-- The arithmetic shadow of the second valuation model's 2-adic failure:
no primitive natural AP can have coefficients `(1,2,1)` at indices
`1,2,79`.  This theorem is about natural solutions; the p-adic strengthening
is argued separately in the accompanying note. -/
theorem no_primitive_three_index_pattern (n d x y z : ℕ)
    (hcop : n.Coprime d) (h1 : n+d = x^2)
    (h2 : n+2*d = 2*y^2) (h79 : n+79*d = z^2) : False := by
  have hn : n%2=0 := by omega
  have hd : d%2=1 := by
    by_contra hh
    have hd0 : d%2=0 := by omega
    have htwo : 2 ∣ n.gcd d :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hn) (Nat.dvd_of_mod_eq_zero hd0)
    rw [hcop.gcd_eq_one] at htwo
    norm_num at htwo
  have hx : x%2=1 := by
    have ht : x^2%2=1 := by rw [← h1]; omega
    have hv : x%2=0 ∨ x%2=1 := by omega
    rcases hv with hv | hv
    · have he : x^2%2=0 := by simp [Nat.pow_mod, hv]
      omega
    · exact hv
  have hz : z%2=1 := by
    have ht : z^2%2=1 := by rw [← h79]; omega
    have hv : z%2=0 ∨ z%2=1 := by omega
    rcases hv with hv | hv
    · have he : z^2%2=0 := by simp [Nat.pow_mod, hv]
      omega
    · exact hv
  have ha : (n+d)%8=1 := by rw [h1]; exact ConcordantDescent.odd_square_mod_eight hx
  have hb : (n+79*d)%8=1 := by rw [h79]; exact ConcordantDescent.odd_square_mod_eight hz
  omega

/-- A nonsquare twelve-group remains nonsquare after multiplying by a
nonzero square complement. -/
theorem cubic_twelve_with_square_complement (n d b q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hb : b ≠ 0) (hsb : IsSquare b) :
    ((n*(n+49*d)*(n+62*d))*
      ((n+7*d)*(n+44*d)*(n+70*d))*
      ((n+14*d)*(n+40*d)*(n+77*d))*
      ((n+22*d)*(n+35*d)*(n+84*d)))*b ≠ q^2 := by
  intro h
  have ha : ¬ IsSquare ((n*(n+49*d)*(n+62*d))*
      ((n+7*d)*(n+44*d)*(n+70*d))*
      ((n+14*d)*(n+40*d)*(n+77*d))*
      ((n+22*d)*(n+35*d)*(n+84*d))) := by
    intro hs
    obtain ⟨r,hr⟩ := hs.exists_sq
    exact cubic_twelve_not_square n d r hn hd hr
  have hab : IsSquare (((n*(n+49*d)*(n+62*d))*
      ((n+7*d)*(n+44*d)*(n+70*d))*
      ((n+14*d)*(n+40*d)*(n+77*d))*
      ((n+22*d)*(n+35*d)*(n+84*d)))*b) := ⟨q, by simpa [pow_two] using h⟩
  exact Erdos672Grouping.nonsquare_mul_square hb ha hsb hab

#print axioms cubic_four_group_identity
#print axioms cubic_twelve_not_square
#print axioms indexed_cubic_twelve_not_square
#print axioms no_mirror_pair_squares
#print axioms no_primitive_three_index_pattern
#print axioms cubic_twelve_with_square_complement

end Erdos672LongGrouping
