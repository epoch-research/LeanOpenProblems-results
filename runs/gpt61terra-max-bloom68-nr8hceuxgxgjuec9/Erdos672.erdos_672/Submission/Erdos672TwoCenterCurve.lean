import Submission.Erdos672ClassRank

/-!
# Two-center grouped curves for Erdős 672

Four triples have equal index products and equal distance products from 620.
Their AP term-products have the pattern 0,7,9,16.  Consequently a primitive
square-product witness whose prime rows are all zero or centered at 0 or 620
would yield four rational squares in that pattern.  The final nonexistence
implication is *conditional* on `NoSevenNineSquares`, which is not assumed as
an axiom.  The accompanying report discusses a separate paper 2-descent.
This does not solve the unrestricted problem.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Finset
namespace Erdos672TwoCenterCurve

def idx : Fin 4 → Fin 3 → ℕ := ![![312,450,720], ![195,576,900],
  ![180,585,960], ![144,600,1170]]

def groupP (n d : ℕ) (g : Fin 4) : ℕ := ∏ j : Fin 3, (n+idx g j*d)

lemma idx_pos (g : Fin 4) (j : Fin 3) : 0 < idx g j := by
  fin_cases g <;> fin_cases j <;> norm_num [idx]
lemma idx_lt (g : Fin 4) (j : Fin 3) : idx g j < 1171 := by
  fin_cases g <;> fin_cases j <;> norm_num [idx]
lemma idx_ne_center (g : Fin 4) (j : Fin 3) : idx g j ≠ 620 := by
  fin_cases g <;> fin_cases j <;> norm_num [idx]

/-- Two independent global equal-product identities at the two centers. -/
theorem index_product (g : Fin 4) : (∏ j : Fin 3, idx g j) = 101088000 := by
  fin_cases g <;> norm_num [idx, Fin.prod_univ_succ]

theorem distance_product (g : Fin 4) :
    (∏ j : Fin 3, Nat.dist (idx g j) 620) = 5236000 := by
  fin_cases g <;> norm_num [idx, Fin.prod_univ_succ, Nat.dist]

lemma dist_pos (g : Fin 4) (j : Fin 3) : 0 < Nat.dist (idx g j) 620 :=
  Nat.dist_pos_of_ne (idx_ne_center g j)

/-- The actual term-products form the nonconstant 0,7,9,16 pattern. -/
theorem groupP_identities (n d : ℕ) :
    groupP n d 1 = groupP n d 0 + 7*(27*n*d*(n+620*d)) ∧
    groupP n d 2 = groupP n d 0 + 9*(27*n*d*(n+620*d)) ∧
    groupP n d 3 = groupP n d 0 + 16*(27*n*d*(n+620*d)) := by
  simp [groupP, Fin.prod_univ_succ, idx]
  constructor <;> [ring; constructor <;> ring]

lemma groupP_pos (n d : ℕ) (hn : 0 < n) (g : Fin 4) : 0 < groupP n d g := by
  apply Finset.prod_pos
  intro j _
  positivity

/-- Valuation of a finite nonzero product, cast to the exponent's residue ring. -/
theorem val_prod (p l : ℕ) (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (padicValNat p (∏ i ∈ s, f i) : ZMod l) =
      ∑ i ∈ s, (padicValNat p (f i) : ZMod l) := by
  letI : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (by simp)) (Finset.prod_ne_zero_iff.mpr (by
        intro i hi; exact hf i (by simp [hi]))), Nat.cast_add]
    rw [ih (by intro i hi; exact hf i (by simp [hi]))]

/-- A Fin-indexed form of the same product valuation identity. -/
theorem val_prod_fin (p l : ℕ) (hp : p.Prime) (f : Fin 3 → ℕ)
    (hf : ∀ i, f i ≠ 0) :
    (padicValNat p (∏ i, f i) : ZMod l) = ∑ i, (padicValNat p (f i) : ZMod l) := by
  letI : Fact p.Prime := ⟨hp⟩
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.prod_univ_zero,
    Fin.sum_univ_zero, mul_one, add_zero]
  change (padicValNat p (f 0*(f 1*f 2)) : ZMod l) =
    (padicValNat p (f 0) : ZMod l) + ((padicValNat p (f 1) : ZMod l) + (padicValNat p (f 2) : ZMod l))
  rw [padicValNat.mul (hf 0) (mul_ne_zero (hf 1) (hf 2)),
    padicValNat.mul (hf 1) (hf 2)]
  push_cast
  ring

/-- This hypothesis isolates the only missing elliptic input in the Lean chain. -/
def NoSevenNineSquares : Prop := ∀ a b c e : ℚ,
    9*(b^2-a^2) = 7*(c^2-a^2) →
    16*(b^2-a^2) = 7*(e^2-a^2) → b^2 = a^2

/-- Even without any valuation or AP hypothesis, equal squareclasses for the
four grouped products contradict a positive start and step, provided the
explicit elliptic-curve input above is supplied. -/
theorem no_equal_group_squareclasses_of_noSevenNine
    (H : NoSevenNineSquares) (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (h1 : ∃ x : ℚ, (groupP n d 1 : ℚ) = (groupP n d 0 : ℚ)*x^2)
    (h2 : ∃ x : ℚ, (groupP n d 2 : ℚ) = (groupP n d 0 : ℚ)*x^2)
    (h3 : ∃ x : ℚ, (groupP n d 3 : ℚ) = (groupP n d 0 : ℚ)*x^2) : False := by
  obtain ⟨b,hb⟩ := h1
  obtain ⟨c,hc⟩ := h2
  obtain ⟨e,he⟩ := h3
  have hQ : (0:ℚ) < groupP n d 0 := by exact_mod_cast groupP_pos n d hn 0
  have hstep : (0:ℚ) < (27:ℚ)*n*d*(n+620*d) := by positivity
  obtain ⟨i1,i2,i3⟩ := groupP_identities n d
  have j1 : (groupP n d 1 : ℚ) = (groupP n d 0 : ℚ) +
      7*((27:ℚ)*n*d*(n+620*d)) := by exact_mod_cast i1
  have j2 : (groupP n d 2 : ℚ) = (groupP n d 0 : ℚ) +
      9*((27:ℚ)*n*d*(n+620*d)) := by exact_mod_cast i2
  have j3 : (groupP n d 3 : ℚ) = (groupP n d 0 : ℚ) +
      16*((27:ℚ)*n*d*(n+620*d)) := by exact_mod_cast i3
  have hh1 : 9*(b^2-(1:ℚ)^2)=7*(c^2-(1:ℚ)^2) := by nlinarith [hb,hc,j1,j2]
  have hh2 : 16*(b^2-(1:ℚ)^2)=7*(e^2-(1:ℚ)^2) := by nlinarith [hb,he,j1,j3]
  have heq := H 1 b c e hh1 hh2
  nlinarith [hb,j1]

/-- On the selected positions, each small-prime row is either zero, or
is a distance row about 0, or is a distance row about 620. Different primes
are allowed to make different choices. -/
def TwoCenterSelectedRows (k n d l : ℕ) : Prop :=
  ∀ r : Nat.primesBelow k,
    (∀ g j, Erdos672PrimeRows.valuationRow r.val n d l (idx g j) = 0) ∨
    (∀ g j, Erdos672PrimeRows.valuationRow r.val n d l (idx g j) =
      (padicValNat r.val (idx g j) : ZMod l)) ∨
    (∀ g j, Erdos672PrimeRows.valuationRow r.val n d l (idx g j) =
      (padicValNat r.val (Nat.dist (idx g j) 620) : ZMod l))

lemma val_group_eq_model (p l n d : ℕ) (hp : p.Prime) (hn : 0<n)
    (g : Fin 4) (f : Fin 3 → ℕ) (hf : ∀ j, f j ≠ 0)
    (heq : ∀ j, (padicValNat p (n+idx g j*d) : ZMod l) = padicValNat p (f j)) :
    (padicValNat p (groupP n d g) : ZMod l) = padicValNat p (∏ j, f j) := by
  rw [groupP, val_prod_fin p l hp _ (by intro j; omega), val_prod_fin p l hp f hf]
  apply Finset.sum_congr rfl
  intro j _
  exact heq j

lemma val_group_zero (p l n d : ℕ) (hp : p.Prime) (hn : 0<n)
    (g : Fin 4) (heq : ∀ j, (padicValNat p (n+idx g j*d) : ZMod l) = 0) :
    (padicValNat p (groupP n d g) : ZMod l) = 0 := by
  rw [groupP, val_prod_fin p l hp _ (by intro j; omega)]
  apply Finset.sum_eq_zero
  intro j _
  exact heq j

/-- The full-product condition supplies the large-prime part. The finite
row pattern then makes all four actual triple products the same squareclass. -/
theorem group_valuations_equal {k n d q : ℕ} (hk : 1171 ≤ k) (hn : 0<n)
    (hc : n.Coprime d)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^2)
    (hrows : TwoCenterSelectedRows k n d 2) (g : Fin 4) :
    ∀ p, p.Prime → (padicValNat p (groupP n d g) : ZMod 2) =
      padicValNat p (groupP n d 0) := by
  intro p hprime
  by_cases hpk : p < k
  · let r : Nat.primesBelow k := ⟨p, Nat.mem_primesBelow.mpr ⟨hpk,hprime⟩⟩
    rcases hrows r with hz | h0 | h620
    · have hx : ∀ t : Fin 4, (padicValNat p (groupP n d t) : ZMod 2) = 0 := by
        intro t
        apply val_group_zero p 2 n d hprime hn t
        intro j
        simpa [Erdos672PrimeRows.valuationRow, r] using hz t j
      rw [hx g, hx 0]
    · have hx : ∀ t : Fin 4, (padicValNat p (groupP n d t) : ZMod 2) =
          padicValNat p 101088000 := by
        intro t
        have h := val_group_eq_model p 2 n d hprime hn t (fun j => idx t j)
          (fun j => (idx_pos t j).ne') (by
            intro j
            simpa [Erdos672PrimeRows.valuationRow, r] using h0 t j)
        simpa only [index_product] using h
      rw [hx g, hx 0]
    · have hx : ∀ t : Fin 4, (padicValNat p (groupP n d t) : ZMod 2) =
          padicValNat p 5236000 := by
        intro t
        have h := val_group_eq_model p 2 n d hprime hn t
          (fun j => Nat.dist (idx t j) 620) (fun j => (dist_pos t j).ne') (by
            intro j
            simpa [Erdos672PrimeRows.valuationRow, r] using h620 t j)
        simpa only [distance_product] using h
      rw [hx g, hx 0]
  · have hx : ∀ t : Fin 4, (padicValNat p (groupP n d t) : ZMod 2) = 0 := by
      intro t
      apply val_group_zero p 2 n d hprime hn t
      intro j
      have h := Erdos672PrimeRows.large_prime_row_eq_zero_of_power hn (by omega : 0<k)
        hc hprime (by omega) hp (idx t j) (lt_of_lt_of_le (idx_lt t j) hk)
      simpa [Erdos672PrimeRows.valuationRow] using h
    rw [hx g, hx 0]

/-- Conditional elliptic bridge: the selected two-center rows are impossible
for a primitive square product, once the stated no-four-square-configuration
is provided. No single common anchor is assumed. -/
theorem no_square_of_two_centers_and_curve
    (H : NoSevenNineSquares) {k n d q : ℕ}
    (hk : 1171 ≤ k) (hn : 0<n) (hd : 0<d) (hc : n.Coprime d)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^2)
    (hrows : TwoCenterSelectedRows k n d 2) : False := by
  have ratio (g : Fin 4) : ∃ x : ℚ, (groupP n d g : ℚ) =
      (groupP n d 0 : ℚ)*x^2 := by
    apply Erdos672Classes.rational_ratio_power_of_equal_valuations (by decide : 0<2)
      (groupP_pos n d hn g).ne' (groupP_pos n d hn 0).ne'
    exact group_valuations_equal hk hn hc hp hrows g
  exact no_equal_group_squareclasses_of_noSevenNine H n d hn hd (ratio 1) (ratio 2) (ratio 3)

/-- Every even exponent reduces to the same square-class obstruction. -/
theorem no_even_power_of_two_centers_and_curve
    (H : NoSevenNineSquares) {k n d q l : ℕ}
    (hk : 1171 ≤ k) (hn : 0<n) (hd : 0<d) (hc : n.Coprime d)
    (hl : 2 ∣ l) (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l)
    (hrows : TwoCenterSelectedRows k n d 2) : False := by
  obtain ⟨t,rfl⟩ := hl
  have hs : (∏ i ∈ Finset.range k, (n+i*d)) = (q^t)^2 := by
    simpa only [← pow_mul, Nat.mul_comm] using hp
  exact no_square_of_two_centers_and_curve H hk hn hd hc hs hrows

/-- A full zero-or-two-centered row model implies the selected-position
hypothesis used by the grouped-curve bridge. -/
theorem full_rows_imply_selected {k n d l : ℕ} (hk : 1171 ≤ k)
    (hrows : ∀ r : Nat.primesBelow k,
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i = 0) ∨
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i =
        Erdos672PrimeRows.distanceRow r.val k l 0 i) ∨
      (∀ i < k, Erdos672PrimeRows.valuationRow r.val n d l i =
        Erdos672PrimeRows.distanceRow r.val k l 620 i)) :
    TwoCenterSelectedRows k n d l := by
  intro r
  rcases hrows r with hz | h0 | h620
  · left
    intro g j
    exact hz _ (lt_of_lt_of_le (idx_lt g j) hk)
  · right; left
    intro g j
    have h := h0 _ (lt_of_lt_of_le (idx_lt g j) hk)
    simpa [Erdos672PrimeRows.distanceRow, (idx_pos g j).ne', Nat.dist_zero_right] using h
  · right; right
    intro g j
    have h := h620 _ (lt_of_lt_of_le (idx_lt g j) hk)
    simpa [Erdos672PrimeRows.distanceRow, idx_ne_center] using h

/-- The genus-one quartic arising from the 0,7,9,16 configuration. -/
def sevenNineQuartic (r : ℚ) : ℚ :=
  (r^2-8*r+9)*(49*r^2-56*r+9)

def quarticX (r z : ℚ) : ℚ :=
  ((18*(z+9)-576*r)/r^2+126)/4

def quarticY (r z : ℚ) : ℚ :=
  let X := (18*(z+9)-576*r)/r^2
  (2*(X^2-15876)*r+1152*X+145152)/288

/-- A direct algebraic map from the quartic to the 2-isogenous-descent
curve `y²=x(x+49)(x+81)`. It does not by itself classify rational points. -/
theorem quartic_to_elliptic (r z : ℚ) (hr : r ≠ 0)
    (hz : z^2 = sevenNineQuartic r) :
    (quarticY r z)^2 = (quarticX r z)*((quarticX r z)+49)*((quarticX r z)+81) := by
  have hid : 16*r^6*((quarticY r z)^2 -
      (quarticX r z)*((quarticX r z)+49)*((quarticX r z)+81)) =
      81*(-7*r^2-32*r+z+9)*(7*r^2-32*r+z+9)*(z^2-sevenNineQuartic r) := by
    dsimp [quarticY, quarticX, sevenNineQuartic]
    field_simp
    ring
  rw [hz, sub_self, mul_zero] at hid
  have hr6 : 16*r^6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hr)
  have he : (quarticY r z)^2 -
      (quarticX r z)*((quarticX r z)+49)*((quarticX r z)+81) = 0 :=
    (mul_eq_zero.mp hid).resolve_left hr6
  exact sub_eq_zero.mp he

/-- Exact mod-64 calculation for the four putative 3-divisible
squareclasses in the 2-descent. The inputs are both odd. -/
theorem odd_quartic_mod64 (u v : ZMod 64)
    (hu : u.val % 2 = 1) (hv : v.val % 2 = 1) :
    3*u^4+130*u^2*v^2+1323*v^4 = 48 ∧
    -21*u^4+130*u^2*v^2-189*v^4 = 48 ∧
    (-3*u^4+130*u^2*v^2-1323*v^4 = 20 ∨
      -3*u^4+130*u^2*v^2-1323*v^4 = 52) ∧
    (21*u^4+130*u^2*v^2+189*v^4 = 20 ∨
      21*u^4+130*u^2*v^2+189*v^4 = 52) := by
  have h : ∀ u v : ZMod 64, u.val % 2 = 1 → v.val % 2 = 1 →
      3*u^4+130*u^2*v^2+1323*v^4 = 48 ∧
      -21*u^4+130*u^2*v^2-189*v^4 = 48 ∧
      (-3*u^4+130*u^2*v^2-1323*v^4 = 20 ∨
        -3*u^4+130*u^2*v^2-1323*v^4 = 52) ∧
      (21*u^4+130*u^2*v^2+189*v^4 = 20 ∨
        21*u^4+130*u^2*v^2+189*v^4 = 52) := by decide
  exact h u v hu hv

theorem forbidden_square_residues64 (w : ZMod 64) :
    w^2 ≠ 20 ∧ w^2 ≠ 48 ∧ w^2 ≠ 52 := by
  have h : ∀ w : ZMod 64, w^2 ≠ 20 ∧ w^2 ≠ 48 ∧ w^2 ≠ 52 := by decide
  exact h w

/-- Mixed parity is already impossible modulo 16 for all four covers. -/
theorem mixed_quartic_mod16 (u v w : ZMod 16)
    (hmix : u.val % 2 ≠ v.val % 2) :
    w^2 ≠ 3*u^4+130*u^2*v^2+1323*v^4 ∧
    w^2 ≠ -3*u^4+130*u^2*v^2-1323*v^4 ∧
    w^2 ≠ 21*u^4+130*u^2*v^2+189*v^4 ∧
    w^2 ≠ -21*u^4+130*u^2*v^2-189*v^4 := by
  have h : ∀ u v w : ZMod 16, u.val % 2 ≠ v.val % 2 →
      w^2 ≠ 3*u^4+130*u^2*v^2+1323*v^4 ∧
      w^2 ≠ -3*u^4+130*u^2*v^2-1323*v^4 ∧
      w^2 ≠ 21*u^4+130*u^2*v^2+189*v^4 ∧
      w^2 ≠ -21*u^4+130*u^2*v^2-189*v^4 := by decide
  exact h u v w hmix

/-- Point counts at two good primes. The extra projective point at infinity
makes each group have eight points. -/
theorem elliptic_affine_count_five :
    ((Finset.univ.product Finset.univ).filter
      (fun xy : ZMod 5 × ZMod 5 => xy.2^2=xy.1*(xy.1+49)*(xy.1+81))).card = 7 := by
  decide

theorem elliptic_affine_count_eleven :
    ((Finset.univ.product Finset.univ).filter
      (fun xy : ZMod 11 × ZMod 11 => xy.2^2=xy.1*(xy.1+49)*(xy.1+81))).card = 7 := by
  decide

/-- Seven visible affine rational points on the descent curve. The point
at infinity is the eighth known rational point. -/
theorem elliptic_known_affine_points :
    ∀ p ∈ ({(0,0), (-49,0), (-81,0), (63,1008), (63,-1008),
      (-63,126), (-63,-126)} : Finset (ℚ × ℚ)),
      p.2^2 = p.1*(p.1+49)*(p.1+81) := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The local obstruction on the partner 2-isogenous curve is the
nonsquareness of 2 modulo 3. -/
theorem partner_mod_three (u v w : ZMod 3)
    (hprimitive : u ≠ 0 ∨ v ≠ 0) :
    w^2 ≠ 2*u^4-260*u^2*v^2+512*v^4 := by
  have h : ∀ u v w : ZMod 3, u ≠ 0 ∨ v ≠ 0 →
      w^2 ≠ 2*u^4-260*u^2*v^2+512*v^4 := by decide
  exact h u v w hprimitive

#print axioms quartic_to_elliptic
#print axioms elliptic_affine_count_five
#print axioms elliptic_affine_count_eleven
#print axioms elliptic_known_affine_points
#print axioms partner_mod_three
#print axioms odd_quartic_mod64
#print axioms mixed_quartic_mod16
#print axioms forbidden_square_residues64
#print axioms index_product
#print axioms distance_product
#print axioms groupP_identities
#print axioms val_prod_fin
#print axioms group_valuations_equal
#print axioms full_rows_imply_selected
#print axioms no_square_of_two_centers_and_curve
#print axioms no_even_power_of_two_centers_and_curve
end Erdos672TwoCenterCurve
