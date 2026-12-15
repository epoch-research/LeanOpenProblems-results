import Submission.Erdos672ZeroSum
import Submission.Erdos672CubicApplications
import Submission.Erdos672Grouping

/-!
# Sparse pair-product identities as valuation-row constraints

For the translated and dilated index pattern `0,3,5,9,10,12`, three
pair-products form a nonconstant positive AP, so its product is not a cube.
Adding indices 6 and 15 gives a fourth pair in that AP, and the eight-factor
product is not a square.  Therefore hypothetical full cube- and square-power
APs have nonzero small-prime row sums on the respective patterns.  This does
not force a zero-sum block to have either pattern, and does not settle the
full conjecture.
-/

set_option maxHeartbeats 0
open scoped BigOperators
namespace Erdos672SparseBlockRows

/-- The sparse six-index pattern, with translation and positive dilation. -/
def sixPattern (a h : ℕ) : Finset ℕ :=
  ({0,3,5,9,10,12} : Finset ℕ).image (fun i => a+i*h)

/-- The six selected terms are never a cube, even without primitivity. -/
theorem translated_sparse_six_not_cube (n d a h z : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hh : 0 < h) :
    (∏ i ∈ sixPattern a h, (n+i*d)) ≠ z^3 := by
  have hinj : Function.Injective (fun i : ℕ => a+i*h) := by
    intro x y heq
    exact Nat.mul_right_cancel hh (Nat.add_left_cancel heq)
  have hprod : (∏ i ∈ sixPattern a h, (n+i*d)) =
      (n+a*d)*((n+a*d)+3*(h*d))*((n+a*d)+5*(h*d))*
        ((n+a*d)+9*(h*d))*((n+a*d)+10*(h*d))*((n+a*d)+12*(h*d)) := by
    unfold sixPattern
    rw [Finset.prod_image hinj.injOn]
    simp [Finset.prod_insert] <;> ring
  intro heq
  have hf := Erdos672CubicApplications.sparse_six_nat_product_not_cube
    (n+a*d) (h*d) z (by positivity) (by positivity)
  exact hf (hprod.symm.trans heq)


/-- The same pattern is not any power whose exponent is a multiple of 3. -/
theorem translated_sparse_six_not_multiple_three (n d a h z l : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hh : 0 < h) (hl : 3 ∣ l) :
    (∏ i ∈ sixPattern a h, (n+i*d)) ≠ z^l := by
  obtain ⟨t,ht⟩ := hl
  intro heq
  have heq' : (∏ i ∈ sixPattern a h, (n+i*d)) = (z^t)^3 := by
    simpa only [ht, Nat.mul_comm 3 t, pow_mul] using heq
  exact translated_sparse_six_not_cube n d a h (z^t) hn hd hh heq'

/-- All indices lie inside the interval under the displayed endpoint bound. -/
theorem sixPattern_subset_range {a h k : ℕ} (ha : a+12*h < k) :
    sixPattern a h ⊆ Finset.range k := by
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨j,hj,rfl⟩
  have hjle : j ≤ 12 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  apply Finset.mem_range.mpr
  nlinarith

/-- Any hypothetical primitive cube-product AP forbids an all-zero small
prime row sum on every translated/dilated sparse six-index pattern. -/
theorem sparse_six_small_rows_nonzero {k n d q a h : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hh : 0 < h)
    (ha : a+12*h < k)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^3) :
    ¬ (∀ r ∈ Nat.primesBelow k,
      ∑ i ∈ sixPattern a h, (padicValNat r (n+i*d) : ZMod 3) = 0) := by
  intro hsum
  have hsub := sixPattern_subset_range ha
  obtain ⟨z,hz⟩ := Erdos672ZeroSum.subproduct_power_of_small_row_sums
    hn (by omega : 0 < k) hcop hprod (sixPattern a h) hsub hsum
  exact translated_sparse_six_not_cube n d a h z hn hd hh hz

#print axioms translated_sparse_six_not_cube
#print axioms sixPattern_subset_range
#print axioms sparse_six_small_rows_nonzero


/-- Generalization to every exponent divisible by 3, with row residues
computed modulo that exponent. -/
theorem sparse_six_small_rows_nonzero_multiple_three {k n d l q a h : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hh : 0 < h)
    (ha : a+12*h < k) (hl : 3 ∣ l)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^l) :
    ¬ (∀ r ∈ Nat.primesBelow k,
      ∑ i ∈ sixPattern a h, (padicValNat r (n+i*d) : ZMod l) = 0) := by
  intro hsum
  obtain ⟨z,hz⟩ := Erdos672ZeroSum.subproduct_power_of_small_row_sums
    hn (by omega : 0 < k) hcop hprod (sixPattern a h)
    (sixPattern_subset_range ha) hsum
  exact translated_sparse_six_not_multiple_three n d a h z l hn hd hh hl hz

#print axioms translated_sparse_six_not_multiple_three
#print axioms sparse_six_small_rows_nonzero_multiple_three


/-- A sparse eight-index pattern whose pairs form a four-term AP. -/
def eightPattern (a h : ℕ) : Finset ℕ :=
  ({0,3,5,6,9,10,12,15} : Finset ℕ).image (fun i => a+i*h)

/-- The grouped eight-factor product is not a square, with arbitrary
translation/dilation and without a primitivity hypothesis. -/
theorem translated_sparse_eight_not_square (n d a h z : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hh : 0 < h) :
    (∏ i ∈ eightPattern a h, (n+i*d)) ≠ z^2 := by
  have hinj : Function.Injective (fun i : ℕ => a+i*h) := by
    intro x y heq
    exact Nat.mul_right_cancel hh (Nat.add_left_cancel heq)
  have hprod : (∏ i ∈ eightPattern a h, (n+i*d)) =
      ((n+a*d)*((n+a*d)+9*(h*d)))*
      (((n+a*d)+3*(h*d))*((n+a*d)+10*(h*d)))*
      (((n+a*d)+5*(h*d))*((n+a*d)+12*(h*d)))*
      (((n+a*d)+6*(h*d))*((n+a*d)+15*(h*d))) := by
    unfold eightPattern
    rw [Finset.prod_image hinj.injOn]
    simp [Finset.prod_insert] <;> ring
  intro heq
  have hf := Erdos672Grouping.grouped_eight_not_square
    (n+a*d) (h*d) z (by positivity) (by positivity)
  exact hf (hprod.symm.trans heq)

/-- Consequently the pattern is not any even power. -/
theorem translated_sparse_eight_not_even_power (n d a h z l : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hh : 0 < h) (hl : 2 ∣ l) :
    (∏ i ∈ eightPattern a h, (n+i*d)) ≠ z^l := by
  obtain ⟨t,ht⟩ := hl
  intro heq
  have heq' : (∏ i ∈ eightPattern a h, (n+i*d)) = (z^t)^2 := by
    simpa only [ht, Nat.mul_comm 2 t, pow_mul] using heq
  exact translated_sparse_eight_not_square n d a h (z^t) hn hd hh heq'

theorem eightPattern_subset_range {a h k : ℕ} (ha : a+15*h < k) :
    eightPattern a h ⊆ Finset.range k := by
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨j,hj,rfl⟩
  have hjle : j ≤ 15 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  apply Finset.mem_range.mpr
  nlinarith

/-- In a hypothetical primitive even-power AP product, no such eight-index
pattern has zero small-prime valuation sum. -/
theorem sparse_eight_small_rows_nonzero_even {k n d l q a h : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hh : 0 < h)
    (ha : a+15*h < k) (hl : 2 ∣ l)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^l) :
    ¬ (∀ r ∈ Nat.primesBelow k,
      ∑ i ∈ eightPattern a h, (padicValNat r (n+i*d) : ZMod l) = 0) := by
  intro hsum
  obtain ⟨z,hz⟩ := Erdos672ZeroSum.subproduct_power_of_small_row_sums
    hn (by omega : 0 < k) hcop hprod (eightPattern a h)
    (eightPattern_subset_range ha) hsum
  exact translated_sparse_eight_not_even_power n d a h z l hn hd hh hl hz

/-- A second sparse eight-index pattern. -/
def eightPatternSecond (a h : ℕ) : Finset ℕ :=
  ({0,5,8,9,11,12,15,20} : Finset ℕ).image (fun i => a+i*h)

/-- The four displayed pair-products form an AP with common difference
`6*x*d + 60*d^2`; hence their product is not a square. -/
theorem grouped_eight_second_not_square (x d z : ℕ)
    (hx : 0 < x) (hd : 0 < d) :
    (x*(x+11*d))*((x+5*d)*(x+12*d))*
      ((x+8*d)*(x+15*d))*((x+9*d)*(x+20*d)) ≠ z^2 := by
  let A := x*(x+11*d)
  let D := 6*x*d+60*d^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hgroup :
      (x*(x+11*d))*((x+5*d)*(x+12*d))*
        ((x+8*d)*(x+15*d))*((x+9*d)*(x+20*d)) =
      A*(A+D)*(A+2*D)*(A+3*D) := by
    dsimp [A,D]
    ring
  intro h
  apply ConcordantDescent.euler_four_square_product A D z hA hD
  rw [← hgroup]
  exact h

/-- The second eight-index obstruction, under arbitrary positive index
translation and dilation, with no primitivity assumption. -/
theorem translated_second_sparse_eight_not_square (n d a h z : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hh : 0 < h) :
    (∏ i ∈ eightPatternSecond a h, (n+i*d)) ≠ z^2 := by
  have hinj : Function.Injective (fun i : ℕ => a+i*h) := by
    intro x y heq
    exact Nat.mul_right_cancel hh (Nat.add_left_cancel heq)
  have hprod : (∏ i ∈ eightPatternSecond a h, (n+i*d)) =
      ((n+a*d)*((n+a*d)+11*(h*d)))*
      (((n+a*d)+5*(h*d))*((n+a*d)+12*(h*d)))*
      (((n+a*d)+8*(h*d))*((n+a*d)+15*(h*d)))*
      (((n+a*d)+9*(h*d))*((n+a*d)+20*(h*d))) := by
    unfold eightPatternSecond
    rw [Finset.prod_image hinj.injOn]
    simp [Finset.prod_insert] <;> ring
  intro heq
  have hf := grouped_eight_second_not_square (n+a*d) (h*d) z
    (by positivity) (by positivity)
  exact hf (hprod.symm.trans heq)

theorem eightPatternSecond_subset_range {a h k : ℕ} (ha : a+20*h < k) :
    eightPatternSecond a h ⊆ Finset.range k := by
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨j,hj,rfl⟩
  have hjle : j ≤ 20 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  apply Finset.mem_range.mpr
  nlinarith

/-- A hypothetical square-product witness has a nonzero sum of its small
valuation rows on every translated/dilated second sparse pattern. -/
theorem second_sparse_eight_small_rows_nonzero {k n d q a h : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hh : 0 < h)
    (ha : a+20*h < k)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^2) :
    ¬ (∀ r ∈ Nat.primesBelow k,
      ∑ i ∈ eightPatternSecond a h, (padicValNat r (n+i*d) : ZMod 2) = 0) := by
  intro hsum
  obtain ⟨z,hz⟩ := Erdos672ZeroSum.subproduct_power_of_small_row_sums
    hn (by omega : 0 < k) hcop hprod (eightPatternSecond a h)
    (eightPatternSecond_subset_range ha) hsum
  exact translated_second_sparse_eight_not_square n d a h z hn hd hh hz

#print axioms translated_sparse_eight_not_square
#print axioms translated_sparse_eight_not_even_power
#print axioms eightPattern_subset_range
#print axioms sparse_eight_small_rows_nonzero_even
#print axioms grouped_eight_second_not_square
#print axioms translated_second_sparse_eight_not_square
#print axioms eightPatternSecond_subset_range
#print axioms second_sparse_eight_small_rows_nonzero

end Erdos672SparseBlockRows
