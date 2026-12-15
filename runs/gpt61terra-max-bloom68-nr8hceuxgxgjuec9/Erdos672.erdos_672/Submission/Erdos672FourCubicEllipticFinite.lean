import Mathlib
/-!
# Finite arithmetic for the cubic-field elliptic quotient

The coefficients are the reductions of `y²=x³+9x²+32x+256/9` at 5 and 7.
This file checks the finite affine counts, group laws, and the denominator-cleared
coordinates of the image of the signed sextic point `(u,v)=(1,5)`.
It does not formalize global reduction maps, a global non-torsion result,
a Mordell--Weil rank bound, or the missing length-four theorem.
-/
namespace Erdos672FourCubicEllipticFinite
open WeierstrassCurve WeierstrassCurve.Affine

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

noncomputable def E5 : Affine (ZMod 5) := ⟨0,4,0,2,4⟩
noncomputable def E7 : Affine (ZMod 7) := ⟨0,2,0,4,2⟩

def affineSet5 : Finset (ZMod 5 × ZMod 5) := Finset.univ.filter
  (fun t => t.2^2=t.1^3+4*t.1^2+2*t.1+4)
def affineSet7 : Finset (ZMod 7 × ZMod 7) := Finset.univ.filter
  (fun t => t.2^2=t.1^3+2*t.1^2+4*t.1+2)
theorem affine_count5 : affineSet5.card=5 := by unfold affineSet5; decide
theorem affine_count7 : affineSet7.card=8 := by unfold affineSet7; decide

theorem hP5 : E5.Nonsingular 4 0 := by
  rw [nonsingular_iff,equation_iff]
  norm_num [E5]; decide
theorem hP7 : E7.Nonsingular 1 3 := by
  rw [nonsingular_iff,equation_iff]
  norm_num [E7]; decide
theorem hQ7 : E7.Nonsingular 5 6 := by
  rw [nonsingular_iff,equation_iff]
  norm_num [E7]; decide
theorem hR7 : E7.Nonsingular 0 3 := by
  rw [nonsingular_iff,equation_iff]
  norm_num [E7]; decide

noncomputable def P5 : E5.Point := .some 4 0 hP5
noncomputable def P7 : E7.Point := .some 1 3 hP7
noncomputable def Q7 : E7.Point := .some 5 6 hQ7
noncomputable def R7 : E7.Point := .some 0 3 hR7


theorem p5_double : P5+P5=0 := by
  apply Point.add_self_of_Y_eq
  norm_num [E5,negY]
theorem p5_nonzero : P5≠0 := Point.some_ne_zero _

private lemma inv6 : ((6:ZMod 7)⁻¹)=6 :=
  inv_eq_of_mul_eq_one_left (by decide)
private lemma inv4 : ((4:ZMod 7)⁻¹)=2 :=
  inv_eq_of_mul_eq_one_left (by decide)
private lemma p7hy : (3:ZMod 7) ≠ E7.negY 1 3 := by
  change (3:ZMod 7) ≠ -3
  decide
private lemma r7hy : (3:ZMod 7) ≠ E7.negY 0 3 := by
  change (3:ZMod 7) ≠ -3
  decide
private lemma p7slope : E7.slope 1 1 3 3=3 := by
  rw [slope_of_Y_ne rfl p7hy]
  norm_num [E7,negY,div_eq_mul_inv,inv6]; decide
private lemma q7p7slope : E7.slope 5 1 6 3=6 := by
  rw [slope_of_X_ne (by decide : (5:ZMod 7) ≠ 1)]
  norm_num [div_eq_mul_inv,inv4]
private lemma r7slope : E7.slope 0 0 3 3=3 := by
  rw [slope_of_Y_ne rfl r7hy]
  norm_num [E7,negY,div_eq_mul_inv,inv6]; decide

theorem p7_double : P7+P7=Q7 := by
  unfold P7 Q7
  rw [Point.add_self_of_Y_ne p7hy]
  simp only [p7slope]
  congr 1
theorem p7_triple : Q7+P7=R7 := by
  unfold Q7 P7 R7
  rw [Point.add_of_X_ne (by decide : (5:ZMod 7) ≠ 1)]
  simp only [q7p7slope]
  congr 1
theorem r7_double : R7+R7= -R7 := by
  unfold R7
  rw [Point.add_self_of_Y_ne r7hy, Point.neg_some]
  simp only [r7slope]
  congr 1
theorem r7_nonzero : R7≠0 := Point.some_ne_zero _

theorem p7_three : 3 • P7=R7 := by
  calc
    3 • P7=(P7+P7)+P7 := by simp [three_nsmul,add_assoc]
    _=R7 := by rw [p7_double,p7_triple]
theorem r7_three : 3 • R7=0 := by
  calc
    3 • R7=(R7+R7)+R7 := by simp [three_nsmul,add_assoc]
    _=0 := by rw [r7_double]; exact neg_add_cancel R7

theorem p7_order_nine : addOrderOf P7=9 := by
  have hnot : ¬3^1 • P7=0 := by simpa [p7_three] using r7_nonzero
  have hfin : 3^(1+1) • P7=0 := by
    calc
      3^(1+1) • P7=(3*3) • P7 := by norm_num
      _=3 • (3 • P7) := mul_nsmul P7 3 3
      _=0 := by rw [p7_three,r7_three]
  simpa using (addOrderOf_eq_prime_pow (p:=3) (n:=1) hnot hfin)

theorem p5_order_two : addOrderOf P5=2 := by
  have hnot : ¬2^0 • P5=0 := by simpa using p5_nonzero
  have hfin : 2^(0+1) • P5=0 := by simpa [two_nsmul] using p5_double
  simpa using (addOrderOf_eq_prime_pow (p:=2) (n:=0) hnot hfin)

/-- Denominator-cleared quotient-map coordinates at the degree-one prime
above 5 with `∛6 ≡ 1`, hence `α = ∛6/3 ≡ 2`. -/
theorem signed_image5_cleared :
    (9:ZMod 5)*2^3=2 ∧ (1:ZMod 5)+2 ≠ 0 ∧
    3*(4:ZMod 5)*(1+2)^2= -16*2 ∧
    27*(0:ZMod 5)*(1+2)^3= -80 := by decide

/-- Denominator-cleared quotient-map coordinates at the degree-one prime
above 7 with `∛6 ≡ 3`, hence `α = ∛6/3 ≡ 1`. -/
theorem signed_image7_cleared :
    (9:ZMod 7)*1^3=2 ∧ (1:ZMod 7)+1 ≠ 0 ∧
    3*(1:ZMod 7)*(1+1)^2= -16*1 ∧
    27*(3:ZMod 7)*(1+1)^3= -80 := by decide

#print axioms signed_image5_cleared
#print axioms signed_image7_cleared
#print axioms affine_count5
#print axioms affine_count7
#print axioms p5_order_two
#print axioms p7_order_nine

end Erdos672FourCubicEllipticFinite
