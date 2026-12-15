import Submission.Erdos672CubicDescent
import Mathlib

/-!
# Algebraic obstructions to exponent-changing reductions for Erdős 672

This file does not prove the unrestricted conjecture and does not import its
specification.  It establishes two independent pieces: a general norm lemma
for roots of coprime degree, and stability of a three-powers rigidity statement
under rational-function extension.  In particular the existing, unconditional
rational-cubes descent yields a two-variable rational-function rigidity theorem.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Polynomial

namespace Erdos672ReductionObstruction

/-- The homogeneous three-powers rigidity statement for a field.  The second
alternative is needed for signed solutions, even for cubes. -/
def APRigid (K : Type*) [Field K] (e : ℕ) : Prop :=
  ∀ a b c : K, a^e + c^e = 2*b^e →
    (a=b ∧ b=c) ∨ (b=0 ∧ a= -c)

/-- An identity which is rigid over an infinite field is rigid over its
polynomial ring.  This is a specialization argument, not a characteristic-zero
or degree argument. -/
theorem polynomial_rigid {K : Type*} [Field K] [Infinite K]
    (e : ℕ) (hK : APRigid K e)
    (a b c : K[X]) (h : a^e + c^e = 2*b^e) :
    (a=b ∧ b=c) ∨ (b=0 ∧ a= -c) := by
  have heval (x : K) : (a.eval x)^e + (c.eval x)^e = 2*(b.eval x)^e := by
    have hh := congrArg (Polynomial.eval x) h
    simpa using hh
  have hzero : b*(a-b)=0 := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_zero]
    rcases hK (a.eval x) (b.eval x) (c.eval x) (heval x) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁, sub_self, mul_zero]
    · rw [h₁, zero_mul]
  rcases mul_eq_zero.mp hzero with hb | hab
  · right
    refine ⟨hb, ?_⟩
    apply Polynomial.funext
    intro x
    have hz : b.eval x = 0 := by rw [hb]; simp
    rcases hK (a.eval x) (b.eval x) (c.eval x) (heval x) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have hc : c.eval x = 0 := by rw [← h₂, hz]
      simp [h₁, hz, hc]
    · simpa using h₂
  · left
    have hab' : a=b := sub_eq_zero.mp hab
    refine ⟨hab', ?_⟩
    apply Polynomial.funext
    intro x
    have hae : a.eval x = b.eval x := by rw [hab']
    rcases hK (a.eval x) (b.eval x) (c.eval x) (heval x) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact h₂
    · have hc : c.eval x = 0 := by
        rw [hae, h₁] at h₂
        simpa using h₂.symm
      simp [h₁, hc]

/-- The same rigidity is preserved on adjoining one independent rational
variable.  Homogeneity allows us to clear one common denominator. -/
theorem ratfunc_rigid {K : Type*} [Field K] [Infinite K]
    (e : ℕ) (hK : APRigid K e) : APRigid (RatFunc K) e := by
  intro a b c h
  let A : K[X] := a.num*b.denom*c.denom
  let B : K[X] := b.num*a.denom*c.denom
  let C : K[X] := c.num*a.denom*b.denom
  let D : K[X] := a.denom*b.denom*c.denom
  let F := algebraMap K[X] (RatFunc K)
  have hDpoly : D ≠ 0 := by
    dsimp [D]
    exact mul_ne_zero (mul_ne_zero (RatFunc.denom_ne_zero _) (RatFunc.denom_ne_zero _))
      (RatFunc.denom_ne_zero _)
  have hD : F D ≠ 0 := RatFunc.algebraMap_ne_zero hDpoly
  have hnum (z : RatFunc K) : F z.num = z*F z.denom := by
    have hz : F z.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero z)
    calc
      F z.num = (F z.num / F z.denom) * F z.denom := by field_simp
      _ = z*F z.denom := by rw [RatFunc.num_div_denom]
  have hA : F A = a*F D := by
    dsimp [A,D]
    simp only [map_mul, hnum]
    ring
  have hB : F B = b*F D := by
    dsimp [B,D]
    simp only [map_mul, hnum]
    ring
  have hC : F C = c*F D := by
    dsimp [C,D]
    simp only [map_mul, hnum]
    ring
  have hp : A^e+C^e=2*B^e := by
    apply RatFunc.algebraMap_injective K
    change F (A^e+C^e) = F (2*B^e)
    simp only [map_add, map_pow, map_mul, map_ofNat, hA, hB, hC]
    simp only [mul_pow]
    linear_combination h * (F D)^e
  rcases polynomial_rigid e hK A B C hp with ⟨hAB,hBC⟩ | ⟨hB0,hAC⟩
  · left
    constructor
    · apply mul_right_cancel₀ hD
      rw [← hA, ← hB, hAB]
    · apply mul_right_cancel₀ hD
      rw [← hB, ← hC, hBC]
  · right
    constructor
    · apply mul_right_cancel₀ hD
      simpa [hB0] using hB.symm
    · apply mul_right_cancel₀ hD
      calc
        a*F D = F A := hA.symm
        _ = F (-C) := by rw [hAC]
        _ = (-c)*F D := by simp [hC]

/-- Rigidity for rational cubes, from the independently formalized descent. -/
theorem rational_cube_rigid : APRigid ℚ 3 := by
  intro a b c h
  exact Erdos672CubicDescent.rational_cubes_in_arithmetic_progression a b c h

/-- No nondegenerate universal rational-function three-cubes identity can
exist on a rational surface with two independent parameters. -/
theorem two_variable_cube_rigid : APRigid (RatFunc (RatFunc ℚ)) 3 :=
  ratfunc_rigid 3 (ratfunc_rigid 3 rational_cube_rigid)

/-- Bézout extraction: if `a^n` is an `m`th power and `m,n` are coprime,
then `a` itself is an `m`th power in a field. -/
theorem power_of_coprime_power {K : Type*} [Field K] (m n : ℕ)
    (hm : 0 < m) (hcop : m.Coprime n) (a b : K) (h : b^m=a^n) :
    ∃ c : K, c^m=a := by
  by_cases ha : a=0
  · subst a
    exact ⟨0, by simp [hm.ne']⟩
  let u : ℤ := Nat.gcdB m n
  let v : ℤ := Nat.gcdA m n
  have hbez : (n : ℤ)*u + (m : ℤ)*v = 1 := by
    have hh := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at hh
    dsimp [u,v]
    omega
  have hz : b^(m : ℤ)=a^(n : ℤ) := by simpa using h
  refine ⟨b^u*a^v, ?_⟩
  calc
    (b^u*a^v)^m = (b^u*a^v)^(m : ℤ) := by rw [zpow_natCast]
    _ = (b^u)^(m : ℤ) * (a^v)^(m : ℤ) := mul_zpow _ _ _
    _ = (b^(m : ℤ))^u * (a^(m : ℤ))^v := by
      simp only [← zpow_mul]
      rw [mul_comm u (m : ℤ), mul_comm v (m : ℤ)]
    _ = (a^(n : ℤ))^u * (a^(m : ℤ))^v := by rw [hz]
    _ = a^((n : ℤ)*u + (m : ℤ)*v) := by rw [zpow_add₀ ha, zpow_mul, zpow_mul]
    _ = a := by rw [hbez, zpow_one]

/-- A finite extension of degree coprime to `m` cannot create an `m`th
root of a base-field element that was not already an `m`th power. -/
theorem no_new_coprime_degree_powers {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (m : ℕ) (hm : 0 < m)
    (hcop : m.Coprime (Module.finrank K L)) (a : K) (z : L)
    (h : z^m = algebraMap K L a) : ∃ b : K, b^m=a := by
  have hn : (Algebra.norm K z)^m = a^(Module.finrank K L) := by
    have hh := congrArg (Algebra.norm K) h
    simpa only [map_pow, Algebra.norm_algebraMap] using hh
  exact power_of_coprime_power m _ hm hcop a (Algebra.norm K z) hn

/-- A homogeneous arithmetic-progression product over a field. -/
def apProduct {K : Type*} [Field K] (k : ℕ) (n d : K) : K :=
  ∏ i ∈ Finset.range k, (n + (i : K)*d)

/-- Factoring out the common step from each term. -/
theorem apProduct_scaled {K : Type*} [Field K] (k : ℕ) (t d : K) :
    apProduct k (t*d) d = d^k * apProduct k t 1 := by
  unfold apProduct
  calc
    (∏ i ∈ Finset.range k, (t*d + (i : K)*d)) =
        ∏ i ∈ Finset.range k, d*(t+(i : K)) := by
          apply Finset.prod_congr rfl
          intro i hi
          ring
    _ = d^k * (∏ i ∈ Finset.range k, (t+(i : K)*1)) := by
      simp [Finset.prod_mul_distrib]

/-- The explicit weighted rational parameterization when `k*a+1 = l*b`.
No coprimality or integrality of the resulting progression is asserted. -/
theorem weighted_parametrization {K : Type*} [Field K]
    (k l a b : ℕ) (hbez : k*a+1=l*b) (t s : K) :
    let f := apProduct k t 1
    let d := s^l*f^a
    let q := s^k*f^b
    apProduct k (t*d) d = q^l := by
  dsimp only
  rw [apProduct_scaled]
  have hexp : a*k+1=b*l := by simpa [Nat.mul_comm] using hbez
  calc
    (s^l * (apProduct k t 1)^a)^k * apProduct k t 1 =
        s^(l*k) * (apProduct k t 1)^(a*k+1) := by
          simp only [mul_pow, pow_mul, pow_succ]
          ring
    _ = s^(k*l) * (apProduct k t 1)^(b*l) := by rw [Nat.mul_comm l k, hexp]
    _ = (s^k * (apProduct k t 1)^b)^l := by rw [mul_pow, pow_mul, pow_mul]

/-- General rational inverse on the nonzero locus. -/
theorem weighted_inverse {K : Type*} [Field K]
    (k l a b : ℕ) (hbez : k*a+1=l*b) (n d q : K)
    (hd : d ≠ 0) (hq : q ≠ 0)
    (h : apProduct k n d = q^l) :
    let t := n/d
    let s := d^b/q^a
    let f := apProduct k t 1
    d = s^l*f^a ∧ q = s^k*f^b ∧ n=t*d := by
  dsimp only
  let f := apProduct k (n/d) 1
  have hprod : d^k*f=q^l := by
    have hh := apProduct_scaled k (n/d) d
    have hn : n/d*d=n := by field_simp
    rw [hn,h] at hh
    exact hh.symm
  have hqa : (q^a)^l=(d^k*f)^a := by
    calc
      (q^a)^l = (q^l)^a := by rw [←pow_mul, ←pow_mul, Nat.mul_comm a l]
      _ = (d^k*f)^a := by rw [hprod]
  have hdb : (d^b)^l = (d^k)^a * d := by
    rw [←pow_mul, ←pow_mul, Nat.mul_comm b l, ←hbez, pow_succ]
  have hqb : (q^l)^b = (q^a)^k * q := by
    rw [←pow_mul, ←pow_mul, ←hbez, Nat.mul_comm a k, pow_succ]
  have hden1 : (q^a)^l ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq)
  have hden2 : (q^a)^k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq)
  constructor
  · change d = (d^b/q^a)^l*f^a
    calc
      d = d*((q^a)^l)/((q^a)^l) := (mul_div_cancel_right₀ _ hden1).symm
      _ = (d^b)^l*f^a/((q^a)^l) := by
        congr 1
        rw [hqa, mul_pow, hdb]
        ring
      _ = (d^b/q^a)^l*f^a := by rw [div_pow]; ring
  constructor
  · change q = (d^b/q^a)^k*f^b
    have hnumerator : (d^b)^k*f^b = (q^a)^k*q := by
      calc
        (d^b)^k*f^b = (d^k)^b*f^b := by rw [←pow_mul, ←pow_mul, Nat.mul_comm b k]
        _ = (d^k*f)^b := by rw [mul_pow]
        _ = (q^l)^b := by rw [hprod]
        _ = (q^a)^k*q := hqb
    calc
      q = ((q^a)^k*q)/((q^a)^k) := by field_simp
      _ = ((d^b)^k*f^b)/((q^a)^k) := by rw [hnumerator]
      _ = (d^b/q^a)^k*f^b := by rw [div_pow]; ring
  · field_simp

/-- The inverse coordinate recovers the free parameter on the nonzero open. -/
theorem weighted_recover {K : Type*} [Field K]
    (k l a b : ℕ) (hbez : k*a+1=l*b) (s f : K)
    (hs : s ≠ 0) (hf : f ≠ 0) :
    (s^l*f^a)^b / (s^k*f^b)^a = s := by
  have hden : (s^k*f^b)^a ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hf))
  apply (div_eq_iff hden).mpr
  calc
    (s^l*f^a)^b = s^(l*b)*f^(a*b) := by rw [mul_pow, ←pow_mul, ←pow_mul]
    _ = (s*s^(k*a))*f^(b*a) := by rw [←hbez, pow_succ, Nat.mul_comm a b]; ring
    _ = s*(s^k*f^b)^a := by rw [mul_pow, ←pow_mul, ←pow_mul]; ring

/-- A nonnegative weighted Bézout relation exists for coprime degrees. -/
theorem exists_weighted_bezout {k l : ℕ} (hl : 0 < l) (hcop : k.Coprime l) :
    ∃ a b : ℕ, k*a+1=l*b := by
  letI : NeZero l := ⟨hl.ne'⟩
  let x : ZMod l := -((k : ZMod l)⁻¹)
  let a := x.val
  have hc : (a : ZMod l) = x := ZMod.natCast_zmod_val x
  have hz : ((k*a+1 : ℕ) : ZMod l) = 0 := by
    rw [Nat.cast_add, Nat.cast_mul, hc]
    dsimp [x]
    rw [mul_neg, ZMod.coe_mul_inv_eq_one k hcop]
    simp
  have hdvd : l ∣ k*a+1 := (ZMod.natCast_eq_zero_iff _ l).mp hz
  obtain ⟨b,hb⟩ := hdvd
  exact ⟨a,b,hb⟩

/-- The specific fifth-power model has a rational inverse: on the nonzero
locus `F_4(n,d)=q^5`, write `t=n/d` and `s=d/q`. -/
theorem four_fifth_inverse {K : Type*} [Field K] (n d q : K)
    (hd : d ≠ 0) (hq : q ≠ 0)
    (h : apProduct 4 n d = q^5) :
    let t := n/d
    let s := d/q
    let f := apProduct 4 t 1
    d = s^5*f ∧ q = s^4*f ∧ n=t*d := by
  dsimp only
  have hprod : d^4 * apProduct 4 (n/d) 1 = q^5 := by
    have hp := apProduct_scaled 4 (n/d) d
    have hid : n/d*d=n := by field_simp
    rw [hid,h] at hp
    exact hp.symm
  constructor
  · field_simp
    exact hprod.symm
  constructor
  · field_simp
    exact hprod.symm
  · field_simp

/-- Explicit birational-chart identities used for the three target elliptic
curves.  These are algebraic identities; the geometric no-map argument is
recorded separately in the accompanying report. -/
theorem square_four_target (t z : ℚ) (ht : t ≠ 0)
    (h : z^2=t*(t+1)*(t+2)*(t+3)) :
    (6*z/t^2)^2 = (6/t+2)*(6/t+3)*(6/t+6) := by
  field_simp
  nlinarith [h]

theorem cube_three_product_target (t u : ℚ) (ht : t+1 ≠ 0)
    (h : u^3=t*(t+1)*(t+2)) :
    (1/(t+1))^2 = (-u/(t+1))^3+1 := by
  field_simp
  nlinarith [h]

theorem three_cubes_target (a b c : ℚ) (hd : a+c ≠ 0)
    (h : a^3+c^3=2*b^3) :
    (9*(a-c)/(a+c))^2 = (6*b/(a+c))^3-27 := by
  field_simp
  nlinarith [h]

/-- Exact affine point enumeration plus the point at infinity.  Identifying
these counts with elliptic-curve reduction groups is a standard geometric
step outside the formalized statements below. -/
def e4Count (p : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun (P : ZMod p × ZMod p) => P.2^2 = P.1*(P.1+1)*(P.1+4))).card + 1

def eCubeCount (p : ℕ) [NeZero p] (c : ℤ) : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun (P : ZMod p × ZMod p) => P.2^2 = P.1^3+c)).card + 1

theorem e4_7 : e4Count 7 = 8 := by decide
theorem e1_7 : eCubeCount 7 1 = 12 := by decide
theorem em27_7 : eCubeCount 7 (-27) = 12 := by decide
theorem e4_11 : e4Count 11 = 8 := by decide
theorem e1_11 : eCubeCount 11 1 = 12 := by decide
theorem em27_11 : eCubeCount 11 (-27) = 12 := by decide

/-- The integer trace obstruction in the maximal-curve argument. -/
theorem no_integer_square_fourteen (a : ℤ) : a^2 ≠ 14 := by
  intro h
  have hlo : -4 < a := by nlinarith [sq_nonneg (a+4)]
  have hhi : a < 4 := by nlinarith [sq_nonneg (a-4)]
  interval_cases a <;> norm_num at h

theorem no_elliptic_maximal_fourth_trace (a : ℤ) :
    a^4-28*a^2+98 ≠ -98 := by
  intro h
  have hs : (a^2-14)^2 = 0 := by nlinarith [h]
  have ha : a^2-14=0 := by nlinarith [hs, sq_nonneg (a^2-14-1), sq_nonneg (a^2-14+1)]
  apply no_integer_square_fourteen a
  omega

#print axioms no_integer_square_fourteen
#print axioms no_elliptic_maximal_fourth_trace
#print axioms square_four_target
#print axioms cube_three_product_target
#print axioms three_cubes_target
#print axioms e4_7
#print axioms e1_7
#print axioms em27_7
#print axioms e4_11
#print axioms e1_11
#print axioms em27_11
#print axioms weighted_parametrization
#print axioms weighted_inverse
#print axioms weighted_recover
#print axioms exists_weighted_bezout
#print axioms four_fifth_inverse
#print axioms polynomial_rigid
#print axioms ratfunc_rigid
#print axioms two_variable_cube_rigid
#print axioms power_of_coprime_power
#print axioms no_new_coprime_degree_powers

end Erdos672ReductionObstruction
