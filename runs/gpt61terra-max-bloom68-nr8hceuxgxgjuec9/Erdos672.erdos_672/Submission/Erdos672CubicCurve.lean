import Submission.Erdos672LocallyCubic
import Submission.Erdos672CubicHensel
import Submission.Erdos672LocalCurve
import Mathlib.Tactic

/-!
# Explicit finite-local cubic near-point with an obstruction at 227

For the primitive positive `cubicN,cubicD` and length 111, the product is a
cube in ℤ_p at every prime p ≤ 200.  Since 111=3*37, this proves a point
above t=cubicN/cubicD on y³=∏(t+i) at each such p.  We prove a real point
and then prove there is no point above this particular t over ℚ_227 (and
hence none over ℚ).  This does not assert anything about other abscissas.
-/

open scoped BigOperators

namespace Erdos672CubicCurve

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The finite congruences and Hensel imply cube roots in every ℤ_p up to 200. -/
theorem cubic_product_padicInt (p : ℕ) (hp : p.Prime) [Fact p.Prime] (hpk : p ≤ 200) :
    ∃ z : ℤ_[p], z^3 = (Erdos672LocallyCubic.cubicF : ℤ_[p]) := by
  let F := Erdos672LocallyCubic.cubicF
  let m := Erdos672LocallyCubic.cubicM p
  let a := Erdos672LocallyCubic.cubicA p
  let q := F / p^(m+a)
  have hfac : F = p^m * (1+p^a*q) := by
    have hquot : F = p^m + p^(m+a)*q := by
      have h := (Nat.mod_add_div F (p^(m+a))).symm
      have hrem : F % p^(m+a) = p^m :=
        Erdos672LocallyCubic.cubic_all_congruences p hp hpk
      rw [hrem] at h
      simpa only [q] using h
    rw [hquot, pow_add]
    ring
  obtain ⟨b, hb⟩ : 3 ∣ m := Erdos672LocallyCubic.cubic_m_div_three p
  have hunit : ∃ z : ℤ_[p], z^3 = 1+(p : ℤ_[p])^a*(q : ℤ_[p]) := by
    by_cases h3 : p=3
    · subst p
      have h := Erdos672CubicHensel.cube_one_add_twenty_seven (q : ℤ_[3])
      have hpow : (3 : ℤ_[3])^3 = 27 := by norm_num
      simpa [a, Erdos672LocallyCubic.cubicA, hpow] using h
    · have h := Erdos672CubicHensel.cube_one_add_of_ne_three h3 (q : ℤ_[p])
      simpa [a, Erdos672LocallyCubic.cubicA, h3] using h
  obtain ⟨u, hu⟩ := hunit
  have hcast : (F : ℤ_[p]) = (p : ℤ_[p])^m *
      (1+(p : ℤ_[p])^a*(q : ℤ_[p])) := by
    exact_mod_cast hfac
  refine ⟨(p : ℤ_[p])^b * u, ?_⟩
  calc
    ((p : ℤ_[p])^b*u)^3 = (p : ℤ_[p])^(3*b)*u^3 := by
      simp only [mul_pow, ← pow_mul, Nat.mul_comm]
    _ = (F : ℤ_[p]) := by rw [hu, ← hb, ← hcast]

/-- The reduced positive abscissa is fixed, not chosen independently at p. -/
theorem cubic_curve_point (p : ℕ) (hp : p.Prime) [Fact p.Prime] (hpk : p ≤ 200) :
    ∃ y : ℚ_[p], y^3 =
      ∏ i ∈ Finset.range 111,
        ((Erdos672LocallyCubic.cubicN : ℚ_[p]) /
          (Erdos672LocallyCubic.cubicD : ℚ_[p]) + (i : ℚ_[p])) := by
  obtain ⟨z, hz⟩ := cubic_product_padicInt p hp hpk
  have hd : (Erdos672LocallyCubic.cubicD : ℚ_[p]) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Erdos672LocallyCubic.cubic_positive.2.ne'
  have hz' : (z : ℚ_[p])^3 = (Erdos672LocallyCubic.cubicF : ℚ_[p]) := by
    have hh := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz
    simpa only [PadicInt.coe_pow, PadicInt.coe_natCast] using hh
  have hprod : (∏ i ∈ Finset.range 111,
        ((Erdos672LocallyCubic.cubicN : ℚ_[p]) /
          (Erdos672LocallyCubic.cubicD : ℚ_[p]) + (i : ℚ_[p]))) =
      (Erdos672LocallyCubic.cubicF : ℚ_[p]) /
        (Erdos672LocallyCubic.cubicD : ℚ_[p])^111 := by
    simpa only [Erdos672LocallyCubic.cubicF] using
      (Erdos672LocalCurve.ap_quotient_prod Erdos672LocallyCubic.cubicN
        Erdos672LocallyCubic.cubicD 111 hd)
  have hpow : ((Erdos672LocallyCubic.cubicD : ℚ_[p])^37)^3 =
      (Erdos672LocallyCubic.cubicD : ℚ_[p])^111 := by rw [← pow_mul]
  refine ⟨(z : ℚ_[p]) / (Erdos672LocallyCubic.cubicD : ℚ_[p])^37, ?_⟩
  rw [div_pow, hz', hpow, ← hprod]

theorem cubic_positive_rational_t :
    (0 : ℚ) < (Erdos672LocallyCubic.cubicN : ℚ) /
      (Erdos672LocallyCubic.cubicD : ℚ) := by
  apply div_pos
  · exact_mod_cast Erdos672LocallyCubic.cubic_positive.1
  · exact_mod_cast Erdos672LocallyCubic.cubic_positive.2

theorem cubic_curve_point_real :
    ∃ y : ℝ, y^3 =
      ∏ i ∈ Finset.range 111,
        ((Erdos672LocallyCubic.cubicN : ℝ) /
          (Erdos672LocallyCubic.cubicD : ℝ) + (i : ℝ)) := by
  have hn : (0 : ℝ) < Erdos672LocallyCubic.cubicN := by
    exact_mod_cast Erdos672LocallyCubic.cubic_positive.1
  have hd : (0 : ℝ) < Erdos672LocallyCubic.cubicD := by
    exact_mod_cast Erdos672LocallyCubic.cubic_positive.2
  have ht := div_pos hn hd
  have hprod : 0 ≤ (∏ i ∈ Finset.range 111,
        ((Erdos672LocallyCubic.cubicN : ℝ) /
          (Erdos672LocallyCubic.cubicD : ℝ) + (i : ℝ))) := by
    apply Finset.prod_nonneg
    intro i hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    positivity
  refine ⟨(∏ i ∈ Finset.range 111,
        ((Erdos672LocallyCubic.cubicN : ℝ) /
          (Erdos672LocallyCubic.cubicD : ℝ) + (i : ℝ))) ^ ((3 : ℝ)⁻¹), ?_⟩
  exact Real.rpow_inv_natCast_pow hprod (by norm_num : (3 : ℕ) ≠ 0)

local instance : Fact (Nat.Prime 227) := ⟨by norm_num⟩

theorem cubic_product_not_cube_227 :
    ¬ ∃ y : ℚ_[227], y^3 = (Erdos672LocallyCubic.cubicF : ℚ_[227]) := by
  rintro ⟨y, hy⟩
  have hv := congrArg Padic.valuation hy
  rw [Padic.valuation_pow, Padic.valuation_natCast,
    Erdos672LocallyCubic.cubic_product_227] at hv
  norm_num at hv
  omega

theorem cubic_no_curve_point_227 :
    ¬ ∃ y : ℚ_[227], y^3 =
      ∏ i ∈ Finset.range 111,
        ((Erdos672LocallyCubic.cubicN : ℚ_[227]) /
          (Erdos672LocallyCubic.cubicD : ℚ_[227]) + (i : ℚ_[227])) := by
  rintro ⟨y, hy⟩
  have hd : (Erdos672LocallyCubic.cubicD : ℚ_[227]) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Erdos672LocallyCubic.cubic_positive.2.ne'
  have hprod : (∏ i ∈ Finset.range 111,
        ((Erdos672LocallyCubic.cubicN : ℚ_[227]) /
          (Erdos672LocallyCubic.cubicD : ℚ_[227]) + (i : ℚ_[227]))) =
      (Erdos672LocallyCubic.cubicF : ℚ_[227]) /
        (Erdos672LocallyCubic.cubicD : ℚ_[227])^111 := by
    simpa only [Erdos672LocallyCubic.cubicF] using
      (Erdos672LocalCurve.ap_quotient_prod Erdos672LocallyCubic.cubicN
        Erdos672LocallyCubic.cubicD 111 hd)
  have hpow : ((Erdos672LocallyCubic.cubicD : ℚ_[227])^37)^3 =
      (Erdos672LocallyCubic.cubicD : ℚ_[227])^111 := by rw [← pow_mul]
  rw [hprod, ← hpow] at hy
  have hh := (eq_div_iff (pow_ne_zero 3 (pow_ne_zero 37 hd))).mp hy
  apply cubic_product_not_cube_227
  refine ⟨y * (Erdos672LocallyCubic.cubicD : ℚ_[227])^37, ?_⟩
  rw [mul_pow]
  exact hh

theorem cubic_no_rational_curve_point :
    ¬ ∃ y : ℚ, y^3 =
      ∏ i ∈ Finset.range 111,
        ((Erdos672LocallyCubic.cubicN : ℚ) /
          (Erdos672LocallyCubic.cubicD : ℚ) + (i : ℚ)) := by
  rintro ⟨y, hy⟩
  apply cubic_no_curve_point_227
  refine ⟨(algebraMap ℚ ℚ_[227]) y, ?_⟩
  have hh := congrArg (algebraMap ℚ ℚ_[227]) hy
  simpa only [map_pow, map_prod, map_add, map_div₀, map_natCast] using hh

#print axioms cubic_product_padicInt
#print axioms cubic_curve_point
#print axioms cubic_positive_rational_t
#print axioms cubic_curve_point_real
#print axioms cubic_product_not_cube_227
#print axioms cubic_no_curve_point_227
#print axioms cubic_no_rational_curve_point

end Erdos672CubicCurve
