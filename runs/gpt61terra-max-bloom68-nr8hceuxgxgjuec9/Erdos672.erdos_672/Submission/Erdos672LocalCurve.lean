import Submission.Erdos672PadicSquares
import Mathlib.Tactic

/-!
# An explicit finite-local hyperelliptic near-point, not a counterexample

At the positive rational abscissa `localN/localD`, this module proves the
curve has a point over ℝ and over every ℚ_p for p ≤ 200, but has no point
over ℚ_227 and hence no rational point with this fixed abscissa.  It does not
claim that the curve has no other rational points.
-/

open scoped BigOperators

namespace Erdos672LocalCurve

set_option maxHeartbeats 3000000

theorem ap_quotient_prod {R : Type*} [Field R] (n d k : ℕ) (hd : (d : R) ≠ 0) :
    (∏ i ∈ Finset.range k, ((n : R)/(d : R) + (i : R))) =
      ((∏ i ∈ Finset.range k, (n+i*d) : ℕ) : R) / (d : R)^k := by
  calc
    _ = ∏ i ∈ Finset.range k, (((n+i*d : ℕ) : R)/(d : R)) := by
      apply Finset.prod_congr rfl
      intro i hi
      push_cast
      field_simp
    _ = _ := by
      rw [Finset.prod_div_distrib]
      simp only [Finset.prod_const, Finset.card_range, Nat.cast_prod]


theorem local_curve_point (p : ℕ) (hp : p.Prime) [Fact p.Prime] (hpk : p ≤ 200) :
    ∃ y : ℚ_[p], y^2 =
      ∏ i ∈ Finset.range 110,
        ((Erdos672LocallySquare.localN : ℚ_[p]) /
          (Erdos672LocallySquare.localD : ℚ_[p]) + (i : ℚ_[p])) := by
  obtain ⟨z, hz⟩ := Erdos672PadicSquares.local_product_square_padicInt p hp hpk
  have hd : (Erdos672LocallySquare.localD : ℚ_[p]) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Erdos672LocallySquare.local_positive.2.ne'
  have hz' : (z : ℚ_[p])^2 = (Erdos672LocallySquare.localF : ℚ_[p]) := by
    have hh := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz
    simpa only [PadicInt.coe_pow, PadicInt.coe_natCast] using hh
  have hprod : (∏ i ∈ Finset.range 110,
        ((Erdos672LocallySquare.localN : ℚ_[p]) /
          (Erdos672LocallySquare.localD : ℚ_[p]) + (i : ℚ_[p]))) =
      (Erdos672LocallySquare.localF : ℚ_[p]) /
        (Erdos672LocallySquare.localD : ℚ_[p])^110 := by
    simpa only [Erdos672LocallySquare.localF] using
      (ap_quotient_prod Erdos672LocallySquare.localN Erdos672LocallySquare.localD 110 hd)
  have hpow : ((Erdos672LocallySquare.localD : ℚ_[p])^55)^2 =
      (Erdos672LocallySquare.localD : ℚ_[p])^110 := by rw [← pow_mul]
  refine ⟨(z : ℚ_[p]) / (Erdos672LocallySquare.localD : ℚ_[p])^55, ?_⟩
  rw [div_pow, hz', hpow, ← hprod]

/-- There is no rational y at this particular positive rational t. -/
theorem local_no_rational_curve_point :
    ¬ ∃ y : ℚ, y^2 =
      ∏ i ∈ Finset.range 110,
        ((Erdos672LocallySquare.localN : ℚ) /
          (Erdos672LocallySquare.localD : ℚ) + (i : ℚ)) := by
  rintro ⟨y, hy⟩
  have hd : (Erdos672LocallySquare.localD : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Erdos672LocallySquare.local_positive.2.ne'
  have hprod : (∏ i ∈ Finset.range 110,
        ((Erdos672LocallySquare.localN : ℚ) /
          (Erdos672LocallySquare.localD : ℚ) + (i : ℚ))) =
      (Erdos672LocallySquare.localF : ℚ) /
        (Erdos672LocallySquare.localD : ℚ)^110 := by
    simpa only [Erdos672LocallySquare.localF] using
      (ap_quotient_prod Erdos672LocallySquare.localN Erdos672LocallySquare.localD 110 hd)
  have hpow : ((Erdos672LocallySquare.localD : ℚ)^55)^2 =
      (Erdos672LocallySquare.localD : ℚ)^110 := by rw [← pow_mul]
  rw [hprod, ← hpow] at hy
  have hh := (eq_div_iff (pow_ne_zero 2 (pow_ne_zero 55 hd))).mp hy
  have hsQ : IsSquare (Erdos672LocallySquare.localF : ℚ) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨y * (Erdos672LocallySquare.localD : ℚ)^55, ?_⟩
    rw [mul_pow]
    exact hh.symm
  have hsN : IsSquare Erdos672LocallySquare.localF := Rat.isSquare_natCast_iff.mp hsQ
  obtain ⟨q, hq⟩ := (isSquare_iff_exists_sq _).mp hsN
  exact (Erdos672LocallySquare.local_example_not_power 2 q (by norm_num)) hq

/-- The abscissa is positive and the curve has a real point above it. -/
theorem local_positive_rational_t :
    (0 : ℚ) < (Erdos672LocallySquare.localN : ℚ) /
      (Erdos672LocallySquare.localD : ℚ) := by
  apply div_pos
  · exact_mod_cast Erdos672LocallySquare.local_positive.1
  · exact_mod_cast Erdos672LocallySquare.local_positive.2

theorem local_curve_point_real :
    ∃ y : ℝ, y^2 =
      ∏ i ∈ Finset.range 110,
        ((Erdos672LocallySquare.localN : ℝ) /
          (Erdos672LocallySquare.localD : ℝ) + (i : ℝ)) := by
  have hn : (0 : ℝ) < Erdos672LocallySquare.localN := by
    exact_mod_cast Erdos672LocallySquare.local_positive.1
  have hd : (0 : ℝ) < Erdos672LocallySquare.localD := by
    exact_mod_cast Erdos672LocallySquare.local_positive.2
  have ht := div_pos hn hd
  have hprod : 0 ≤ (∏ i ∈ Finset.range 110,
        ((Erdos672LocallySquare.localN : ℝ) /
          (Erdos672LocallySquare.localD : ℝ) + (i : ℝ))) := by
    apply Finset.prod_nonneg
    intro i hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    positivity
  exact ⟨Real.sqrt _, Real.sq_sqrt hprod⟩

local instance : Fact (Nat.Prime 227) := ⟨by norm_num⟩

/-- The checked valuation at 227 obstructs a local square root. -/
theorem local_product_not_square_227 :
    ¬ ∃ y : ℚ_[227], y^2 = (Erdos672LocallySquare.localF : ℚ_[227]) := by
  rintro ⟨y, hy⟩
  have hv := congrArg Padic.valuation hy
  rw [Padic.valuation_pow, Padic.valuation_natCast,
    Erdos672LocallySquare.local_product_227] at hv
  norm_num at hv
  omega

/-- No point over Q_227 at this fixed t. -/
theorem local_no_curve_point_227 :
    ¬ ∃ y : ℚ_[227], y^2 =
      ∏ i ∈ Finset.range 110,
        ((Erdos672LocallySquare.localN : ℚ_[227]) /
          (Erdos672LocallySquare.localD : ℚ_[227]) + (i : ℚ_[227])) := by
  rintro ⟨y, hy⟩
  have hd : (Erdos672LocallySquare.localD : ℚ_[227]) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Erdos672LocallySquare.local_positive.2.ne'
  have hprod : (∏ i ∈ Finset.range 110,
        ((Erdos672LocallySquare.localN : ℚ_[227]) /
          (Erdos672LocallySquare.localD : ℚ_[227]) + (i : ℚ_[227]))) =
      (Erdos672LocallySquare.localF : ℚ_[227]) /
        (Erdos672LocallySquare.localD : ℚ_[227])^110 := by
    simpa only [Erdos672LocallySquare.localF] using
      (ap_quotient_prod Erdos672LocallySquare.localN Erdos672LocallySquare.localD 110 hd)
  have hpow : ((Erdos672LocallySquare.localD : ℚ_[227])^55)^2 =
      (Erdos672LocallySquare.localD : ℚ_[227])^110 := by rw [← pow_mul]
  rw [hprod, ← hpow] at hy
  have hh := (eq_div_iff (pow_ne_zero 2 (pow_ne_zero 55 hd))).mp hy
  apply local_product_not_square_227
  refine ⟨y * (Erdos672LocallySquare.localD : ℚ_[227])^55, ?_⟩
  rw [mul_pow]
  exact hh

#print axioms ap_quotient_prod
#print axioms local_curve_point
#print axioms local_no_rational_curve_point
#print axioms local_positive_rational_t
#print axioms local_curve_point_real
#print axioms local_product_not_square_227
#print axioms local_no_curve_point_227

end Erdos672LocalCurve
