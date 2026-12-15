import Submission.Erdos672FourCubicSUnitBarrier
import Submission.Erdos672FourCubicLaurentNormalize
/-!
# Laurent-monomial AP obstruction for the mixed cubic profile

The companion polynomial-abc theorem is extended here to arbitrary integer
exponents: products and quotients of all four AP factors are allowed.
A common Laurent monomial is factored out, changing the product by a cube,
and the rational-function identity descends to a polynomial identity.  The
combined exponent condition is the step-independent cubeclass condition.

This is a theorem about a specified family of point-free identities.  It does
not rule out arbitrary rational functions, identities using algebraic covers
or witness-dependent extra factors, or transformations that use a special
cubeclass for the step.  It does not prove the length-four Erdős statement.
-/

namespace Erdos672FourCubicLaurentBarrier

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
open Polynomial Erdos672FourCubicSUnitBase Erdos672FourCubicSUnitBarrier
open Erdos672FourCubicLaurentNormalize

/-- Common factorization in a group with zero, provided the bases are nonzero. -/
lemma factor_laurent_monomial {α : Type*} [CommGroupWithZero α]
    (b : Fin 4 → α) (hb : ∀ i, b i ≠ 0)
    (e m : Fin 4 → ℤ) (E : Fin 4 → ℕ)
    (he : ∀ i, e i=m i+(E i:ℤ)) :
    (∏ i : Fin 4, (b i)^(e i)) =
      (∏ i : Fin 4, (b i)^(m i))*(∏ i : Fin 4, (b i)^(E i)) := by
  calc
    _ = ∏ i : Fin 4, (b i)^(m i+(E i:ℤ)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [he i]
    _ = ∏ i : Fin 4, ((b i)^(m i))*((b i)^(E i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [zpow_add₀ (hb i),zpow_natCast]
    _ = _ := Finset.prod_mul_distrib

noncomputable def rationalFac (i : Fin 4) : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ) (fac4 i)
noncomputable def rationalMon (e : Fin 4 → ℤ) : RatFunc ℚ :=
  ∏ i : Fin 4, (rationalFac i)^(e i)
noncomputable def coeffMonZ (e : Fin 4 → ℤ) : ℚ :=
  ∏ i : Fin 4, (coeffProfile i)^(e i)

lemma rationalFac_ne_zero (i : Fin 4) : rationalFac i ≠ 0 := by
  exact RatFunc.algebraMap_ne_zero (fac4_monic i).ne_zero
lemma coeffProfile_ne_zero (i : Fin 4) : coeffProfile i ≠ 0 := by
  fin_cases i <;> norm_num [coeffProfile]
lemma map_mon4 (e : Fin 4 → ℕ) :
    (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (mon4 e) =
      ∏ i : Fin 4, (rationalFac i)^(e i) := by
  simp [mon4,rationalFac]

/-- A point-free positive Laurent-monomial AP identity with degree class zero
cannot acquire a cube product from the mixed profile coefficients. -/
theorem no_positive_laurent_monomial_AP_with_cubeclass
    (e f g : Fin 4 → ℤ) (u v w q : ℚ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hmod : (3:ℤ) ∣ (∑ i : Fin 4, e i)+(∑ i : Fin 4, f i)+
      (∑ i : Fin 4, g i))
    (hap : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C u)*rationalMon e +
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C w)*rationalMon g =
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C (2*v))*rationalMon f)
    (hne : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C u)*rationalMon e ≠
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (C v)*rationalMon f) :
    u*v*w*coeffMonZ e*coeffMonZ f*coeffMonZ g ≠ q^3 := by
  obtain ⟨m,E,F,G,c,hstr,hmodiff,_,_,_⟩ :=
    normalize_three_laurent_monomials (fun _ => (1:ℚˣ)) e f g
  have he (i : Fin 4) : e i=m i+(E i:ℤ) := (hstr i).1
  have hf (i : Fin 4) : f i=m i+(F i:ℤ) := (hstr i).2.1
  have hg (i : Fin 4) : g i=m i+(G i:ℤ) := (hstr i).2.2.1
  have h0 (i : Fin 4) : E i=0 ∨ F i=0 ∨ G i=0 := (hstr i).2.2.2
  have hmod' : ((∑ i : Fin 4, E i)+(∑ i : Fin 4, F i)+
      (∑ i : Fin 4, G i))%3=0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    apply Int.natCast_dvd_natCast.mp
    exact hmodiff.mp hmod
  let r : RatFunc ℚ := ∏ i : Fin 4, (rationalFac i)^(m i)
  have hr : r ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact zpow_ne_zero _ (rationalFac_ne_zero i)
  have heR : rationalMon e=r*(∏ i : Fin 4, (rationalFac i)^(E i)) :=
    factor_laurent_monomial rationalFac rationalFac_ne_zero e m E he
  have hfR : rationalMon f=r*(∏ i : Fin 4, (rationalFac i)^(F i)) :=
    factor_laurent_monomial rationalFac rationalFac_ne_zero f m F hf
  have hgR : rationalMon g=r*(∏ i : Fin 4, (rationalFac i)^(G i)) :=
    factor_laurent_monomial rationalFac rationalFac_ne_zero g m G hg
  rw [heR,hfR,hgR] at hap
  rw [heR,hfR] at hne
  have hap' : C u*mon4 E+C w*mon4 G=C (2*v)*mon4 F := by
    apply (RatFunc.algebraMap_injective ℚ)
    simp only [map_add,map_mul,map_mon4]
    apply mul_left_cancel₀ hr
    simp only [map_mul] at hap
    linear_combination hap
  have hne' : C u*mon4 E ≠ C v*mon4 F := by
    intro hh
    apply hne
    have hh' := congrArg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) hh
    simp only [map_mul,map_mon4] at hh'
    linear_combination r*hh'
  let s : ℚ := ∏ i : Fin 4, (coeffProfile i)^(m i)
  have hs : s ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact zpow_ne_zero _ (coeffProfile_ne_zero i)
  have heC : coeffMonZ e=s*profileMonomial E :=
    factor_laurent_monomial coeffProfile coeffProfile_ne_zero e m E he
  have hfC : coeffMonZ f=s*profileMonomial F :=
    factor_laurent_monomial coeffProfile coeffProfile_ne_zero f m F hf
  have hgC : coeffMonZ g=s*profileMonomial G :=
    factor_laurent_monomial coeffProfile coeffProfile_ne_zero g m G hg
  intro hcube
  rw [heC,hfC,hgC] at hcube
  have hcube' : u*v*w*profileMonomial E*profileMonomial F*profileMonomial G =
      (q/s)^3 := by
    field_simp
    nlinarith only [hcube]
  exact no_positive_normalized_monomial_AP_with_cubeclass E F G u v w (q/s)
    hu hv hw h0 hmod' hap' hne' hcube'

#print axioms no_positive_laurent_monomial_AP_with_cubeclass
#print axioms factor_laurent_monomial

end Erdos672FourCubicLaurentBarrier
