import Submission.GenericSecant

/-! # A ground-constant differential field model of the generic tangent

Extend the ordinary derivative of `k[T]` to `k(T)` and then to its algebraic
closure. In characteristic zero this adds no constants when `k` is algebraically
closed. Hence the quartic generic-tangent theorem needs no input derivation.
-/

namespace Erdos104.OrdinaryModel

open Polynomial KaehlerDifferential TensorProduct Algebra

section Etale
variable {R A L : Type*} [CommRing R] [CommRing A] [CommRing L]
    [Algebra R A] [Algebra R L] [Algebra A L] [IsScalarTower R A L] [FormallyEtale A L]

/-- Extend an `R`-derivation from `A` to a formally étale `A`-algebra. -/
noncomputable def extendDeriv (d : Derivation R A A) : Derivation R L L :=
  ((LinearMap.liftBaseChange L ((Algebra.linearMap A L).comp d.liftKaehlerDifferential)).comp
    (tensorKaehlerEquivOfFormallyEtale R A L).symm.toLinearMap).compDer (D R L)

@[simp] lemma extendDeriv_base (d : Derivation R A A) (x : A) :
    extendDeriv d (algebraMap A L x) = algebraMap A L (d x) := by
  change LinearMap.liftBaseChange L _ ((tensorKaehlerEquivOfFormallyEtale R A L).symm
    ((D R L) (algebraMap A L x))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul]
  simp [Derivation.liftKaehlerDifferential_comp_D]
end Etale

open scoped nonZeroDivisors

section Fields
variable (k : Type*) [Field k]

local instance : FormallyEtale k[X] (RatFunc k) := .of_isLocalization k[X]⁰

/-- The ordinary derivative with respect to the transcendental coordinate `T` in `k(T)`. -/
noncomputable def dRat : Derivation k (RatFunc k) (RatFunc k) :=
  extendDeriv (Polynomial.derivative' (R := k))

@[simp] lemma dRat_poly (p : k[X]) : dRat k (algebraMap k[X] (RatFunc k) p) =
    algebraMap k[X] (RatFunc k) p.derivative :=
  extendDeriv_base ..

@[simp] lemma dRat_X : dRat k RatFunc.X = 1 := by
  change dRat k (algebraMap k[X] (RatFunc k) Polynomial.X) = 1
  rw [dRat_poly, derivative_X, map_one]

variable [CharZero k]

local instance : FormallyEtale (RatFunc k) (AlgebraicClosure (RatFunc k)) := .of_isSeparable ..

/-- The same derivative on the full algebraic closure, without finite-generation hypotheses. -/
noncomputable def dClosure : Derivation k (AlgebraicClosure (RatFunc k)) (AlgebraicClosure (RatFunc k)) :=
  extendDeriv (dRat k)

@[simp] lemma dClosure_apply (t : RatFunc k) :
    dClosure k (algebraMap _ _ t) = algebraMap _ _ (dRat k t) := extendDeriv_base ..

/-- A reduced rational function of derivative zero has constant numerator and denominator. -/
lemma dRat_constants {f : RatFunc k} (h : dRat k f = 0) :
    ∃ c : k, algebraMap k (RatFunc k) c = f := by
  let i := algebraMap k[X] (RatFunc k)
  have hi : Function.Injective i := IsFractionRing.injective ..
  have hd : i f.denom ≠ 0 := (map_ne_zero_iff i hi).2 (RatFunc.denom_ne_zero f)
  have hn : i f.num = f * i f.denom := (div_eq_iff hd).mp (RatFunc.num_div_denom f)
  have hE := congrArg (dRat k) hn
  change dRat k (algebraMap _ _ f.num) = dRat k (f * algebraMap _ _ f.denom) at hE
  simp only [dRat_poly, Derivation.leibniz, smul_eq_mul, h, mul_zero, add_zero] at hE
  have he : f.denom * f.num.derivative = f.num * f.denom.derivative := hi <| by
    rw [map_mul, map_mul, hE, hn]
    ring
  have hnum : f.num ∣ f.num.derivative :=
    f.isCoprime_num_denom.dvd_of_dvd_mul_left (he ▸ dvd_mul_right ..)
  have hden : f.denom ∣ f.denom.derivative :=
    f.isCoprime_num_denom.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_right ..)
  have const (p : k[X]) (h : p ∣ p.derivative) : p = C (p.coeff 0) := by
    by_cases h0 : p.natDegree = 0
    · exact eq_C_of_natDegree_eq_zero h0
    apply eq_C_of_derivative_eq_zero
    exact by_contradiction fun h' ↦ not_dvd_of_natDegree_lt h' (natDegree_derivative_lt h0) h
  refine ⟨f.num.coeff 0 / f.denom.coeff 0, ?_⟩
  calc algebraMap k (RatFunc k) _ =
        i (C (f.num.coeff 0)) / i (C (f.denom.coeff 0)) := by
          rw [map_div₀, IsScalarTower.algebraMap_apply k k[X] (RatFunc k) _,
            IsScalarTower.algebraMap_apply k k[X] (RatFunc k) _]; rfl
       _ = i f.num / i f.denom := by rw [← const f.num hnum, ← const f.denom hden]
       _ = f := RatFunc.num_div_denom f

end Fields
section Algebraic
open Differential
open scoped Differential
variable {k E F : Type*} [Field k] [Field E] [Field F] [Algebra k E] [Algebra E F]
    [Algebra k F] [IsScalarTower k E F] [Differential E] [Differential F] [DifferentialAlgebra E F]

/-- An algebraic horizontal element is defined over the original constant field.
Differentiate its *monic* minimal polynomial: the new polynomial has smaller
degree, hence vanishes identically and every coefficient is constant. -/
theorem algebraic_constant (hker : ∀ u : E, u′ = 0 → ∃ c : k, algebraMap k E c = u)
    {t : F} (ht : t′ = 0) (hi : IsIntegral E t) : IsAlgebraic k t := by
  let p := minpoly E t
  have hv : aeval t p = 0 := minpoly.aeval ..
  have hmon : p.Monic := minpoly.monic hi
  have h := deriv_aeval_eq t p
  rw [hv, map_zero, ht, mul_zero, add_zero] at h
  have hdiv : p ∣ mapCoeffs p := minpoly.dvd E t h.symm
  have hz : mapCoeffs p = 0 := by
    by_contra hn
    have le : (mapCoeffs p).natDegree ≤ p.natDegree := natDegree_le_iff_coeff_eq_zero.mpr fun i h ↦ by
      simp [coeff_eq_zero_of_natDegree_lt h]
    have eq := Nat.le_antisymm le (natDegree_le_of_dvd hdiv hn)
    have h0 : (mapCoeffs p).leadingCoeff = 0 := by
      rw [leadingCoeff, eq, coeff_mapCoeffs, coeff_natDegree, hmon.leadingCoeff, Derivation.map_one_eq_zero]
    exact hn (leadingCoeff_eq_zero.mp h0)
  have hlift : p ∈ lifts (algebraMap k E) := p.lifts_iff_coeff_lifts.mpr fun n ↦
    hker _ <| by simpa using congrArg (fun q : E[X] ↦ q.coeff n) hz
  obtain ⟨q,hq⟩ := p.mem_lifts.mp hlift
  refine ⟨q, fun h ↦ hmon.ne_zero <| by simp [←hq,h], ?_⟩
  rw [← hq, aeval_map_algebraMap] at hv
  exact hv

omit [Differential E] [Differential F] [DifferentialAlgebra E F] in
lemma algebraic_constant_of_compatible (d : Derivation k E E) (e : Derivation k F F)
    (he : ∀ u : E, e (algebraMap E F u) = algebraMap E F (d u))
    (hker : ∀ u : E, d u = 0 → ∃ c : k, algebraMap k E c = u)
    {t : F} (ht : e t = 0) (hi : IsIntegral E t) : IsAlgebraic k t := by
  let _ : Differential E := ⟨d.restrictScalars ℤ⟩
  let _ : Differential F := ⟨e.restrictScalars ℤ⟩
  let _ : DifferentialAlgebra E F := ⟨he⟩
  exact algebraic_constant hker ht hi

end Algebraic

section Model
open GenericSecant
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- The canonical generic abscissa in the geometric function field model. -/
noncomputable def absX : AlgebraicClosure (RatFunc k) := algebraMap _ _ (RatFunc.X : RatFunc k)

lemma absX_transcendental : Transcendental k (absX k) := by
  intro h
  obtain ⟨c,hc⟩ := alg_is_ground h
  have he := (dClosure k).map_algebraMap c
  rw [hc, absX, dClosure_apply, dRat_X, map_one] at he
  exact one_ne_zero he

lemma dClosure_constants (u : AlgebraicClosure (RatFunc k)) (hu : dClosure k u = 0) :
    ∃ c : k, algebraMap k _ c = u := by
  apply alg_is_ground
  exact algebraic_constant_of_compatible (dRat k) (dClosure k) (dClosure_apply k)
    (fun _ ↦ dRat_constants k) hu (Algebra.IsIntegral.isIntegral u)

/-- Every irreducible plane quartic with quadratic-or-higher vertical degree admits a
generic tangent with one ordinary contact and two transverse generic intersections in
`k(T)^alg`. No abstract derivation, existence of generic directions, or assumed
factorization. -/
theorem quartic_model (p : k[X][X]) (hP : Irreducible p) (hd : 2 ≤ p.natDegree)
    (hB : Bounded p 4) (hT : slopePoly p 4 ≠ 0) : Nonempty (OrdinaryData p (absX k)) :=
  ordinary_of_derivation (dClosure k) (dClosure_constants k) p hP hd hB hT _ (absX_transcendental k)

end Model
end Erdos104.OrdinaryModel
