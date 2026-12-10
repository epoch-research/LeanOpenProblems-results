import Submission.Proof.JetDeformCurve
import Submission.Proof.JetDeformRegular
import Submission.Proof.JetDeformDerivation
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Algebra.CharZero.Infinite

/-! # A differential specialization from a generic point of an affine domain

Use Noether normalization only to construct a place. Its equations are not
added to the client's bounded-degree system. At `T=0` the parameters have
the old values; evaluation at `T=1` proves genericity. These lines are in
Noether parameter space and impose **no** prescribed velocities.
-/
namespace Audit104.JetDeform
noncomputable section
open MvPolynomial Module
open Audit104.Height Audit104.LocalDeriv Audit104.LayerWall
open scoped Polynomial

variable {k E K A : Type*} [Field k] [Field E] [Field K] [Algebra k E] [Algebra k K]

/-- A single ample algebraically closed extension works for every finite
number of inputs. There is no identification of this field with `ℝ` or `ℂ`. -/
abbrev Large (E : Type*) [Field E] := AlgebraicClosure (FractionRing (MvPolynomial ℕ E))

theorem large_parameters (k E : Type*) [Field k] [Field E] [Algebra k E] (n : ℕ) :
    ∃ b : Fin n → Large E, AlgebraicIndependent k b := by
  let R := MvPolynomial ℕ E
  let F := FractionRing R
  let j := IsScalarTower.toAlgHom E R (Large E)
  have hj : Function.Injective j := (algebraMap F (Large E)).injective.comp (IsFractionRing.injective R F)
  have h := (MvPolynomial.algebraicIndependent_X ℕ E).map' (f := j) hj
  exact ⟨_, AlgebraicIndependent.restrictScalars (algebraMap k E).injective
    (h.comp ((↑) : Fin n → ℕ) Fin.val_injective)⟩

private def arc {ι : Type*} (a b : ι → K) : MvPolynomial ι k →ₐ[k] K[X] :=
  aeval fun i ↦ Polynomial.C (a i) + Polynomial.C (b i - a i) * Polynomial.X

private theorem arc_zero {ι : Type*} (s : MvPolynomial ι k →ₐ[k] K) (b : ι → K) (p) :
    (arc (fun i ↦ s (X i)) b p).eval 0 = s p := by
  let v := (Polynomial.aeval (R := K) (0 : K)).restrictScalars k
  have h : v.comp (arc (fun i ↦ s (X i)) b) = s := by
    apply MvPolynomial.algHom_ext; intro i
    change Polynomial.eval 0 (arc (fun j ↦ s (X j)) b (X i)) = _
    simp [arc]
  exact AlgHom.congr_fun h p

private theorem arc_injective {ι : Type*} (a b : ι → K) (hb : AlgebraicIndependent k b) :
    Function.Injective (arc (k := k) a b) := by
  let v := (Polynomial.aeval (R := K) (1 : K)).restrictScalars k
  have h : v.comp (arc a b) = aeval b := by
    apply MvPolynomial.algHom_ext; intro i
    change Polynomial.eval 1 (arc a b (X i)) = _
    simp [arc]
  intro p q hp
  exact hb ((AlgHom.congr_fun h p).symm.trans ((congrArg v hp).trans (AlgHom.congr_fun h q)))

variable [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]

/-- One genuine normalized place and an embedding of the entire affine
component algebra, for any specified map to an ample closed field. -/
theorem lift_domain [Infinite k] [IsAlgClosed K] [CharZero K] (s : A →ₐ[k] K)
    (ample : ∀ n, ∃ b : Fin n → K, AlgebraicIndependent k b) :
    ∃ L : IntermediateField (RatFunc K) (AlgebraicClosure (RatFunc K)), ∃ _ : FunctionField K L,
    ∃ (P : Place K L) (e : A →ₐ[k] L), Function.Injective e ∧ ∀ a, Reads P (e a) (s a) := by
  obtain ⟨n,g,hg,hfinite⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let : Algebra R A := g.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq' g.comp_algebraMap.symm
  have : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  have : Module.Finite R A := hfinite
  obtain ⟨b,hb⟩ := ample n
  exact lift_chart (R := R) s (arc (fun i ↦ s (g (X i))) b) (arc_injective _ b hb)
    (arc_zero (s.comp g) b)

/-- A first-jet deformation certificate. `K` is constant for the valuation,
**not** for `deriv`. Over `k` the positions are generic by `injective`.
`small` and `specializes` apply to the entire valuation ring, not only to seeds. -/
structure DomainLift [Algebra E K] (s : A →ₐ[k] E) (D : Derivation k E E) where
  field : IntermediateField (RatFunc K) (AlgebraicClosure (RatFunc K))
  [functionField : FunctionField K field]
  place : Place K field
  embed : A →ₐ[k] field
  injective : Function.Injective embed
  position : ∀ a, Reads place (embed a) (algebraMap E K (s a))
  baseDeriv : Derivation k K K
  base_extends : ∀ c : E, baseDeriv (algebraMap E K c) = algebraMap E K (D c)
  deriv : Derivation k field field
  extends_base : ∀ c : K, deriv (algebraMap K field c) = algebraMap K field (baseDeriv c)
  uniformizer_stationary : deriv (uniformizer place) = 0
  small : ∀ a ∈ place.integers, deriv a ∈ place.integers
  specializes : ∀ {a c}, Reads place a c → Reads place (deriv a) (baseDeriv c)

attribute [instance] DomainLift.functionField

variable [Algebra E K] [IsScalarTower k E K]

/-- Arbitrary old map, arbitrary physical derivation. No smoothness, étale
chart at the old point, or compatibility of `D` with `Frac (s(A))` is required. -/
theorem exists_domainLift [CharZero k] [IsAlgClosed K] (s : A →ₐ[k] E) (D : Derivation k E E)
    (ample : ∀ n, ∃ b : Fin n → K, AlgebraicIndependent k b) : Nonempty (DomainLift (K := K) s D) := by
  have := Algebra.charZero_of_charZero k E
  have := Algebra.charZero_of_charZero k K
  obtain ⟨L,hL,P,e,hi,he⟩ := lift_domain ((IsScalarTower.toAlgHom k E K).comp s) ample
  obtain ⟨DK,hD⟩ := extend_field (L := K) D
  have : IsScalarTower k K L := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨d,hd,hx⟩ := extend_killing (L := L) DK (uniformizer_transcendental P)
  exact ⟨⟨L,P,e,hi,he,DK,hD,d,hd,hx,fun _ ha ↦ horizontal_regular P (ord_uniformizer P) d
    (fun c ↦ hd c ▸ P.algebraMap_mem_integers _) hx ha,
    horizontal_reads P (ord_uniformizer P) DK d hd hx⟩⟩

omit [IsDomain A] [Algebra.FiniteType k A] [IsScalarTower k E K] in
/-- The residue of the generic velocity is the *specified physical* velocity. -/
theorem DomainLift.velocity {s : A →ₐ[k] E} {D : Derivation k E E} (S : DomainLift (K := K) s D) (a : A) :
    Reads S.place (S.deriv (S.embed a)) (algebraMap E K (D (s a))) := by
  rw [← S.base_extends]; exact S.specializes (S.position a)

end
end Audit104.JetDeform
