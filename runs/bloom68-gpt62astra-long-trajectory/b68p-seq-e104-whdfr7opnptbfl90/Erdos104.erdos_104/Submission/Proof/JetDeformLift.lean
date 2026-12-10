import Submission.Proof.JetDeformDomain
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! # Lift a physical jet to a generic point of a minimal component

`exists_minimal_lift` has no genericity, real-locus, or regularity premise.
`lift_prime` can instead target *any specified* prime contained in the old
kernel. No equation is changed. The generic point and its derivation are in
a field; both slots read at one normalized, nontrivial valuation.
-/
namespace Audit104.JetDeform
noncomputable section
open MvPolynomial
open Audit104.Height Audit104.LayerWall
variable {k E K σ ι : Type*} [Field k] [Field E] [Field K] [Algebra k E]
  [Algebra k K] [Algebra E K]

/-- Literally the polynomial evaluation kernel used by the generic-slice interface. -/
abbrev relations (k : Type*) [Field k] [Algebra k E] (s : σ → E) : Ideal (MvPolynomial σ k) :=
  RingHom.ker (aeval (R := k) s).toRingHom

/-- The originally specified point on the chosen quotient; not assumed injective. -/
def original (s : σ → E) {P : Ideal (MvPolynomial σ k)} (h : P ≤ relations k s) :
    MvPolynomial σ k ⧸ P →ₐ[k] E := Ideal.Quotient.liftₐ P (aeval s) h

/-- Data at the component/jet interface. The prime `P` is an explicit argument. -/
structure Lift (K : Type*) [Field K] [Algebra k K] [Algebra E K] (s : σ → E) (D : Derivation k E E)
    (P : Ideal (MvPolynomial σ k)) where
  center : P ≤ relations k s
  model : DomainLift (K := K) (original s center) D

namespace Lift
variable {s : σ → E} {D : Derivation k E E} {P : Ideal (MvPolynomial σ k)} (S : Lift K s D P)

abbrev field := S.model.field
abbrev place := S.model.place
abbrev deriv := S.model.deriv

/-- The generic tuple. It stays generic over `k`, not over the enlarged `K`. -/
def point (i : σ) : S.field := S.model.embed (Ideal.Quotient.mk P (X i))

private theorem eval_eq : aeval (R := k) S.point = S.model.embed.comp (Ideal.Quotient.mkₐ k P) :=
  MvPolynomial.algHom_ext fun i ↦ by rw [aeval_X]; rfl

/-- Equality, not just inclusion, of relation ideals. -/
theorem generic : relations k S.point = P := by
  rw [relations,S.eval_eq]; change RingHom.ker (S.model.embed.toRingHom.comp (Ideal.Quotient.mk P)) = P
  rw [RingHom.ker_comp_of_injective _ S.model.injective,Ideal.mk_ker]

/-- Both slots of every polynomial observation at one place. -/
theorem reads_polynomial (p : MvPolynomial σ k) :
    Reads S.place (aeval S.point p) (algebraMap E K (aeval s p)) ∧
    Reads S.place (S.deriv (aeval S.point p)) (algebraMap E K (D (aeval s p))) := by
  rw [S.eval_eq]
  exact ⟨S.model.position (Ideal.Quotient.mk P p), S.model.velocity (Ideal.Quotient.mk P p)⟩

theorem reads_coord (i : σ) : Reads S.place (S.point i) (algebraMap E K (s i)) ∧
    Reads S.place (S.deriv (S.point i)) (algebraMap E K (D (s i))) := by
  simpa only [aeval_X] using S.reads_polynomial (X i)

theorem minimal {I : Ideal (MvPolynomial σ k)} (h : I.IsMinimalPrime P) :
    I.IsMinimalPrime (relations k S.point) := S.generic.symm ▸ h

theorem solves (p : MvPolynomial σ k) (hp : p ∈ P) : aeval S.point p = 0 :=
  show p ∈ relations k S.point from S.generic.symm ▸ hp

end Lift

/-- Lift to the generic point of a *specified* prime under the old kernel.
This version allows a client-chosen ample closed field for the reading. -/
theorem lift_prime_to [Finite σ] [CharZero k] [IsAlgClosed K] [IsScalarTower k E K]
    (s : σ → E) (D : Derivation k E E) (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (h : P ≤ relations k s) (ample : ∀ n, ∃ b : Fin n → K, AlgebraicIndependent k b) :
    Nonempty (Lift K s D P) := by
  obtain ⟨M⟩ := exists_domainLift (original s h) D ample
  exact ⟨⟨h,M⟩⟩

/-- Unconditional choice of the enlarged field. -/
theorem lift_prime [Finite σ] [CharZero k] (s : σ → E) (D : Derivation k E E)
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime] (h : P ≤ relations k s) :
    Nonempty (Lift (Large E) s D P) := lift_prime_to s D P h (large_parameters k E)

/-- **Nongeneric physical jet to a minimal generic component**. Only old
position equations are hypotheses. The tangent is the actual given field
derivation. For the resulting `S`, use `S.minimal`, `S.reads_coord` and
`S.reads_polynomial`. Original degree bounds are unchanged. -/
theorem exists_minimal_lift [Finite σ] [CharZero k] (s : σ → E) (D : Derivation k E E)
    (f : ι → MvPolynomial σ k) (hf : ∀ i, aeval s (f i) = 0) :
    ∃ P, (Ideal.span (Set.range f)).IsMinimalPrime P ∧ Nonempty (Lift (Large E) s D P) := by
  have : (relations k s).IsPrime := RingHom.ker_isPrime _
  have h : Ideal.span (Set.range f) ≤ relations k s := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hf i)
  obtain ⟨P,hP,hPs⟩ := Ideal.exists_minimalPrimes_le h
  have := hP.isPrime
  exact ⟨P,hP,lift_prime s D P hPs⟩

end
end Audit104.JetDeform
