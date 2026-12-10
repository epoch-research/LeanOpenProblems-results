import Mathlib
set_option autoImplicit false
namespace Erdos104.RootSpecialization
open Polynomial
variable {R S K : Type*} [CommRing R] [CommRing S] [Algebra R S] [Field K] [IsAlgClosed K]
theorem exists_extend [Algebra.IsIntegral R S] (f : R →+* K)
    (h : RingHom.ker (algebraMap R S) ≤ RingHom.ker f) :
    ∃ g : S →+* K, g.comp (algebraMap R S) = f := by
  let : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f)
    (⊥ : Ideal S) h
  let : Q.LiesOver (RingHom.ker f) := ⟨hc.symm⟩
  let : Algebra (R ⧸ RingHom.ker f) K := f.kerLift.toAlgebra
  let : Module.IsTorsionFree (R ⧸ RingHom.ker f) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
  have : Module.IsTorsionFree (R ⧸ RingHom.ker f) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FaithfulSMul.algebraMap_injective _ _)
  let g : S ⧸ Q →ₐ[R ⧸ RingHom.ker f] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun r =>
    g.commutes (Ideal.Quotient.mk _ r)⟩
variable {L : Type*} [Field L] [Algebra R L]
theorem splits_integralClosure (p : R[X]) (hm : p.Monic)
    (hs : (p.map (algebraMap R L)).Splits) :
    (p.map (algebraMap R (integralClosure R L))).Splits := by
  let T := integralClosure R L
  let j := T.val.toRingHom
  have hj : (p.map (algebraMap R T)).map j = p.map (algebraMap R L) := by
    rw [map_map]; rfl
  apply Polynomial.Splits.of_splits_map_of_injective (i := j) Subtype.val_injective (hj ▸ hs)
  rw [hj]
  intro a ha
  have he := (Polynomial.mem_roots'.mp ha).2
  exact ⟨⟨a, ⟨p, hm, by simpa only [Polynomial.IsRoot.def, eval_map_algebraMap, aeval_def] using he⟩⟩, rfl⟩
theorem exists_specialization (f : R →+* K) (L : Type*) [Field L] [Algebra R L]
    [FaithfulSMul R L] :
    ∃ g : integralClosure R L →+* K, g.comp (algebraMap R _) = f ∧
      ∀ p : R[X], p.Monic → (p.map (algebraMap R L)).Splits →
        (p.map f).roots = (p.map (algebraMap R (integralClosure R L))).roots.map g := by
  let T := integralClosure R L
  have hj : Function.Injective (algebraMap R T) :=
    fun _ _ e => FaithfulSMul.algebraMap_injective R L (congrArg Subtype.val e)
  obtain ⟨g, hg⟩ := exists_extend (S := T) f ((RingHom.injective_iff_ker_eq_bot _).mp hj ▸ bot_le)
  refine ⟨g, hg, fun p hm hs => ?_⟩
  have h := (splits_integralClosure p hm hs).roots_map_of_ne_zero (φ := g) (by
    rw [map_map, hg]; exact (hm.map f).ne_zero)
  rwa [map_map, hg] at h
variable {ι : Type*}
noncomputable def readout {A : Type*} [CommRing A] (f : R →+* A) (y : ι → A)
    (v : ι → R[X]) (H : MvPolynomial ι R) : A :=
  MvPolynomial.eval₂ f (fun i => (v i).eval₂ f (y i)) H
end Erdos104.RootSpecialization
