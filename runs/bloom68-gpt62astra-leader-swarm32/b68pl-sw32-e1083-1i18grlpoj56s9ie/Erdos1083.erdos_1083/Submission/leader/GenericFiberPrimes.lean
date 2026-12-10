import Mathlib

/-!
# Persistence of isolated components in a geometric generic fiber

Pass first to a parameter fraction field and then to an algebraic closure.
In both maps contraction is strict on comparable primes, so any upper prime
contracting to a minimal prime of the equations remains a minimal prime.
-/

namespace Erdos1083.GenericFiber

noncomputable section

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

/-- Maps for which distinct comparable primes cannot have equal contractions. -/
def StrictOnPrimes (f : R →+* A) : Prop :=
  ∀ {p q : Ideal A}, p.IsPrime → q.IsPrime → p < q → p.comap f < q.comap f

theorem StrictOnPrimes.comp {f : R →+* A} {g : A →+* B}
    (hg : StrictOnPrimes g) (hf : StrictOnPrimes f) : StrictOnPrimes (g.comp f) := by
  intro p q hp hq hlt
  have : p.IsPrime := hp
  have : q.IsPrime := hq
  simpa only [Ideal.comap_comap] using hf (p := p.comap g) (q := q.comap g)
    (Ideal.IsPrime.comap g) (Ideal.IsPrime.comap g) (hg hp hq hlt)

theorem strictOnPrimes_of_integral [Algebra R A] [Algebra.IsIntegral R A] :
    StrictOnPrimes (algebraMap R A) := by
  intro p q hp _ hlt
  have : p.IsPrime := hp
  exact Ideal.IsIntegral.comap_lt_comap hlt

theorem strictOnPrimes_of_localization (M : Submonoid R) [Algebra R A] [IsLocalization M A] :
    StrictOnPrimes (algebraMap R A) := by
  intro p q _ _ hlt
  exact lt_of_le_not_ge (Ideal.comap_mono hlt.le)
    (fun h ↦ hlt.not_ge ((IsLocalization.under_le_under_iff M A).mp h))

theorem StrictOnPrimes.mem_minimalPrimes_map {f : R →+* A} (hf : StrictOnPrimes f)
    {I : Ideal R} {Q : Ideal A} (hQ : Q.IsPrime) (h : Q.comap f ∈ I.minimalPrimes) :
    Q ∈ (I.map f).minimalPrimes := by
  refine ⟨⟨hQ, Ideal.map_le_iff_le_comap.mpr h.le⟩, ?_⟩
  rintro J ⟨hJ,hIJ⟩ hj
  by_contra hq
  have hlt := hf hJ hQ (lt_of_le_not_ge hj hq)
  have : J.IsPrime := hJ
  exact hlt.not_ge (h.2 ⟨Ideal.IsPrime.comap f, Ideal.map_le_iff_le_comap.mp hIJ⟩ hlt.le)

open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Scalar extension of polynomials from the base ring to a parameter
localization, and then to an integral coefficient extension. -/
theorem strictOnPrimes_polynomial_generic {σ : Type*} (M : Submonoid R)
    [Algebra R A] [IsLocalization M A] [Algebra A B] [Algebra.IsIntegral A B] :
    StrictOnPrimes (map (σ := σ) ((algebraMap A B).comp (algebraMap R A))) := by
  have hloc : StrictOnPrimes (algebraMap (MvPolynomial σ R) (MvPolynomial σ A)) :=
    strictOnPrimes_of_localization (M.map C)
  have hgin : StrictOnPrimes (algebraMap (MvPolynomial σ A) (MvPolynomial σ B)) :=
    strictOnPrimes_of_integral
  have he : (algebraMap (MvPolynomial σ A) (MvPolynomial σ B)).comp
      (algebraMap (MvPolynomial σ R) (MvPolynomial σ A)) =
      map (σ := σ) ((algebraMap A B).comp (algebraMap R A)) := by
    apply RingHom.ext; intro p
    simp only [RingHom.comp_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_map]
  rw [← he]
  intro p q hp hq hpq
  exact StrictOnPrimes.comp hgin hloc hp hq hpq

section Conjugates

variable {σ F L Ω : Type*} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω]

/-- Evaluating at any conjugate fiber tuple yields exactly the same contracted ideal. -/
theorem comap_conjugate_vanishingIdeal (b : R →+* F) (x : σ → L) (e : L →ₐ[F] Ω) :
    (vanishingIdeal Ω {e ∘ x}).comap (map ((algebraMap F Ω).comp b)) =
      RingHom.ker (eval₂Hom ((algebraMap F L).comp b) x) := by
  have he : e.toRingHom.comp ((algebraMap F L).comp b) = (algebraMap F Ω).comp b := by
    apply RingHom.ext; intro z; exact e.commutes _
  ext p
  rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, aeval_eq_eval, eval_map]
  change eval₂Hom ((algebraMap F Ω).comp b) (e ∘ x) p = 0 ↔ _
  have hh := map_eval₂Hom ((algebraMap F L).comp b) x e.toRingHom p
  rw [he] at hh
  change eval₂Hom ((algebraMap F Ω).comp b) (fun i ↦ e.toRingHom (x i)) p = 0 ↔
    eval₂Hom ((algebraMap F L).comp b) x p = 0
  rw [← hh]
  exact map_eq_zero_iff e.toRingHom e.injective

/-- For a localized parameter ring and algebraically extended coefficient
field, every conjugate of a component's generic tuple defines an isolated
point of the specialized polynomial system (in minimal-prime form). -/
theorem conjugate_point_minimalPrime (M : Submonoid R) [Algebra R F] [IsLocalization M F]
    [Algebra.IsIntegral F Ω] (x : σ → L) {I : Ideal (MvPolynomial σ R)}
    (hx : RingHom.ker (eval₂Hom ((algebraMap F L).comp (algebraMap R F)) x) ∈ I.minimalPrimes)
    (e : L →ₐ[F] Ω) :
    vanishingIdeal Ω {e ∘ x} ∈
      (I.map (map ((algebraMap F Ω).comp (algebraMap R F)))).minimalPrimes := by
  apply StrictOnPrimes.mem_minimalPrimes_map
    (strictOnPrimes_polynomial_generic (A := F) (B := Ω) M) inferInstance
  rwa [comap_conjugate_vanishingIdeal]

end Conjugates

end

end Erdos1083.GenericFiber
