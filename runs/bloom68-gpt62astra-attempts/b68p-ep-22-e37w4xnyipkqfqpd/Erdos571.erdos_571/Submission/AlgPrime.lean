import Submission.AlgGraph

/-! Uniform polynomial dependence on a system of incidence equations, by
separating an ideal from a multiplicative set with a prime ideal. -/
namespace E571.Alg
open Function MvPolynomial
universe u

/-- If the distinguished functions on an incidence ring are dependent at every
field point, there is a *single* nonzero relation in the defining ideal. -/
theorem eliminate {R Y : Type*} [Field R] {A : Type u} [CommRing A] [Algebra R A]
    (B : Ideal A) (x : Y → A)
    (h : ∀ (K : Type u) [Field K] [Algebra R K] (f : A →ₐ[R] K),
      B ≤ RingHom.ker f → ¬ AlgebraicIndependent R (f ∘ x)) :
    ∃ p : MvPolynomial Y R, p ≠ 0 ∧ aeval x p ∈ B := by
  classical
  by_contra! H
  let S := (nonZeroDivisors (MvPolynomial Y R)).map (aeval x).toRingHom.toMonoidHom
  have disj : Disjoint (B : Set A) (S : Set A) := by
    apply Set.disjoint_left.mpr
    rintro _ hb ⟨p,hp,rfl⟩
    exact H p (mem_nonZeroDivisors_iff_ne_zero.mp hp) hb
  obtain ⟨b,hb,hBb,hbS⟩ := B.exists_le_prime_disjoint S disj
  have : b.IsPrime := hb
  let K := FractionRing (A ⧸ b)
  let f : A →ₐ[R] K := (IsScalarTower.toAlgHom R (A ⧸ b) K).comp (Ideal.Quotient.mkₐ R b)
  have hf (a : A) : f a = 0 ↔ a ∈ b := by
    change algebraMap (A ⧸ b) K (Ideal.Quotient.mk b a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  apply h K f (fun a ha => (hf a).mpr (hBb ha))
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hn
  have hfp : f (aeval x p) = 0 := by rw [comp_aeval_apply]; exact hp
  exact Set.disjoint_left.mp hbS ((hf _).mp hfp) ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hn,rfl⟩

end E571.Alg
