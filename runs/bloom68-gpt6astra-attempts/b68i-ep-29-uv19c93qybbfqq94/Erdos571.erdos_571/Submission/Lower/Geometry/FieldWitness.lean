import Mathlib

/-!
# Field witnesses for constructible conditions

Two field-valued homomorphisms with the same kernel can be amalgamated.  Together
with the Nullstellensatz this lets us turn prime-spectrum witnesses into actual
points of an algebraically closed field.  No quantifier-elimination assumption
is used.
-/

noncomputable section

namespace Submission.Lower.Geometry

open TensorProduct MvPolynomial

universe u v w

/-- Amalgamation over a ring, provided the two maps have the same kernel. -/
theorem amalgamate {R : Type u} {K : Type v} {L : Type w}
    [CommRing R] [Field K] [Field L]
    (f : R →+* K) (g : R →+* L) (hker : RingHom.ker f = RingHom.ker g) :
    ∃ (M : Type (max v w)) (_ : Field M) (i : K →+* M) (j : L →+* M),
      i.comp f = j.comp g := by
  let p := RingHom.ker f
  let : p.IsPrime := RingHom.ker_isPrime f
  let f' : p.ResidueField →+* K := Ideal.ResidueField.lift p f le_rfl (by
    intro r hr
    exact isUnit_iff_ne_zero.mpr hr)
  let g' : p.ResidueField →+* L := Ideal.ResidueField.lift p g hker.le (by
    intro r hr
    apply isUnit_iff_ne_zero.mpr
    change r ∉ p at hr
    intro h
    exact hr (hker.ge h))
  let : Algebra p.ResidueField K := f'.toAlgebra
  let : Algebra p.ResidueField L := g'.toAlgebra
  let A := K ⊗[p.ResidueField] L
  have : Nontrivial A := inferInstance
  let q : PrimeSpectrum A := Classical.arbitrary _
  let M := q.asIdeal.ResidueField
  let i : K →+* M := (algebraMap A M).comp (algebraMap K A)
  let j : L →+* M := (algebraMap A M).comp
    (Algebra.TensorProduct.includeRight : L →ₐ[p.ResidueField] A).toRingHom
  refine ⟨M, inferInstance, i, j, ?_⟩
  ext r
  change algebraMap A M (f r ⊗ₜ[p.ResidueField] (1 : L)) =
    algebraMap A M ((1 : K) ⊗ₜ[p.ResidueField] g r)
  have hf : f' (algebraMap R p.ResidueField r) = f r := by
    exact Ideal.ResidueField.lift_algebraMap p f _ _ r
  have hg : g' (algebraMap R p.ResidueField r) = g r := by
    exact Ideal.ResidueField.lift_algebraMap p g _ _ r
  rw [← hf, ← hg]
  exact congrArg (algebraMap A M) (by
    simpa only [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]
      using (TensorProduct.smul_tmul (algebraMap R p.ResidueField r)
        (1 : K) (1 : L)))

/-- A polynomial equation/inequation condition over an algebraically closed
field which has a solution in an extension already has a solution in the field.
The equations may be an arbitrary set; only the variable type must be finite. -/
theorem exists_point_of_extension {K L σ : Type*}
    [Field K] [IsAlgClosed K] [Field L] [Finite σ]
    (i : K →+* L) (f : MvPolynomial σ K) (s : Set (MvPolynomial σ K))
    (x : σ → L) (hf : eval₂ i x f ≠ 0)
    (hs : ∀ g ∈ s, eval₂ i x g = 0) :
    ∃ y : σ → K, eval y f ≠ 0 ∧ ∀ g ∈ s, eval y g = 0 := by
  classical
  let I := Ideal.span s
  have hI : I ≤ RingHom.ker (eval₂Hom i x) := Ideal.span_le.mpr hs
  have hfI : f ∉ I.radical := by
    intro h
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h
    have he := hI hn
    change eval₂Hom i x (f ^ n) = 0 at he
    rw [map_pow] at he
    exact hf (eq_zero_of_pow_eq_zero he)
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I] at hfI
  simp only [mem_vanishingIdeal_iff, not_forall] at hfI
  obtain ⟨y, hy, hfy⟩ := hfI
  refine ⟨y, ?_, ?_⟩
  · simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hfy
  · intro g hg
    have := hy g (Ideal.subset_span hg)
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using this

end Submission.Lower.Geometry
