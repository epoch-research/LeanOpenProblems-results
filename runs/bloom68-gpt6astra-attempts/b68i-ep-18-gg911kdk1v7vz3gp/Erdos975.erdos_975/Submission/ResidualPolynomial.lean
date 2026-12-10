import Submission.RootNumberField

/-!
# An irreducible polynomial for a lower-degree polynomial value

For an irreducible integer polynomial `f` and a nonconstant integer polynomial
`g` of smaller degree, there is an irreducible integer polynomial `h` of degree
at least two such that `f ∣ h.comp g`. In particular, `h` has no integer zero.

We use the canonical root `α` in `RootNumberField.K f` and the rational minimal
polynomial of `g(α)`. Clearing its denominators and taking the primitive part
gives `h`; Gauss's lemma lifts the composition divisibility back to `ℤ[X]`.
The strict degree inequality shows that `g(α)` is not rational, since otherwise
`g - C b` would be a nonzero polynomial of smaller degree vanishing at `α`.

This construction is independent of the finite short-residual counting results.
-/

open Polynomial

namespace Erdos975

namespace ResidualPolynomial

/-- Every irreducible rational polynomial has a primitive irreducible integer
model of the same degree, associated to the original polynomial over `ℚ`.
The model is the primitive part of its denominator-clearing normalization. -/
theorem exists_primitive_integer_model (p : Polynomial ℚ) (hp : Irreducible p) :
    ∃ h : Polynomial ℤ, h.IsPrimitive ∧ Irreducible h ∧
      h.natDegree = p.natDegree ∧ Associated (h.map (Int.castRingHom ℚ)) p := by
  let P : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) p
  have hP : P ≠ 0 := by
    exact fun h0 ↦ hp.ne_zero (IsFractionRing.integerNormalization_eq_zero_iff.mp h0)
  obtain ⟨c, hc, hmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hmap
  change P.map (Int.castRingHom ℚ) = C (c : ℚ) * p at hmap
  have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hc)
  have hcontent : (P.content : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (fun h0 ↦ hP (Polynomial.content_eq_zero_iff.mp h0))
  have hPmap := congrArg (fun q : Polynomial ℤ ↦ q.map (Int.castRingHom ℚ))
    P.eq_C_content_mul_primPart
  simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom] at hPmap
  have hassoc : Associated (P.primPart.map (Int.castRingHom ℚ)) p := by
    exact (associated_unit_mul_right (P.primPart.map (Int.castRingHom ℚ))
      (C (P.content : ℚ)) (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcontent))).trans
      ((Associated.of_eq (hPmap.symm.trans hmap)).trans
        (associated_unit_mul_left _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))))
  refine ⟨P.primPart, P.isPrimitive_primPart, ?_, ?_, hassoc⟩
  · exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      P.isPrimitive_primPart).mpr (hassoc.symm.irreducible hp)
  · exact (Polynomial.natDegree_map_eq_of_injective Int.cast_injective P.primPart).symm.trans
      (Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hassoc))

/-- A nonconstant polynomial of degree below `f.natDegree` cannot have a
rational value at the distinguished root of `f`. -/
theorem aeval_alpha_not_mem_range (f g : Polynomial ℤ)
    [Fact (Irreducible (f.map (Int.castRingHom ℚ)))]
    (hg : 0 < g.natDegree) (hgf : g.natDegree < f.natDegree) :
    aeval (RootNumberField.alpha f) g ∉ (algebraMap ℚ (RootNumberField.K f)).range := by
  rintro ⟨b, hb⟩
  let q : Polynomial ℚ := g.map (Int.castRingHom ℚ) - C b
  have hqdeg : q.natDegree = g.natDegree := by
    dsimp only [q]
    rw [Polynomial.natDegree_sub_C,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hq0 : q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hqdeg ▸ hg)
  have hqroot : aeval (RootNumberField.alpha f) q = 0 := by
    dsimp only [q]
    rw [map_sub, Polynomial.aeval_C]
    exact sub_eq_zero.mpr
      ((Polynomial.aeval_map_algebraMap ℚ (RootNumberField.alpha f) g).trans hb.symm)
  have hdiv : f.map (Int.castRingHom ℚ) ∣ q := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [← AdjoinRoot.aeval_eq]
    exact hqroot
  have hle := Polynomial.natDegree_le_of_dvd hdiv hq0
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hqdeg] at hle
  exact hgf.not_ge hle

end ResidualPolynomial

/-- The residual-polynomial construction. Its nonconstant degree is in fact
at least two, because the value of `g` at a root of `f` is not rational. -/
theorem exists_residual_polynomial (f g : Polynomial ℤ) (hf : Irreducible f)
    (hg : 0 < g.natDegree) (hgf : g.natDegree < f.natDegree) :
    ∃ h : Polynomial ℤ, Irreducible h ∧ 2 ≤ h.natDegree ∧ f ∣ h.comp g := by
  have hfdeg : 0 < f.natDegree := hg.trans hgf
  let := RootNumberField.irreducibleFact f hf hfdeg
  let β : RootNumberField.K f := aeval (RootNumberField.alpha f) g
  have hβint : IsIntegral ℚ β := IsIntegral.of_finite ℚ β
  have hβdeg : 2 ≤ (minpoly ℚ β).natDegree :=
    (minpoly.two_le_natDegree_iff hβint).mpr
      (ResidualPolynomial.aeval_alpha_not_mem_range f g hg hgf)
  obtain ⟨h, _hprim, hhirr, hdeg, hassoc⟩ :=
    ResidualPolynomial.exists_primitive_integer_model (minpoly ℚ β) (minpoly.irreducible hβint)
  have hroot : aeval β h = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ β h]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hassoc.symm.dvd (minpoly.aeval ℚ β)
  refine ⟨h, hhirr, hdeg ▸ hβdeg, ?_⟩
  apply (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f (h.comp g)
    (hf.isPrimitive hfdeg.ne')).mpr
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq]
  change aeval (RootNumberField.alpha f) ((h.comp g).map (Int.castRingHom ℚ)) = 0
  exact (Polynomial.aeval_map_algebraMap ℚ (RootNumberField.alpha f) (h.comp g)).trans
    ((Polynomial.aeval_comp (RootNumberField.alpha f)).trans hroot)

/-- An irreducible integer polynomial of degree at least two has no integer
zero. No sign or positivity hypothesis on its values is required. -/
lemma irreducible_int_polynomial_eval_ne_zero (h : Polynomial ℤ)
    (hh : Irreducible h) (hdeg : 2 ≤ h.natDegree) (n : ℤ) : h.eval n ≠ 0 := by
  exact hh.not_isRoot_of_natDegree_ne_one (by omega)

/-- The residual-polynomial interface including the nonvanishing hypothesis
used in finite short-residual transfer. -/
theorem exists_residual_polynomial_with_nonvanishing (f g : Polynomial ℤ)
    (hf : Irreducible f) (hg : 0 < g.natDegree) (hgf : g.natDegree < f.natDegree) :
    ∃ h : Polynomial ℤ, Irreducible h ∧ 2 ≤ h.natDegree ∧
      f ∣ h.comp g ∧ ∀ n : ℤ, h.eval n ≠ 0 := by
  obtain ⟨h, hhirr, hdeg, hdiv⟩ := exists_residual_polynomial f g hf hg hgf
  exact ⟨h, hhirr, hdeg, hdiv, irreducible_int_polynomial_eval_ne_zero h hhirr hdeg⟩

end Erdos975
