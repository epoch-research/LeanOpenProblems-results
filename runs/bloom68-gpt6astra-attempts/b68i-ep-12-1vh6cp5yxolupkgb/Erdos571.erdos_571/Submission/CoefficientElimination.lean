import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Coefficient elimination for the polynomial-graph lower bound

The argument uses rank-nullity, not a supplied choice of pivot columns. The public
interface uses `Type 0` fields and finite index types; no characteristic assumption
is needed. Bounds on transcendence degree are cardinal inequalities with natural RHS,
as in `TuranLower.PolynomialEscape.configurationField`.

## Public interface

The main signatures below are provided for downstream graph development.
`c` is indexed by a product, so no flattening of polynomial coefficients is needed.
`Matrix.mulVecLin` is Mathlib's linear map `(ι → E) →ₗ[E] (ρ → E)`.

```
namespace TuranLower.CoefficientElimination
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {β ι ρ ν : Type} [Fintype β] [Fintype ι] [Fintype ρ] [Fintype ν]

theorem trdeg_adjoin_coefficients_le
    (E : IntermediateField k K) (c : β × ι → K) (A : Matrix ρ ι E)
    (hA : Function.Surjective A.mulVecLin)
    (hc : ∀ b r, ∑ j, (A r j : K) * c (b, j) = 0) :
    Algebra.trdeg k ↥(E ⊔ IntermediateField.adjoin k (Set.range c)) ≤
      Algebra.trdeg k E + (Fintype.card β * (Fintype.card ι - Fintype.card ρ) : ℕ)

theorem trdeg_le_of_le_adjoin_coefficients
    (E F : IntermediateField k K) (c : β × ι → K) (A : Matrix ρ ι E)
    (hA : Function.Surjective A.mulVecLin)
    (hc : ∀ b r, ∑ j, (A r j : K) * c (b, j) = 0)
    (hF : F ≤ E ⊔ IntermediateField.adjoin k (Set.range c))
    {N : ℕ} (hE : Algebra.trdeg k E ≤ N) :
    Algebra.trdeg k F ≤ (N + Fintype.card β * (Fintype.card ι - Fintype.card ρ) : ℕ)

theorem trdeg_adjoin_union_coefficients_le
    (z : ν → K) (c : β × ι → K)
    (A : Matrix ρ ι (IntermediateField.adjoin k (Set.range z)))
    (hA : Function.Surjective A.mulVecLin)
    (hc : ∀ b r, ∑ j, (A r j : K) * c (b, j) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range z ∪ Set.range c)) ≤
      (Fintype.card ν + Fintype.card β * (Fintype.card ι - Fintype.card ρ) : ℕ)
```

In particular use `ν = Fin N`, `β = Fin a`, `ι = Fin L`, `ρ = Fin m` to get
`N + a * (L - m)`. The middle theorem only requires an inclusion of generated fields,
which avoids identifying the graph's configuration-field presentation exactly.
`trdeg_adjoin_coefficients_le_of_block_matrices` also allows different matrices in
different blocks. `exists_small_adjoin_generators` produces the small generating
family itself, rather than just its transcendence-degree consequence.
-/

set_option backward.isDefEq.respectTransparency false

namespace TuranLower.CoefficientElimination

open scoped BigOperators
open Module

section LinearAlgebra

variable {E K : Type} [Field E] [Field K] [Algebra E K]
variable {ι ρ β : Type} [Fintype ι] [Fintype ρ] [Fintype β]

/-- Independent homogeneous equations bound the dimension of the span of their
unknowns, even when the unknowns lie in a larger field. No pivot data is assumed. -/
theorem finrank_span_le_sub
    (A : Matrix ρ ι E) (c : ι → K)
    (hA : Function.Surjective A.mulVecLin)
    (hc : ∀ r, ∑ j, algebraMap E K (A r j) * c j = 0) :
    finrank E (Submodule.span E (Set.range c)) ≤ Fintype.card ι - Fintype.card ρ := by
  classical
  let f : (ι → E) →ₗ[E] K := (Pi.basisFun E ι).constr E c
  have hf : LinearMap.range f = Submodule.span E (Set.range c) :=
    (Pi.basisFun E ι).constr_range E
  have hker : Submodule.span E (Set.range A.row) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    change f (A.row r) = 0
    simpa [f, Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun,
      Algebra.smul_def, Matrix.row] using hc r
  have hrank : finrank E (Submodule.span E (Set.range A.row)) = Fintype.card ρ := by
    rw [← A.rank_eq_finrank_span_row, Matrix.rank, LinearMap.range_eq_top.mpr hA]
    simp
  have hdim := Submodule.finrank_mono hker
  rw [hrank] at hdim
  have hnull := f.finrank_range_add_finrank_ker
  rw [hf, Module.finrank_pi] at hnull
  omega

/-- Independent full-row-rank systems, one for each coefficient block, leave at most
`card β * (card ι - card ρ)` linear generators over `E`. The matrices may vary by block. -/
theorem finrank_span_blocks_le_of_block_matrices
    (A : β → Matrix ρ ι E) (c : β × ι → K)
    (hA : ∀ b, Function.Surjective (A b).mulVecLin)
    (hc : ∀ b r, ∑ j, algebraMap E K (A b r j) * c (b, j) = 0) :
    finrank E (Submodule.span E (Set.range c)) ≤
      Fintype.card β * (Fintype.card ι - Fintype.card ρ) := by
  classical
  let B : Matrix (β × ρ) (β × ι) E :=
    fun r j => if r.1 = j.1 then A r.1 r.2 j.2 else 0
  have hB : Function.Surjective B.mulVecLin := by
    intro y
    choose x hx using fun b => hA b (fun r => y (b, r))
    refine ⟨fun j => x j.1 j.2, ?_⟩
    funext r
    change (∑ j, B r j * x j.1 j.2) = y r
    simpa [B, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, ite_mul] using congrFun (hx r.1) r.2
  have hBc (r : β × ρ) :
      ∑ j, algebraMap E K (B r j) * c j = 0 := by
    simpa [B, Fintype.sum_prod_type, apply_ite, ite_mul] using hc r.1 r.2
  have h := finrank_span_le_sub B c hB hBc
  simpa [Fintype.card_prod, Nat.mul_sub] using h

/-- The common-matrix version used by polynomial evaluation: the same independent
edge equations are imposed on each coefficient block. -/
theorem finrank_span_blocks_le
    (A : Matrix ρ ι E) (c : β × ι → K)
    (hA : Function.Surjective A.mulVecLin)
    (hc : ∀ b r, ∑ j, algebraMap E K (A r j) * c (b, j) = 0) :
    finrank E (Submodule.span E (Set.range c)) ≤
      Fintype.card β * (Fintype.card ι - Fintype.card ρ) :=
  finrank_span_blocks_le_of_block_matrices (fun _ => A) c (fun _ => hA) hc

/-- A basis of a finite coefficient span is also a generating family for the field it
generates. Its size is exactly the dimension of the span. -/
theorem exists_adjoin_eq_of_span
    (c : ι → K) :
    ∃ d : Fin (finrank E (Submodule.span E (Set.range c))) → K,
      IntermediateField.adjoin E (Set.range c) = IntermediateField.adjoin E (Set.range d) := by
  classical
  let S := Submodule.span E (Set.range c)
  let : Module.Finite E S := Module.Finite.span_of_finite E (Set.finite_range c)
  let b := Module.finBasis E S
  let d : Fin (finrank E S) → K := fun i => (b i : K)
  have hspan : Submodule.span E (Set.range d) = S := by
    have h := congrArg (Submodule.map S.subtype) b.span_eq
    simpa only [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      Submodule.range_subtype, Submodule.subtype_apply, d, Function.comp_def] using h
  refine ⟨d, le_antisymm ?_ ?_⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    have hle : S ≤ (IntermediateField.adjoin E (Set.range d)).toSubmodule := by
      exact hspan.ge.trans (Submodule.span_le.mpr (IntermediateField.subset_adjoin E (Set.range d)))
    exact fun x hx => hle (Submodule.subset_span hx)
  · apply IntermediateField.adjoin_le_iff.mpr
    have hle : S ≤ (IntermediateField.adjoin E (Set.range c)).toSubmodule :=
      Submodule.span_le.mpr (IntermediateField.subset_adjoin E (Set.range c))
    rintro _ ⟨i, rfl⟩
    exact hle (b i).property

/-- The coefficient field has a generating family with the claimed size bound.
The generators need not be members of the original family: a linear basis suffices. -/
theorem exists_small_adjoin_generators
    (A : Matrix ρ ι E) (c : β × ι → K)
    (hA : Function.Surjective A.mulVecLin)
    (hc : ∀ b r, ∑ j, algebraMap E K (A r j) * c (b, j) = 0) :
    ∃ q : ℕ, q ≤ Fintype.card β * (Fintype.card ι - Fintype.card ρ) ∧
      ∃ d : Fin q → K,
        IntermediateField.adjoin E (Set.range c) =
          IntermediateField.adjoin E (Set.range d) := by
  obtain ⟨d, hd⟩ := exists_adjoin_eq_of_span (E := E) c
  exact ⟨_, finrank_span_blocks_le A c hA hc, d, hd⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- A field generated by a finite family has transcendence degree at most the
number of entries. This is a bound for an intermediate *field*, not just an algebra. -/
theorem trdeg_adjoin_range_le (x : ι → K) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) ≤ Fintype.card ι := by
  calc
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) =
        Algebra.trdeg E (Algebra.adjoin E (Set.range x)) := by
      simpa only [trdeg_eq_zero, add_zero] using
        (trdeg_add_eq E (Algebra.adjoin E (Set.range x))
          (A := IntermediateField.adjoin E (Set.range x))).symm
    _ ≤ Fintype.card ι := by
      rw [Algebra.adjoin_range_eq_range_aeval E x]
      have h := trdeg_le_of_surjective (MvPolynomial.aeval (R := E) x).rangeRestrict
        (MvPolynomial.aeval (R := E) x).rangeRestrict_surjective
      simpa using h

/-- Linear dimension bounds the transcendence degree of the coefficient field. -/
theorem trdeg_adjoin_le_finrank_span (c : ι → K) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range c)) ≤
      finrank E (Submodule.span E (Set.range c)) := by
  obtain ⟨d, hd⟩ := exists_adjoin_eq_of_span (E := E) c
  rw [hd]
  simpa using trdeg_adjoin_range_le (E := E) d

end LinearAlgebra

section TranscendenceDegree

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {β ι ρ ν : Type} [Fintype β] [Fintype ι] [Fintype ρ] [Fintype ν]

/-- Coefficient elimination with a possibly different full-row-rank matrix in
each block. This is the most general block-matrix transcendence bound. -/
theorem trdeg_adjoin_coefficients_le_of_block_matrices
    (E : IntermediateField k K) (c : β × ι → K) (A : β → Matrix ρ ι E)
    (hA : ∀ b, Function.Surjective (A b).mulVecLin)
    (hc : ∀ b r, ∑ j, (A b r j : K) * c (b, j) = 0) :
    Algebra.trdeg k ↥(E ⊔ IntermediateField.adjoin k (Set.range c)) ≤
      Algebra.trdeg k E + (Fintype.card β * (Fintype.card ι - Fintype.card ρ) : ℕ) := by
  have hrel : Algebra.trdeg E (IntermediateField.adjoin E (Set.range c)) ≤
      (Fintype.card β * (Fintype.card ι - Fintype.card ρ) : ℕ) := by
    refine (trdeg_adjoin_le_finrank_span (E := E) c).trans ?_
    exact_mod_cast finrank_span_blocks_le_of_block_matrices A c hA hc
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup]
  change Algebra.trdeg k (IntermediateField.adjoin E (Set.range c)) ≤ _
  rw [← trdeg_add_eq k E (A := IntermediateField.adjoin E (Set.range c))]
  exact add_le_add le_rfl hrel

/-- **Coefficient elimination.** Over the vertex-coordinate field `E`, each of the
`card β` coefficient blocks satisfies `card ρ` independent homogeneous equations.
Adjoining all coefficients therefore increases transcendence degree by at most
`card β * (card ι - card ρ)`. -/
theorem trdeg_adjoin_coefficients_le
    (E : IntermediateField k K) (c : β × ι → K) (A : Matrix ρ ι E)
    (hA : Function.Surjective A.mulVecLin)
    (hc : ∀ b r, ∑ j, (A r j : K) * c (b, j) = 0) :
    Algebra.trdeg k ↥(E ⊔ IntermediateField.adjoin k (Set.range c)) ≤
      Algebra.trdeg k E + (Fintype.card β * (Fintype.card ι - Fintype.card ρ) : ℕ) :=
  trdeg_adjoin_coefficients_le_of_block_matrices E c (fun _ => A) (fun _ => hA) hc

/-- A flexible configuration-field version: only inclusion in the field generated by
`E` and the coefficients is required. The bound is a cardinal cast of a natural number. -/
theorem trdeg_le_of_le_adjoin_coefficients
    (E F : IntermediateField k K) (c : β × ι → K) (A : Matrix ρ ι E)
    (hA : Function.Surjective A.mulVecLin)
    (hc : ∀ b r, ∑ j, (A r j : K) * c (b, j) = 0)
    (hF : F ≤ E ⊔ IntermediateField.adjoin k (Set.range c))
    {N : ℕ} (hE : Algebra.trdeg k E ≤ N) :
    Algebra.trdeg k F ≤ (N + Fintype.card β * (Fintype.card ι - Fintype.card ρ) : ℕ) := by
  have hmono := trdeg_le_of_injective (IntermediateField.inclusion hF)
    (IntermediateField.inclusion_injective hF)
  refine (hmono.trans (trdeg_adjoin_coefficients_le E c A hA hc)).trans ?_
  simpa only [Nat.cast_add] using
    add_le_add hE (le_refl ((Fintype.card β * (Fintype.card ι - Fintype.card ρ) : ℕ) : Cardinal))

/-- With `ν = Fin N`, `β = Fin a`, `ι = Fin L`, `ρ = Fin m`, this is the bound
`trdeg k k(z,c) ≤ N + a * (L - m)` needed in §5.2 of the lower-bound argument. -/
theorem trdeg_adjoin_union_coefficients_le
    (z : ν → K) (c : β × ι → K)
    (A : Matrix ρ ι (IntermediateField.adjoin k (Set.range z)))
    (hA : Function.Surjective A.mulVecLin)
    (hc : ∀ b r, ∑ j, (A r j : K) * c (b, j) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range z ∪ Set.range c)) ≤
      (Fintype.card ν + Fintype.card β * (Fintype.card ι - Fintype.card ρ) : ℕ) := by
  rw [IntermediateField.adjoin_union]
  exact trdeg_le_of_le_adjoin_coefficients _ _ c A hA hc le_rfl
    (trdeg_adjoin_range_le (E := k) z)

/-- The explicit natural-number-indexed form of coefficient elimination. -/
theorem trdeg_adjoin_union_coefficients_le_fin
    {N a L m : ℕ} (z : Fin N → K) (c : Fin a × Fin L → K)
    (A : Matrix (Fin m) (Fin L) (IntermediateField.adjoin k (Set.range z)))
    (hA : Function.Surjective A.mulVecLin)
    (hc : ∀ b r, ∑ j, (A r j : K) * c (b, j) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range z ∪ Set.range c)) ≤
      (N + a * (L - m) : ℕ) := by
  simpa using trdeg_adjoin_union_coefficients_le z c A hA hc

end TranscendenceDegree

end TuranLower.CoefficientElimination
