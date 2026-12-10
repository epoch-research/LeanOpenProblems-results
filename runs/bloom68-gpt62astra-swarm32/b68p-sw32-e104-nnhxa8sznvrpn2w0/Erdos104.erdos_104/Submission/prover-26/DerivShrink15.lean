import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Smooth.Field

/-! # Extending field derivations and testing finite differential sums

Neither field extension in the tower is required to have finite transcendence degree.
-/

namespace Erdos104.Section

open KaehlerDifferential
open scoped TensorProduct

variable {k F E : Type*} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [CharZero k]

/-- A `k`-derivation on `F` extends to the ambient field `E`. -/
theorem extend_scalar_deriv (d : Derivation k F F) :
    ∃ D : Derivation k E E, ∀ t : F, D (algebraMap F E t) = algebraMap F E (d t) := by
  -- A transcendence basis of E/F is separating in characteristic zero.
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨ι, b, hb⟩ := exists_isTranscendenceBasis' F E
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range b)) E := hb.isAlgebraic_field
  have : Algebra.FormallySmooth F E := .of_algebraicIndependent_of_isSeparable hb.1
  -- By Jacobi–Zariski, E ⊗[F] Ω[F⁄k] embeds in Ω[E⁄k]: the preceding H₁ is zero.
  have hker : (mapBaseChange k F E).ker = ⊥ := by
    rw [(Algebra.H1Cotangent.exact_δ_mapBaseChange k F E).linearMap_ker_eq, LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  let f := ((Algebra.linearMap F E).comp d.liftKaehlerDifferential).liftBaseChange E
  refine ⟨(f.comp (mapBaseChange k F E).leftInverse).compDer (D k E), fun t ↦ ?_⟩
  change f ((mapBaseChange k F E).leftInverse (D k E (algebraMap F E t))) = _
  have ht := LinearMap.leftInverse_apply_of_inj hker ((1 : E) ⊗ₜ[F] D k F t)
  simp only [mapBaseChange_tmul, one_smul, map_D] at ht
  rw [ht]
  simp [f]

/-- A finite differential sum over `F` vanishes on every `k`-derivation of `F`
if its image vanishes on every `k`-derivation of `E`. -/
theorem sum_derivation_descend {ι : Type*} (s : Finset ι) (a z : ι → F)
    (h : ∀ D : Derivation k E E,
      ∑ i ∈ s, algebraMap F E (a i) * D (algebraMap F E (z i)) = 0) :
    ∀ d : Derivation k F F, ∑ i ∈ s, a i * d (z i) = 0 := by
  intro d
  obtain ⟨D, hD⟩ := extend_scalar_deriv (E := E) d
  apply (algebraMap F E).injective
  simpa only [map_sum, map_mul, map_zero, hD] using h D

end Erdos104.Section
