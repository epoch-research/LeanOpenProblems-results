import FormalConjecturesUtil

/-!
# Pivots for a finite family of independent functions

Only the row index is required to be finite. The columns of a row-independent matrix span
its entire column space `R → K`: a functional annihilating the columns would give a row
relation. Thus one can select a basis among the columns. We also give pointwise row-basis
coordinates for a submodule of `I → K`, without assuming that `I` is finite.
-/

namespace Erdos101.UniversalPivots

variable {K R I : Type*} [Field K]

/-- Row independence implies that the columns span all of `R → K`, even for infinite `I`. -/
theorem span_cols_eq_top [Finite R] (q : Matrix R I K)
    (hq : LinearIndependent K (fun j => q j)) :
    Submodule.span K (Set.range q.col) = ⊤ := by
  classical
  let := Fintype.ofFinite R
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  obtain ⟨x, rfl⟩ := (dotProductEquiv K R).surjective φ
  apply (dotProductEquiv K R).map_eq_zero_iff.mpr
  apply (Matrix.vecMul_injective_iff (M := q)).2 hq
  simp only [Matrix.zero_vecMul]
  funext i
  exact (Submodule.mem_dualAnnihilator _).mp hφ (q.col i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Independent rows have a square nonsingular block obtained solely by selecting columns. -/
theorem exists_pivots [Fintype R] [DecidableEq R] (q : Matrix R I K)
    (hq : LinearIndependent K (fun j => q j)) :
    ∃ p : R → I, (q.submatrix id p).det ≠ 0 := by
  obtain ⟨κ, a, _, hs, hi⟩ := exists_linearIndependent' K q.col
  let b : Module.Basis κ K (R → K) := Module.Basis.mk hi (hs.trans (span_cols_eq_top q hq)).ge
  let e := (Pi.basisFun K R).indexEquiv b
  refine ⟨a ∘ e, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact hi.comp e e.injective

section RowBasis

variable {Y : Submodule K (I → K)}

/-- The matrix whose rows are the given basis, viewed as functions on `I`. -/
noncomputable def basisRows (b : Module.Basis R K Y) : Matrix R I K :=
  Matrix.of fun j => (b j : I → K)

@[simp] theorem basisRows_apply (b : Module.Basis R K Y) (j : R) (i : I) :
    basisRows b j i = (b j : I → K) i := rfl

theorem basisRows_mem (b : Module.Basis R K Y) (j : R) : basisRows b j ∈ Y := (b j).property

/-- The inclusion of `Y` into the function space preserves independence. -/
theorem basisRows_linearIndependent (b : Module.Basis R K Y) :
    LinearIndependent K (fun j => basisRows b j) :=
  b.linearIndependent.map' Y.subtype Y.ker_subtype

/-- Evaluate the finite basis reconstruction at an arbitrary column. -/
theorem basisRows_repr_apply [Fintype R] (b : Module.Basis R K Y) (z : Y) (i : I) :
    (z : I → K) i = ∑ j, b.repr z j * basisRows b j i := by
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, basisRows_apply] using
    congrArg (fun y : Y => (y : I → K) i) (b.sum_repr z).symm

/-- For an ambient function known to lie in `Y`, a single row of coefficients works at every
column. In particular, take `b := Module.finBasis K Y` when `Y` is finite-dimensional. -/
theorem basisRows_exists_coeffs [Fintype R] (b : Module.Basis R K Y) {z : I → K} (hz : z ∈ Y) :
    ∃ c : R → K, ∀ i, z i = ∑ j, c j * basisRows b j i :=
  ⟨b.repr ⟨z, hz⟩, basisRows_repr_apply b ⟨z, hz⟩⟩

/-- In particular, any finite row basis admits a nonsingular pivot block. -/
theorem basisRows_exists_pivots [Fintype R] [DecidableEq R] (b : Module.Basis R K Y) :
    ∃ p : R → I, ((basisRows b).submatrix id p).det ≠ 0 :=
  exists_pivots (basisRows b) (basisRows_linearIndependent b)

end RowBasis

end Erdos101.UniversalPivots
