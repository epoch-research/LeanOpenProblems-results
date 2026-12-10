import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite jets over the constant field of a derivation

If the constants of a derivation `D` on `F` are the image of `k`, then the
Wronskian matrix of `d` elements linearly independent over `k` is invertible:
one needs exactly the rows of orders `0, …, d - 1`. No characteristic
assumption is needed. The statements also apply to an empty family.
-/

namespace Erdos104.FFWronskian

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (D : Derivation k F F)

/-- The square jet matrix: rows are derivative orders, columns are functions. -/
def jetMatrix {d : ℕ} (w : Fin d → F) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun j i => D^[j.val] (w i)

@[simp] theorem jetMatrix_apply {d : ℕ} (w : Fin d → F) (j i : Fin d) :
    jetMatrix D w j i = D^[j.val] (w i) := rfl

variable (hd : ∀ x : F, D x = 0 ↔ x ∈ Set.range (algebraMap k F))
include hd

/-- A relation annihilating all `d` jet rows has zero coefficients. In the
induction step, normalize the zeroth coefficient to one when it is nonzero.
Differentiating the relation and subtracting the next row gives a relation
for the derivatives of the coefficients, whose zeroth coefficient vanishes. -/
private theorem relation_eq_zero {d : ℕ} {w : Fin d → F} (hw : LinearIndependent k w)
    (a : Fin d → F) (ha : ∀ j < d, ∑ i, D^[j] (w i) * a i = 0) : ∀ i, a i = 0 := by
  induction d with
  | zero => exact fun i => i.elim0
  | succ d ih =>
    have tail (v : Fin (d + 1) → F) (h0 : v 0 = 0)
        (hv : ∀ j < d, ∑ i, D^[j] (w i) * v i = 0) : ∀ i, v i = 0 := by
      refine Fin.cases h0 ?_
      apply ih (hw.comp Fin.succ (Fin.succ_injective d)) (fun i => v i.succ)
      intro j hj
      simpa only [Fin.sum_univ_succ, h0, mul_zero, zero_add, Function.comp_apply] using hv j hj
    by_cases ha0 : a 0 = 0
    · exact tail a ha0 fun j hj => ha j (Nat.lt_succ_of_lt hj)
    let b : Fin (d + 1) → F := fun i => a i * (a 0)⁻¹
    have hb0 : b 0 = 1 := mul_inv_cancel₀ ha0
    have hb (j : ℕ) (hj : j < d + 1) : ∑ i, D^[j] (w i) * b i = 0 := by
      simp only [b, ← mul_assoc, ← Finset.sum_mul, ha j hj, zero_mul]
    have hDb : ∀ i, D (b i) = 0 := by
      apply tail (fun i => D (b i)) (by rw [hb0, D.map_one_eq_zero])
      intro j hj
      have h := congrArg (fun x : F => D x) (hb j (Nat.lt_succ_of_lt hj))
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, map_zero] at h
      have hnext : ∑ i, b i * D (D^[j] (w i)) = 0 := by
        simpa only [Function.iterate_succ_apply', mul_comm] using hb (j + 1) (Nat.succ_lt_succ hj)
      simpa only [hnext, add_zero] using h
    choose c hc using fun i => (hd (b i)).mp (hDb i)
    have hz : ∑ i, c i • w i = 0 := by
      simpa only [Algebra.smul_def, hc, Function.iterate_zero_apply, mul_comm] using
        hb 0 (Nat.zero_lt_succ d)
    have hc0 := Fintype.linearIndependent_iff.mp hw c hz 0
    exact (one_ne_zero (by rw [← hb0, ← hc 0, hc0, map_zero])).elim

/-- The square Wronskian of a family independent over the constants is nonzero. -/
theorem det_jetMatrix_ne_zero {d : ℕ} {w : Fin d → F} (hw : LinearIndependent k w) :
    (jetMatrix D w).det ≠ 0 := by
  intro h
  obtain ⟨a, hne, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  exact hne <| funext <| relation_eq_zero D hd hw a fun j hj => congrFun ha ⟨j, hj⟩

/-- The rows of orders strictly below `d` span the whole `F`-vector space `F^d`. -/
theorem span_jet_rows_eq_top {d : ℕ} {w : Fin d → F} (hw : LinearIndependent k w) :
    Submodule.span F (Set.range (fun j : Fin d => fun i => D^[j.val] (w i))) = ⊤ := by
  have h := Matrix.linearIndependent_rows_of_det_ne_zero (det_jetMatrix_ne_zero D hd hw)
  exact h.span_eq_top_of_card_eq_finrank' (by simp)

variable {Ω : Type*} [CommRing Ω] [Algebra k Ω]

/-- Every `k`-linear functional into `Ω`, restricted to the span of `w`, is a
combination of the first `d` jets evaluated under `σ₀`. In particular, `Ω`
need not be a field: invertibility is preserved by applying `σ₀` entrywise. -/
theorem exists_coeff_on_span_linear {d : ℕ} {w : Fin d → F} (hw : LinearIndependent k w)
    (σ₀ : F →ₐ[k] Ω) (L : F →ₗ[k] Ω) :
    ∃ c : Fin d → Ω, ∀ u ∈ Submodule.span k (Set.range w),
      L u = ∑ j, c j * σ₀ (D^[j.val] u) := by
  have hunit : IsUnit (jetMatrix D w) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (det_jetMatrix_ne_zero D hd hw).isUnit
  obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr (hunit.map σ₀.mapMatrix)
    (fun i => L (w i))
  let φ : F →ₗ[k] Ω := ∑ j : Fin d, c j • (σ₀.toLinearMap.comp (D.toLinearMap ^ j.val))
  have hφ (u : F) : φ u = ∑ j, c j * σ₀ (D^[j.val] u) := by
    simp [φ, LinearMap.sum_apply, Module.End.pow_apply]
  have heq : Set.EqOn L φ (Set.range w) := by
    rintro _ ⟨i, rfl⟩
    rw [hφ]
    exact (congrFun hc i).symm
  exact ⟨c, fun u hu => (LinearMap.eqOn_span heq hu).trans (hφ u)⟩

/-- Interpolate `σ₁` on the given span by jets under `σ₀`, with the bound `N = d`. -/
theorem exists_coeff_on_span {d : ℕ} {w : Fin d → F} (hw : LinearIndependent k w)
    (σ₀ σ₁ : F →ₐ[k] Ω) :
    ∃ c : Fin d → Ω, ∀ u ∈ Submodule.span k (Set.range w),
      σ₁ u = ∑ j, c j * σ₀ (D^[j.val] u) :=
  exists_coeff_on_span_linear D hd hw σ₀ σ₁.toLinearMap

/-- Existential-order form of `exists_coeff_on_span`. -/
theorem exists_interpolation_on_span {d : ℕ} {w : Fin d → F} (hw : LinearIndependent k w)
    (σ₀ σ₁ : F →ₐ[k] Ω) :
    ∃ N : ℕ, ∃ c : Fin N → Ω, ∀ u ∈ Submodule.span k (Set.range w),
      σ₁ u = ∑ j, c j * σ₀ (D^[j.val] u) :=
  ⟨d, exists_coeff_on_span D hd hw σ₀ σ₁⟩

/-- Basis-free form on a fixed finite-dimensional subspace. The jet count is
`finrank k W`; in particular the empty sum suffices for `W = ⊥`. -/
theorem exists_coeff_on_submodule (W : Submodule k F) [FiniteDimensional k W]
    (σ₀ σ₁ : F →ₐ[k] Ω) :
    ∃ c : Fin (Module.finrank k W) → Ω, ∀ u ∈ W,
      σ₁ u = ∑ j, c j * σ₀ (D^[j.val] u) := by
  let b := Module.finBasis k W
  have hi := b.linearIndependent.map' W.subtype W.ker_subtype
  have hs : Submodule.span k (Set.range (W.subtype ∘ b)) = W := by
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  simpa only [hs] using exists_coeff_on_span D hd hi σ₀ σ₁

end Erdos104.FFWronskian

#print axioms Erdos104.FFWronskian.det_jetMatrix_ne_zero
#print axioms Erdos104.FFWronskian.span_jet_rows_eq_top
#print axioms Erdos104.FFWronskian.exists_coeff_on_span_linear
#print axioms Erdos104.FFWronskian.exists_coeff_on_span
#print axioms Erdos104.FFWronskian.exists_interpolation_on_span
#print axioms Erdos104.FFWronskian.exists_coeff_on_submodule
