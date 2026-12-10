import Submission.GenericSlice
import Submission.FiberJet31

/-!
# Vertical derivatives on a fiber chart

A direction that kills the visible rows differentiates along the fiber. In chart coordinates
its components are the hidden row values, and differentiating a charted polynomial agrees
with evaluating its ambient directional derivative.
-/

noncomputable section

namespace Erdos1083.GenericFiber

open Module MvPolynomial

variable {K Ω σ vis hid : Type*} [Field K] [Field Ω] [Algebra K Ω]

section Naturality

variable {L : Type*} [Field L] [Algebra K L]

/-- Row values commute with a homomorphism of value fields over the coefficient field. -/
theorem map_rowValue [Finite σ] (e : L →ₐ[K] Ω) (x : σ → L) (w : σ → K) :
    e (rowValue x w) = rowValue (e ∘ x) w :=
  comp_aeval_apply x e (rowForm w)

/-- The ambient directional jet commutes with transport of the point and the direction. -/
theorem map_jet [Fintype σ] (e : L →ₐ[K] Ω) (x u : σ → L) (p : MvPolynomial σ K) :
    e (∑ i, u i * aeval x (pderiv i p)) = ∑ i, e (u i) * aeval (e ∘ x) (pderiv i p) := by
  simp only [map_sum, map_mul, comp_aeval_apply, Function.comp_def]

end Naturality

/-- On any linear row, the ambient directional jet is the row evaluated on the direction. -/
theorem jet_rowForm [Fintype σ] (x u : σ → Ω) (w : σ → K) :
    ∑ i, u i * aeval x (pderiv i (rowForm w)) = rowValue u w := by
  classical
  have hw (i : σ) : pderiv i (rowForm w) = C (w i) := by
    simp [rowForm_eq_sum, Pi.single_apply, smul_ite, C_eq_smul_one]
  simp only [hw, aeval_C, rowValue_eq_sum, Algebra.smul_def, mul_comm (u _)]

/-- A nonzero direction killing the visible rows has a nonzero hidden coordinate. -/
theorem exists_fiberPoint_ne_zero [Finite σ] (b : Basis (vis ⊕ hid) K (σ → K))
    (u : σ → Ω) (hne : u ≠ 0) (hu : ∀ j, rowValue u (b (.inl j)) = 0) :
    ∃ j, fiberPoint b u j ≠ 0 := by
  classical
  by_contra! h
  have H : (aeval u).toLinearMap.comp rowForm = (0 : (σ → K) →ₗ[K] Ω) := by
    apply b.ext
    rintro (j | j)
    · exact hu j
    · exact h j
  apply hne
  funext i
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, rowForm, basisForm_apply_basis,
    aeval_X, LinearMap.zero_apply, Pi.zero_apply] using LinearMap.congr_fun H (Pi.basisFun K σ i)

private theorem firstDeriv_chart_rowForm [Finite σ] (b : Basis (vis ⊕ hid) K (σ → K))
    (β : MvPolynomial vis K →ₐ[K] Ω) (x u : σ → Ω)
    (hu : ∀ j, rowValue u (b (.inl j)) = 0) (w : σ → K) :
    FiberRank.firstDeriv (fiberPoint b x) (fiberPoint b u) (chart b β (rowForm w)) =
      rowValue u w := by
  let D := (FiberRank.firstDeriv (fiberPoint b x) (fiberPoint b u)).restrictScalars K
  have H : (D.comp (chart b β).toLinearMap).comp rowForm = (aeval u).toLinearMap.comp rowForm := by
    apply b.ext
    rintro (j | j)
    · simpa [D, rowValue] using (hu j).symm
    · simp [D, fiberPoint, rowValue]
  exact LinearMap.congr_fun H w

/-- At a point of the fiber, differentiation in a vertical direction commutes with the chart. -/
theorem firstDeriv_chart [Fintype σ] (b : Basis (vis ⊕ hid) K (σ → K))
    (β : MvPolynomial vis K →ₐ[K] Ω) (x u : σ → Ω)
    (hx : ∀ j, rowValue x (b (.inl j)) = β (X j))
    (hu : ∀ j, rowValue u (b (.inl j)) = 0) (p : MvPolynomial σ K) :
    FiberRank.firstDeriv (fiberPoint b x) (fiberPoint b u) (chart b β p) =
      ∑ i, u i * aeval x (pderiv i p) := by
  have hX (i : σ) := (firstDeriv_chart_rowForm b β x u hu (Pi.basisFun K σ i)).trans
    (jet_rowForm x u (Pi.basisFun K σ i)).symm
  simp only [rowForm, basisForm_apply_basis] at hX
  have he (q : MvPolynomial σ K) : aeval (fiberPoint b x) (chart b β q) = aeval x q :=
    DFunLike.congr_fun (eval_chart_eq b β x hx) q
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_eq, (chart b β).commutes, MvPolynomial.algebraMap_apply,
      FiberRank.firstDeriv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, FiberRank.firstDeriv_mul, he, hX, hp, pderiv_mul, map_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

end Erdos1083.GenericFiber
