import Submission.PrimitiveGain

/-! A synchronized lattice basis produces a matrix similarity at every place outside the exceptional set. -/
namespace Erdos101.BasisGauge8
open Matrix Module NumberField E101ArithmeticCut E101GoodReduction
open scoped MatrixGroups NNReal
variable {K V W d : Type*} [Field K] [Fintype d] [DecidableEq d]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

noncomputable def mat (B : Basis d K V) (C : Basis d K W) (A : V ≃ₗ[K] W) : GL d K :=
  Matrix.GeneralLinearGroup.toLin.symm (.ofLinearEquiv (B.equivFun.symm.trans (A.trans C.equivFun)))

theorem mat_apply (B : Basis d K V) (C : Basis d K W) (A : V ≃ₗ[K] W) (v : d → K) :
    DistribMulAction.toLinearEquiv K (d → K) (mat B C A) v = C.equivFun (A (B.equivFun.symm v)) := by
  change (Matrix.GeneralLinearGroup.toLin (mat B C A)).toLinearEquiv v = _
  rw [mat, MulEquiv.apply_symm_apply]; rfl

theorem descends (B : Basis d K V) (C : Basis d K W) (A : V ≃ₗ[K] W) (v : V) :
    DistribMulAction.toLinearEquiv K (d → K) (mat B C A) (B.equivFun v) = C.equivFun (A v) := by
  rw [mat_apply, B.equivFun.symm_apply_apply]

variable [NumberField K] [Nonempty d]

omit [DecidableEq d] in
private theorem norm_read (p : FinitePlace K) (B : Basis d K V) (v : V) :
    ((chartVal (placeVal p) B v : ℝ≥0) : ℝ) = ⨆ i, p (B.equivFun v i) := by
  refine Eq.trans ?_ (Finset.sup'_univ_eq_ciSup (fun i => p (B.equivFun v i)))
  exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun t : ℝ≥0 => (t : ℝ)) (fun _ _ => rfl)

/-- f598's `Away` unfolded; the common multiplier may depend on the finite place. -/
theorem away (S P : Finset (FinitePlace K)) (hS : S ⊆ P)
    (B : Basis d K V) (C : Basis d K W) (A : V ≃ₗ[K] W)
    (h : Away placeVal S (B.map A) C) :
    ∀ p ∉ P, ∃ c : ℝ, ∀ v : d → K,
      (⨆ i, p ((DistribMulAction.toLinearEquiv K (d → K) (mat B C A) v) i)) = c * ⨆ i, p (v i) := by
  intro p hp
  obtain ⟨u,hu⟩ := same_norm (h p (fun hs => hp (hS hs)))
  refine ⟨p (↑u⁻¹ : K), fun v => ?_⟩
  have hv := hu ((↑u⁻¹ : K) • A (B.equivFun.symm v))
  rw [← mul_smul, Units.mul_inv, one_smul, chartVal_smul] at hv
  have hc := congrArg NNReal.toReal hv
  rw [mat_apply]
  simpa only [NNReal.coe_mul, show ((placeVal p (↑u⁻¹ : K) : ℝ≥0) : ℝ) = p (↑u⁻¹ : K) from rfl, norm_read, Basis.map_equivFun, LinearEquiv.trans_apply,
    A.symm_apply_apply, B.equivFun.apply_symm_apply] using hc

end Erdos101.BasisGauge8
