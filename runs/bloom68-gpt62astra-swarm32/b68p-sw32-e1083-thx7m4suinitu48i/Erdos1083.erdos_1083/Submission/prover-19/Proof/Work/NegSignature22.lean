import Submission.Proof.Work.NonposRoute22
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-! # The nonmixed route directly on a negative-mode terminal input

Sylvester's theorem with ±1 weights gives two orthogonal Euclidean factors. They
are an encoding only: no Euclidean structure on the original labels is needed.
To avoid transporting types through equalities of natural numbers we keep the
subtypes of ± slots, whose cardinalities are given by the input signature.
-/
noncomputable section
namespace Erdos1083.NonmixedClaim22
open Module PolarClaims5 QuadraticMap Submodule
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {A B : ℕ} (Q : QuadraticForm ℝ V)




theorem exists_euclidean_split (hd : finrank ℝ V = A+B+1) (hp : sigPos Q = A) (hn : sigNeg Q = B+1) :
    ∃ (P N : Type) (_ : Fintype P) (_ : Fintype N), ∃ c : V ≃ₗ[ℝ] EuclideanSpace ℝ P × EuclideanSpace ℝ N,
      finrank ℝ (EuclideanSpace ℝ P) = A ∧ finrank ℝ (EuclideanSpace ℝ N) = B+1 ∧
      ∀ v, Q v = ‖(c v).1‖^2 - ‖(c v).2‖^2 := by
  classical
  have h₀ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hr : finrank ℝ Q.radical = 0 := by omega
  have hinj : (associated Q).SeparatingLeft := by
    rw [LinearMap.separatingLeft_iff_ker_eq_bot, ← radical_eq_ker_associated]
    exact (finrank_eq_zero.mp hr)
  obtain ⟨w,hw,he⟩ := Q.equivalent_one_neg_one_weighted_sum_squared hinj
  let p (i : Fin (finrank ℝ V)) := 0 < w i
  let P := {i // p i}
  let N := {i // ¬p i}
  let I := he.some
  let d := Equiv.sumCompl p
  let c₀ := I.toLinearEquiv ≪≫ₗ LinearEquiv.funCongrLeft ℝ ℝ d ≪≫ₗ
    LinearEquiv.sumArrowLequivProdArrow P N ℝ ℝ
  let c := c₀ ≪≫ₗ (WithLp.linearEquiv 2 ℝ (P → ℝ)).symm.prodCongr (WithLp.linearEquiv 2 ℝ (N → ℝ)).symm
  have hP : finrank ℝ (EuclideanSpace ℝ P) = A := by
    rw [finrank_euclideanSpace, ← hp, QuadraticForm.sigPos_of_equiv_weightedSumSquares he]
    exact Set.fintypeCard_eq_ncard _
  have hsize := c.finrank_eq
  rw [Module.finrank_prod] at hsize
  change finrank ℝ V = finrank ℝ (EuclideanSpace ℝ P) + finrank ℝ (EuclideanSpace ℝ N) at hsize
  refine ⟨P,N,inferInstance,inferInstance,c,hP,by omega,?_⟩
  intro v
  have pos (j : P) : w (d (.inl j)) = 1 := by
    change w j.val = 1
    have := j.property
    dsimp only [p] at this
    rcases hw j.val with h|h <;> linarith
  have neg (j : N) : w (d (.inr j)) = -1 := by
    change w j.val = -1
    have := j.property
    dsimp only [p] at this
    rcases hw j.val with h|h <;> linarith
  rw [← I.map_app v, weightedSumSquares_apply, ← d.sum_comp (fun i => w i • (I v i * I v i)),
    Fintype.sum_sum_type, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [pos, neg, neg_smul, one_smul, Finset.sum_neg_distrib, sub_eq_add_neg, pow_two]
  rfl














end Erdos1083.NonmixedClaim22
