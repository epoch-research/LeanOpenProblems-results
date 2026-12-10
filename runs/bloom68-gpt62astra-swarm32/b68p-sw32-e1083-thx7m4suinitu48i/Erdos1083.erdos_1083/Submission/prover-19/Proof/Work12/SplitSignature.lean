import Submission.Proof.Work12.TwoExtensions
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Split coordinates from the signature of a real quadratic form

When the two indices of inertia are equal and exhaust the dimension, Sylvester's
law of inertia gives coordinates of weights `1` and `-1`. Grouping the two kinds
of coordinates identifies the associated bilinear form with `splitForm`.
-/

namespace Erdos1083.Split

open Module QuadraticMap

-- Turn a normalized diagonal form into the difference of two Euclidean squares.
private theorem equivalent_split_of_signs {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → ℝ)
    (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hp : {i | 0 < a i}.ncard = n) (hn : {i | a i < 0}.ncard = n) :
    Equivalent (weightedSumSquares ℝ a) (splitForm (EuclideanSpace ℝ (Fin n))).toQuadraticMap := by
  classical
  let P : Set ι := {i | a i = 1}
  have hP : P = {i | 0 < a i} := by
    ext i
    rcases ha i with hi | hi <;> norm_num [P, hi]
  have hN : Pᶜ = {i | a i < 0} := by
    ext i
    rcases ha i with hi | hi <;> norm_num [P, hi]
  let p : P ≃ Fin n := Finite.equivFinOfCardEq (by rwa [Nat.card_coe_set_eq, hP])
  let m : (Pᶜ : Set ι) ≃ Fin n := Finite.equivFinOfCardEq (by rwa [Nat.card_coe_set_eq, hN])
  let e := (p.symm.sumCongr m.symm).trans (Equiv.Set.sumCompl P)
  have ep (i : Fin n) : a (e (.inl i)) = 1 := (p.symm i).property
  have em (i : Fin n) : a (e (.inr i)) = -1 := (ha _).resolve_right (m.symm i).property
  -- Read the coordinates in this order, split the sum type, and equip each block
  -- with its Euclidean (rather than function-space) norm.
  let L := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let T := LinearEquiv.funCongrLeft ℝ ℝ e ≪≫ₗ
    LinearEquiv.sumPiEquivProdPi ℝ (Fin n) (Fin n) (fun _ => ℝ) ≪≫ₗ L.prodCongr L
  refine ⟨{ toLinearEquiv := T, map_app' := fun x => ?_ }⟩
  rw [weightedSumSquares_apply, ← e.sum_comp (fun i => a i • (x i * x i)), Fintype.sum_sum_type]
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, splitForm_apply, PiLp.inner_apply,
    Real.inner_apply, ep, em, one_smul, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

/-- A quadratic form of full split signature `(d + 1, d + 1)` admits real linear
coordinates preserving its associated bilinear form on every pair of vectors. -/
theorem exists_linearEquiv_splitForm_of_signature {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (Q : QuadraticForm ℝ V)
    (hpos : sigPos Q = d + 1) (hneg : sigNeg Q = d + 1) (hdim : finrank ℝ V = 2 * d + 2) :
    ∃ T : V ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))),
      ∀ v w, associated Q v w = splitForm (EuclideanSpace ℝ (Fin (d + 1))) (T v) (T w) := by
  have hsep : (associated Q).SeparatingLeft := by
    rw [LinearMap.separatingLeft_iff_ker_eq_bot, ← radical_eq_ker_associated,
      ← Submodule.finrank_eq_zero]
    have hr := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
    omega
  obtain ⟨a, ha, hA⟩ := Q.equivalent_one_neg_one_weighted_sum_squared hsep
  have hp := (QuadraticForm.sigPos_of_equiv_weightedSumSquares hA).symm.trans hpos
  have hn := (QuadraticForm.sigNeg_of_equiv_weightedSumSquares hA).symm.trans hneg
  obtain ⟨T⟩ := hA.trans (equivalent_split_of_signs a ha hp hn)
  -- Polarize the equality of quadratic forms; the target bilinear form is symmetric.
  have hQ : Q = (splitForm _).toQuadraticMap.comp T.toLinearMap :=
    QuadraticMap.ext fun x => (T.map_app x).symm
  have hB : associated (splitForm (EuclideanSpace ℝ (Fin (d + 1)))).toQuadraticMap = splitForm _ :=
    associated_left_inverse ℝ fun x y => by
      rw [splitForm_apply, splitForm_apply, real_inner_comm x.1 y.1, real_inner_comm x.2 y.2]
  refine ⟨T.toLinearEquiv, fun v w => ?_⟩
  simpa only [associated_comp, hB, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe] using
    congrArg (fun F : QuadraticForm ℝ V => associated F v w) hQ

end Erdos1083.Split
