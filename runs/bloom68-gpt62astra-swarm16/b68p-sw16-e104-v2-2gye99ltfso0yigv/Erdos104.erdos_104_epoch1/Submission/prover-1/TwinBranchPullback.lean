import Submission.TwinBranchTower

/-! # Plane partition: TwinBranchPullback -/
noncomputable section
open Erdos104.TwinPlane MvPolynomial SignRadical SignType
open scoped BigOperators
namespace Erdos104.TwinBranch
variable {I J : Type*}
def weight {σ L : Type*} [Fintype L] (P : L → RPoly σ) : ℕ := ∑ j, (1+(P j).totalDegree)
theorem degreeSum_le_weight {σ L : Type*} [Fintype L] (P : L → RPoly σ) :
    (∑ j, (P j).totalDegree) ≤ weight P :=
  Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _
private theorem weight_sum {σ : Type*} [Fintype I] [Fintype J] (P : I → RPoly σ) (Q : J → RPoly σ) :
    weight (Sum.elim P Q) = weight P + weight Q := Fintype.sum_sum_type _
private theorem weight_le {σ L : Type*} [Fintype L] {P : L → RPoly σ} {d : ℕ}
    (h : ∀ j, (P j).totalDegree ≤ d) : weight P ≤ Fintype.card L*(1+d) := by
  calc
    _ ≤ ∑ _ : L, (1+d) := Finset.sum_le_sum fun j _ => Nat.add_le_add_left (h j) 1
    _ = _ := by simp
private def inputGaps (c c' : Plane) : Fin 4 → PlanePoly :=
  ![gapPoly c, outerPoly c, gapPoly c', outerPoly c']
private theorem input_cost (c c' : Plane) : weight (inputGaps c c') ≤ 12 := by
  apply weight_le (d := 2) (L := Fin 4)
  intro i; fin_cases i
  · exact degree_gapPoly c
  · exact degree_outerPoly c
  · exact degree_gapPoly c'
  · exact degree_outerPoly c'
private def atOutput (c c' : Plane) (k : Branch) (P : PlanePoly) : RPoly (Vars (Fin 2) 4) :=
  bind₁ (readout c c' k) P
private theorem eval_atOutput (c c' : Plane) (k : Branch) (a : Plane) (P : PlanePoly) :
    eval ((tower c c').point a) (atOutput c c' k P) = eval (g c c' k a) P := by
  calc
    _ = eval (fun i => eval ((tower c c').point a) (readout c c' k i)) P :=
      eval₂Hom_bind₁ (RingHom.id ℝ) _ _ _
    _ = _ := by rw [funext (eval_readout c c' k a)]
private theorem degree_atOutput (c c' : Plane) (k : Branch) (P : PlanePoly) :
    (atOutput c c' k P).totalDegree ≤ 3*P.totalDegree :=
  totalDegree_bind₁_le _ (degree_readout c c' k) P
private def diagGap (c c' : Plane) (k : Branch) : RPoly (Vars (Fin 2) 4) :=
  (readout c c' k 0 - liftPoly 4 (X 0))^2 + (readout c c' k 1 - liftPoly 4 (X 1))^2
private theorem eval_diagGap (c c' : Plane) (k : Branch) (a : Plane) :
    eval ((tower c c').point a) (diagGap c c' k) = D a (g c c' k a) := by
  simp only [diagGap,map_add,map_sub,map_pow,eval_readout c c' k a,eval_liftPoly (tower c c') a,eval_X,D]
private theorem degree_diagGap (c c' : Plane) (k : Branch) : (diagGap c c' k).totalDegree ≤ 6 := by
  have h (i : Fin 2) : (readout c c' k i - liftPoly 4 (X i)).totalDegree ≤ 3 :=
    (totalDegree_sub _ _).trans (max_le (degree_readout c c' k i)
      ((degree_liftPoly ..).trans (by simp)))
  have h2 (i : Fin 2) := (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (h i))
  exact (totalDegree_add _ _).trans (max_le (h2 0) (h2 1))
private def outputGaps (c c' : Plane) (k : Branch) : Fin 3 → RPoly (Vars (Fin 2) 4) :=
  ![atOutput c c' k (gapPoly c), atOutput c c' k (gapPoly c'), diagGap c c' k]
private theorem output_cost (c c' : Plane) (k : Branch) : weight (outputGaps c c' k) ≤ 21 := by
  apply weight_le (d := 6) (L := Fin 3)
  intro i; fin_cases i
  · exact (degree_atOutput ..).trans (Nat.mul_le_mul_left _ (degree_gapPoly c))
  · exact (degree_atOutput ..).trans (Nat.mul_le_mul_left _ (degree_gapPoly c'))
  · exact degree_diagGap ..
private def towerList (c c' : Plane) (k : Branch) (PB : J → PlanePoly) :=
  Sum.elim (fun j => atOutput c c' k (PB j)) (outputGaps c c' k)
private theorem towerList_cost [Fintype J] (c c' : Plane) (k : Branch) (PB : J → PlanePoly) :
    weight (towerList c c' k PB) ≤ 3 * weight PB + 21 := by
  rw [towerList,weight_sum]
  apply Nat.add_le_add _ (output_cost ..)
  unfold weight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  have := degree_atOutput c c' k (PB j)
  dsimp; omega
abbrev MasterIdx (I J : Type*) := I ⊕ (Fin 4 ⊕ ((J ⊕ Fin 3) × Address 4))
def master (c c' : Plane) (k : Branch) (PA : I → PlanePoly) (PB : J → PlanePoly) :
    MasterIdx I J → PlanePoly :=
  Sum.elim PA (Sum.elim (inputGaps c c') ((tower c c').family (towerList c c' k PB)))
abbrev masterFactor : ℕ := 140000000
theorem master_cost [Fintype I] [Fintype J] (c c' : Plane) (k : Branch)
    (PA : I → PlanePoly) (PB : J → PlanePoly) :
    weight (master c c' k PA PB) ≤ masterFactor * (1 + weight PA + weight PB) := by
  let T := tower c c'
  let R := towerList c c' k PB
  have hr := T.cost_family_le (degree_tower c c') R
  have hw : Fintype.card (J ⊕ Fin 3) + (∑ j, (R j).totalDegree) = weight R := by
    simp [weight,Finset.sum_add_distrib]
  rw [hw] at hr
  change weight (T.family R) ≤ 50^4 * weight R at hr
  have hr' := hr.trans (Nat.mul_le_mul_left (50^4) (towerList_cost c c' k PB))
  rw [master,weight_sum,weight_sum]
  have hi := input_cost c c'
  change weight PA + (weight (inputGaps c c') + weight (T.family R)) ≤ _
  dsimp only [masterFactor]; omega
def readA (w : MasterIdx I J → SignType) (i : I) := w (.inl i)
def readLift (c c' : Plane) (w : MasterIdx I J → SignType) (j : J ⊕ Fin 3) : SignType :=
  (tower c c').decode fun t => w (.inr (.inr (j,t)))
def readB (c c' : Plane) (w : MasterIdx I J → SignType) (j : J) := readLift c c' w (.inl j)
def accept (c c' : Plane) (w : MasterIdx I J → SignType) : Prop :=
  (w (.inr (.inl 0)) = 1 ∧ w (.inr (.inl 1)) ≠ -1) ∧
  (w (.inr (.inl 2)) = 1 ∧ w (.inr (.inl 3)) ≠ -1) ∧
  readLift c c' w (.inr 0) = 1 ∧ readLift c c' w (.inr 1) = 1
def offDiagonal (c c' : Plane) (w : MasterIdx I J → SignType) : Prop :=
  readLift c c' w (.inr 2) = 1
instance (c c' : Plane) (w : MasterIdx I J → SignType) : Decidable (accept c c' w) := by
  unfold accept; infer_instance
instance (c c' : Plane) (w : MasterIdx I J → SignType) : Decidable (offDiagonal c c' w) := by
  unfold offDiagonal; infer_instance
section Decode
variable (c c' : Plane) (k : Branch) (PA : I → PlanePoly) (PB : J → PlanePoly)
local notation "Q" => master c c' k PA PB
theorem readA_correct (a : Plane) : readA (word (obs Q) a) = word (obs PA) a := rfl
private theorem readLift_correct (a : Plane) (j : J ⊕ Fin 3) :
    readLift c c' (word (obs Q) a) j = sign (eval ((tower c c').point a) (towerList c c' k PB j)) :=
  (tower c c').decode_tests (towerList c c' k PB j) a
theorem readB_correct (a : Plane) : readB c c' (word (obs Q) a) = word (obs PB) (g c c' k a) := by
  funext j
  rw [readB,readLift_correct]
  exact congrArg sign (eval_atOutput c c' k a (PB j))
theorem accept_correct (a : Plane) : accept c c' (word (obs Q) a) ↔ Admitted c c' k a := by
  rw [accept,readLift_correct,readLift_correct]
  change ((sign (eval a (gapPoly c)) = 1 ∧ sign (eval a (outerPoly c)) ≠ -1) ∧
    (sign (eval a (gapPoly c')) = 1 ∧ sign (eval a (outerPoly c')) ≠ -1) ∧
    sign (eval _ (atOutput c c' k (gapPoly c))) = 1 ∧
    sign (eval _ (atOutput c c' k (gapPoly c'))) = 1) ↔ _
  have hn (x : ℝ) : sign x ≠ -1 ↔ 0 ≤ x := sign_eq_neg_one_iff.not.trans not_lt
  rw [eval_atOutput,eval_atOutput]
  simp only [eval_gapPoly,eval_outerPoly,sign_eq_one_iff,hn,sub_nonneg,Admitted,Reach,gap_pos_iff]
theorem offDiagonal_correct (a : Plane) : offDiagonal c c' (word (obs Q) a) ↔ g c c' k a ≠ a := by
  rw [offDiagonal,readLift_correct]
  change sign (eval _ (diagGap c c' k)) = 1 ↔ _
  rw [eval_diagGap,sign_eq_one_iff,gap_pos_iff]
theorem master_congr {a z : Plane} (he : word (obs Q) z = word (obs Q) a) :
    (Admitted c c' k z ↔ Admitted c c' k a) ∧ word (obs PA) z = word (obs PA) a ∧
    word (obs PB) (g c c' k z) = word (obs PB) (g c c' k a) ∧
    (g c c' k z ≠ z ↔ g c c' k a ≠ a) := by
  exact ⟨(accept_correct ..).symm.trans (he ▸ accept_correct c c' k PA PB a),
    (readA_correct c c' k PA PB z).symm.trans ((congrArg readA he).trans (readA_correct ..)),
    (readB_correct c c' k PA PB z).symm.trans ((congrArg (readB c c') he).trans (readB_correct ..)),
    (offDiagonal_correct ..).symm.trans (he ▸ offDiagonal_correct c c' k PA PB a)⟩
end Decode
end Erdos104.TwinBranch
