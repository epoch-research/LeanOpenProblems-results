import Submission.E713.RoundAffine

/-!
# Separate near-totality and defined-test error budgets

The `n*t³` strong test counts both missing gates and disagreements. If errors are only
counted on fully defined quadruples, each of the six missing-gate terms costs at most
`holes*n²`. This estimate does not assume a Latin completion of the *whole* table: the
individual completed rows suffice for each required change of variables.
-/

namespace E713.Round.Steiner
noncomputable section
open Finset
variable {V : Type*} [Fintype V] (D : Steiner V)

abbrev Quad (V : Type*) := (V × V) × (V × V)

/-- Switch the two inner inputs of the medial test. -/
def cross (V : Type*) : Quad V ≃ Quad V where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def Defined (ij : V × V) : Prop := ∃ k, D.op ij.1 ij.2 = some k

def holes : ℕ := loss D.Defined

def innerOutputs (p : Quad V) : V × V := (D.row p.1.1 p.1.2, D.row p.2.1 p.2.2)

def SideDefined (p : Quad V) : Prop := D.Defined p.1 ∧ D.Defined p.2 ∧ D.Defined (D.innerOutputs p)

def evalSide (p : Quad V) : V := D.row (D.innerOutputs p).1 (D.innerOutputs p).2

/-- Count disagreements only when all six gates are defined. -/
def definedErrors : ℕ := hits (fun p : Quad V => D.SideDefined p ∧ D.SideDefined (cross V p) ∧
    D.evalSide p ≠ D.evalSide (cross V p))

lemma medialLoss_eq : D.medialLoss = loss (fun p : Quad V => D.MedialAt p.1.1 p.1.2 p.2.1 p.2.2) := by
  simp only [medialLoss, loss_prod, Fintype.sum_prod_type]
  calc
    _ = ∑ b : V, ∑ a : V, ∑ j : V, loss (D.MedialAt a b j) := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

private lemma side_loss : loss D.SideDefined ≤ 3*D.holes*(Fintype.card V)^2 := by
  have h₁ : loss (fun p : Quad V => D.Defined p.1) = D.holes*(Fintype.card V)^2 := by
    classical
    rw [loss_prod]; simp only [loss, hits, holes, sq, sum_mul]
    apply sum_congr rfl; intro x _; split_ifs <;> simp
  have h₂ : loss (fun p : Quad V => D.Defined p.2) = D.holes*(Fintype.card V)^2 :=
    (loss_comp_equiv (Equiv.prodComm _ _) (fun p : Quad V => D.Defined p.1)).trans h₁
  have h₃ : loss (fun p => D.Defined (D.innerOutputs p)) = D.holes*(Fintype.card V)^2 :=
    (loss_comp_equiv ((D.shear.prodCongr D.shear).trans (cross V))
      (fun p : Quad V => D.Defined p.2)).trans h₂
  exact ((loss_and_le _ _).trans (Nat.add_le_add h₁.le
    ((loss_and_le _ _).trans (Nat.add_le_add h₂.le h₃.le)))).trans_eq (by ring)

omit [Fintype V] in
lemma eval_defined {p : Quad V} (h : D.SideDefined p) : ∃ a b,
    D.op p.1.1 p.1.2 = some a ∧ D.op p.2.1 p.2.2 = some b ∧ D.op a b = some (D.evalSide p) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨w,hw⟩⟩ := h
  simp only [innerOutputs, D.row_of_eq ha, D.row_of_eq hb] at hw
  refine ⟨a,b,ha,hb,?_⟩
  simpa only [evalSide, innerOutputs, D.row_of_eq ha, D.row_of_eq hb, D.row_of_eq hw] using hw

theorem medialLoss_le : D.medialLoss ≤ 6*D.holes*(Fintype.card V)^2 + D.definedErrors := by
  classical
  rw [D.medialLoss_eq]
  let P (p : Quad V) := D.SideDefined p ∧ D.SideDefined (cross V p)
  let Q (p : Quad V) := P p → D.evalSide p = D.evalSide (cross V p)
  have hq : loss Q = D.definedErrors := by
    simp only [Q, P, loss, definedErrors, Classical.not_imp, and_assoc]
  have hp : loss P ≤ 6*D.holes*(Fintype.card V)^2 :=
    ((loss_and_le _ _).trans (Nat.add_le_add D.side_loss
      ((loss_comp_equiv (cross V) D.SideDefined).le.trans D.side_loss))).trans_eq (by ring)
  apply (loss_mono (P := fun p => P p ∧ Q p) ?_).trans
    ((loss_and_le P Q).trans (Nat.add_le_add hp hq.le))
  intro p ⟨hd,he⟩
  obtain ⟨a,b,ha,hb,hab⟩ := D.eval_defined hd.1
  obtain ⟨i,s,hi,hs,his⟩ := D.eval_defined hd.2
  exact ⟨a,b,i,s,D.evalSide p,ha,hb,hi,hs,hab,(he hd).symm ▸ his⟩

/-- Variant with independent budgets for holes and errors on fully defined evaluations. -/
theorem round_defined {t : ℕ} (hn : 100*t < Fintype.card V)
    (h : 6*D.holes*(Fintype.card V)^2 + D.definedErrors ≤ Fintype.card V*t^3) :
    Nonempty (D.AffineModel t) := D.round_medial hn (D.medialLoss_le.trans h)

end
end E713.Round.Steiner
