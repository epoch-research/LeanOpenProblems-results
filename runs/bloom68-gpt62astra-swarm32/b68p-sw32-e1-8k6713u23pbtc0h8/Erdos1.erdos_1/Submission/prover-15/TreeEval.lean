import Submission.TreeFrame

/-! # Open-frame evaluation at the children of a split. -/
namespace ErdosOne
open Matrix

def openVec (t : HitTree) (k : ℤ) (z : treeIdx t → ℤ) (i : treeIdx t) : ℤ :=
  (treeMat t *ᵥ z) i + k * input t i

def retVal (t : HitTree) (z : treeIdx t → ℤ) : ℤ := ret t ⬝ᵥ z

def rootVal {l r : HitTree} (z : treeIdx (.fork l r) → ℤ) : ℤ := z (.inl ())

def leftVec {l r : HitTree} (z : treeIdx (.fork l r) → ℤ) (i : treeIdx l) : ℤ :=
  z (.inr (.inl i))

def rightVec {l r : HitTree} (z : treeIdx (.fork l r) → ℤ) (j : treeIdx r) : ℤ :=
  z (.inr (.inr j))

set_option backward.isDefEq.respectTransparency false
@[simp] theorem openVec_good (k : ℤ) (z : treeIdx .good → ℤ) (i : treeIdx .good) :
    openVec .good k z i = 2 * z () - k := by
  change (∑ j : Unit, (2 : ℤ) * z j) + k * (-1) = _
  simp [sub_eq_add_neg]

@[simp] theorem retVal_good (z : treeIdx .good → ℤ) : retVal .good z = z () := by
  change (∑ j : Unit, (1 : ℤ)* z j) = _
  simp

@[simp] theorem retVal_bad (z : treeIdx .bad → ℤ) : retVal .bad z = 0 := by
  change (∑ j : Empty, ret .bad j * z j) = _
  simp

@[simp] theorem retVal_fork (l r : HitTree) (z : treeIdx (.fork l r) → ℤ) :
    retVal (.fork l r) z = retVal l (leftVec z) + retVal r (rightVec z) := by
  unfold retVal dotProduct
  change (∑ j : Unit ⊕ (treeIdx l ⊕ treeIdx r), ret (.fork l r) j * z j) = _
  simp [ret, leftVec, rightVec]

@[simp] theorem openVec_fork_root (l r : HitTree) (k : ℤ) (z : treeIdx (.fork l r) → ℤ) :
    openVec (.fork l r) k z (.inl ()) = 2 * rootVal z - k := by
  unfold openVec
  rw [Matrix.mulVec_apply_eq_sum]
  change (∑ j : Unit ⊕ (treeIdx l ⊕ treeIdx r), _ * z j) + _ = _
  simp [treeMat, input, rootVal, sub_eq_add_neg]

@[simp] theorem openVec_fork_left (l r : HitTree) (k : ℤ) (z : treeIdx (.fork l r) → ℤ)
    (i : treeIdx l) :
    openVec (.fork l r) k z (.inr (.inl i)) = openVec l (rootVal z) (leftVec z) i := by
  unfold openVec
  simp only [Matrix.mulVec_apply_eq_sum]
  change (∑ j : Unit ⊕ (treeIdx l ⊕ treeIdx r), _ * z j) + _ = _
  simp [treeMat, input, rootVal, leftVec, add_comm, mul_comm]

@[simp] theorem openVec_fork_right (l r : HitTree) (k : ℤ) (z : treeIdx (.fork l r) → ℤ)
    (j : treeIdx r) :
    openVec (.fork l r) k z (.inr (.inr j)) = openVec r (k-rootVal z) (rightVec z) j := by
  unfold openVec
  simp only [Matrix.mulVec_apply_eq_sum]
  change (∑ i : Unit ⊕ (treeIdx l ⊕ treeIdx r), _ * z i) + _ = _
  simp [treeMat, input, rootVal, rightVec]
  ring

@[simp] theorem sum_openVec_good (k : ℤ) (z : treeIdx .good → ℤ) :
    ∑ i, openVec .good k z i = 2 * z () - k := by
  change (∑ i : Unit, openVec .good k z i) = _
  simp

@[simp] theorem sum_openVec_bad (k : ℤ) (z : treeIdx .bad → ℤ) :
    ∑ i, openVec .bad k z i = 0 := by
  change (∑ i : Empty, openVec .bad k z i) = _
  simp

theorem sum_openVec_fork (l r : HitTree) (k : ℤ) (z : treeIdx (.fork l r) → ℤ) :
    ∑ i, openVec (.fork l r) k z i = 2 * rootVal z - k +
      (∑ i, openVec l (rootVal z) (leftVec z) i) +
      (∑ j, openVec r (k-rootVal z) (rightVec z) j) := by
  change (∑ i : Unit ⊕ (treeIdx l ⊕ treeIdx r), openVec (.fork l r) k z i) = _
  simp [add_assoc]

theorem closeMat_mulVec_eq (t : HitTree) (z : treeIdx t → ℤ) :
    closeMat t *ᵥ z = openVec t (retVal t z) z := by
  funext i
  simp [closeMat, openVec, retVal, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, mul_comm]

end ErdosOne
