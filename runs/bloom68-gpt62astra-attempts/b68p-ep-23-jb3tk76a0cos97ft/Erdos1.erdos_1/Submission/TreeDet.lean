import Submission.TreeLin

namespace HeightConstruction.HTree

open Matrix

private theorem plain_star (t : HTree) (j : t.Idx) : t.plain t.star j = 1 := by
  cases t <;> simp [plain, star]

/-- Split the new root row according to the two subtrees. A left-supported
row gives a lower block triangular matrix. A right-supported row gives an
upper block triangular matrix after swapping the two distinguished rows. -/
private theorem det_node_row (l r : HTree) (u : l.Idx → ℤ) (v : r.Idx → ℤ) :
    ((node l r).plain.updateRow (node l r).star (Sum.elim u v)).det =
      -(l.plain.updateRow l.star u).det * r.plain.det -
        l.plain.det * (r.plain.updateRow r.star v).det := by
  let a : l.Idx ⊕ r.Idx := Sum.inl l.star
  let b : l.Idx ⊕ r.Idx := Sum.inr r.star
  have hab : a ≠ b := Sum.inl_ne_inr
  rw [show idxDecEq (node l r) = (inferInstance : DecidableEq (l.Idx ⊕ r.Idx)) from
    Subsingleton.elim ..]
  let M : Matrix (l.Idx ⊕ r.Idx) (l.Idx ⊕ r.Idx) ℤ := (node l r).plain
  change (M.updateRow a (Sum.elim u v)).det = _
  have splitRow : Sum.elim u v = Sum.elim u (0 : r.Idx → ℤ) + Sum.elim (0 : l.Idx → ℤ) v := by
    funext j; cases j <;> simp
  rw [splitRow, det_updateRow_add]
  let C : Matrix r.Idx l.Idx ℤ := fun i _ => if i = r.star then 1 else 0
  have hleft : M.updateRow a (Sum.elim u 0) = fromBlocks (l.plain.updateRow l.star u) 0 C
      (r.plain.updateRow r.star ((-1 : ℤ) • r.plain r.star)) := by
    ext i j
    cases i with
    | inl i =>
      by_cases hi : i = l.star <;> cases j <;>
        simp [M, a, C, fromBlocks, updateRow, Function.update, plain, hi]
    | inr i =>
      by_cases hi : i = r.star <;> cases j <;>
        simp [M, a, C, fromBlocks, updateRow, Function.update, plain, hi, plain_star]
  let B : Matrix l.Idx r.Idx ℤ := fun i _ => if i = l.star then -1 else 0
  let U := fromBlocks l.plain B 0 (r.plain.updateRow r.star v)
  have hright : M.updateRow a (Sum.elim 0 v) = U.submatrix (Equiv.swap a b) id := by
    ext i j
    cases i with
    | inl i =>
      by_cases hi : i = l.star <;> cases j <;>
        simp [M, U, a, b, B, fromBlocks, updateRow, Function.update, Equiv.swap_apply_def, plain, hi]
    | inr i =>
      by_cases hi : i = r.star <;> cases j <;>
        simp [M, U, a, b, B, fromBlocks, updateRow, Function.update, Equiv.swap_apply_def, plain, hi, plain_star]
  rw [hleft, hright, det_fromBlocks_zero₁₂, det_updateRow_smul, updateRow_eq_self,
    det_permute, Equiv.Perm.sign_swap hab]
  simp [U]
  ring

private theorem plain_det_node (l r : HTree) :
    (node l r).plain.det = -2 * l.plain.det * r.plain.det := by
  have hs : Sum.elim (l.plain l.star) (r.plain r.star) = (node l r).plain (node l r).star := by
    funext j
    refine Eq.trans ?_ (plain_star (node l r) j).symm
    cases j <;> apply plain_star
  have h := det_node_row l r (l.plain l.star) (r.plain r.star)
  simp only [hs, updateRow_eq_self] at h
  rw [h]
  ring

private theorem weighted_det_node (l r : HTree) :
    (node l r).weighted.det = -l.weighted.det * r.plain.det - l.plain.det * r.weighted.det :=
  det_node_row l r l.wt r.wt

private theorem det_leaf (g : Bool) (A : Matrix (leaf g).Idx (leaf g).Idx ℤ) :
    A.det = A (leaf g).star (leaf g).star := by
  let _ : Subsingleton (leaf g).Idx := (inferInstance : Subsingleton Unit)
  exact det_eq_elem_of_subsingleton A _

private theorem plain_det_abs (t : HTree) :
    |(t.plain.det : ℝ)| = 2 ^ Fintype.card t.Idx / 2 := by
  induction t with
  | leaf g =>
    rw [det_leaf, plain_star, show Fintype.card (leaf g).Idx = 1 from Fintype.card_unit]
    norm_num
  | node l r hl hr =>
    rw [plain_det_node, show Fintype.card (node l r).Idx = _ + _ from Fintype.card_sum, pow_add]
    simp only [Int.cast_mul, abs_mul, hl, hr]
    norm_num
    ring

private theorem weighted_det_eq (t : HTree) :
    (t.weighted.det : ℝ) = (1 + t.bad) * t.plain.det := by
  induction t with
  | leaf g =>
    rw [det_leaf g (leaf g).weighted, det_leaf g (leaf g).plain, weighted, updateRow_self, plain_star]
    cases g <;> norm_num [wt, bad]
  | node l r hl hr =>
    rw [weighted_det_node, plain_det_node, bad]
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, hl, hr]
    ring

private theorem bad_nonneg (t : HTree) : 0 ≤ t.bad := by
  induction t with
  | leaf g => cases g <;> norm_num [bad]
  | node l r hl hr => rw [bad]; positivity

theorem weighted_det_ratio (t : HTree) :
    (t.weighted.det.natAbs : ℝ) = (1 + t.bad) / 2 * 2^(Fintype.card t.Idx) := by
  rw [Nat.cast_natAbs, Int.cast_abs, weighted_det_eq, abs_mul,
    abs_of_nonneg (by linarith only [bad_nonneg t] : 0 ≤ 1 + t.bad), plain_det_abs]
  ring

theorem weighted_det_ne (t : HTree) : t.weighted.det ≠ 0 := by
  have hb := bad_nonneg t
  have hpos : 0 < (1 + t.bad) / 2 * 2^(Fintype.card t.Idx) := by positivity
  rw [← weighted_det_ratio t] at hpos
  intro h
  simp [h] at hpos

end HeightConstruction.HTree
