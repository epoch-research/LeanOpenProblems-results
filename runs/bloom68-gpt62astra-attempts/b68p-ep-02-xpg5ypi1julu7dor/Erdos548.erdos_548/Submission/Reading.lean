import Submission.Core

/-! A growth shape can be read from any root, using each avoidance slot once. -/

namespace Erdos548.Counting

private abbrev slotParent {s : ℕ} (P : Shape s) (q : Fin (s+2)) :=
  Fin.snoc (α := fun _ => Fin (s+2)) (par P) q

/-- Insert one position and one label into a permutation. The equivalences `pos` and
`label` send the inserted position and label, respectively, to `none`. -/
private def extendPerm {n : ℕ} (pos label : Fin (n+1) ≃ Option (Fin n))
    (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  pos.trans (e.optionCongr.trans label.symm)

private theorem extendPerm_apply {n : ℕ} (pos label : Fin (n+1) ≃ Option (Fin n))
    (e : Equiv.Perm (Fin n)) (i : Fin (n+1)) :
    extendPerm pos label e i = label.symm ((pos i).map e) := rfl

private theorem extendPerm_symm_apply {n : ℕ} (pos label : Fin (n+1) ≃ Option (Fin n))
    (e : Equiv.Perm (Fin n)) (v : Fin (n+1)) :
    (extendPerm pos label e).symm v = pos.symm ((label v).map e.symm) := rfl

private theorem par_last {s : ℕ} (P : Shape (s+1)) :
    par P (Fin.last s) = (lastPar P).castSucc := rfl

private theorem par_castSucc {s : ℕ} (P : Shape (s+1)) (i : Fin s) :
    par P i.castSucc = (par (prev P) i).castSucc := rfl

private theorem link_castSucc {s : ℕ} {P : Shape (s+1)} {u v : Fin (s+2)}
    (h : Link (prev P) u v) : Link P u.castSucc v.castSucc := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨i.castSucc, Or.inl ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨i.castSucc, Or.inr ⟨rfl, rfl⟩⟩)

private def baseReading (P : Shape 0) (q : Fin 2) : Reading P q where
  node := Equiv.swap 0 q
  slot := Equiv.refl _
  first := Equiv.swap_apply_left _ _
  before i := by
    obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    simp only [Equiv.refl_apply, Fin.snoc_last, Equiv.symm_swap, Equiv.swap_apply_right]
    decide
  link i := by
    obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    simp only [Equiv.refl_apply, Fin.snoc_last]
    fin_cases q
    · exact Or.inl ⟨rfl, by decide⟩
    · exact Or.inr (Or.inl ⟨rfl, by decide⟩)

/-- Keep the old reading and append the new leaf. Insert its growth slot just before
the extra root slot, so all the old steps still have the same parents. -/
private def appendLeaf {s : ℕ} (P : Shape (s+1)) (q : Fin (s+2)) (r : Reading (prev P) q) :
    Reading P q.castSucc := by
  let node := extendPerm finSuccEquivLast finSuccEquivLast r.node
  let slot := extendPerm finSuccEquivLast (finSuccEquiv' (Fin.last s).castSucc) r.slot
  have node_old (j : Fin (s+2)) : node j.castSucc = (r.node j).castSucc := by
    simp [node, extendPerm_apply]
  have pos_old (v : Fin (s+2)) : node.symm v.castSucc = (r.node.symm v).castSucc := by
    simp [node, extendPerm_symm_apply]
  have node_last : node (Fin.last (s+2)) = Fin.last (s+2) := by
    simp [node, extendPerm_apply]
  have parent_last : slotParent P q.castSucc (slot (Fin.last (s+1))) = (lastPar P).castSucc := by
    simp [slot, extendPerm_apply, slotParent, par_last]
  have parent_old (i : Fin (s+1)) : slotParent P q.castSucc (slot i.castSucc) =
      (slotParent (prev P) q (r.slot i)).castSucc := by
    simp only [slot, extendPerm_apply, finSuccEquivLast_castSucc, Option.map_some,
      finSuccEquiv'_symm_some]
    cases r.slot i using Fin.lastCases <;> simp [slotParent, par_castSucc]
  dsimp only [slotParent] at parent_last parent_old
  refine { node := node, slot := slot, first := ?_, before := ?_, link := ?_ }
  · exact (node_old 0).trans (congrArg Fin.castSucc r.first)
  · intro i
    cases i using Fin.lastCases with
    | last => rw [parent_last, pos_old]; exact (r.node.symm (lastPar P)).isLt
    | cast i => rw [parent_old, pos_old]; exact r.before i
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [parent_last, Fin.succ_last, node_last]
      exact Or.inr (Or.inr ⟨Fin.last s, Or.inl ⟨rfl, rfl⟩⟩)
    | cast i =>
      rw [parent_old, Fin.succ_castSucc, node_old]
      exact link_castSucc (r.link i)

/-- Start at the new leaf. Its extra slot reads its neighbour, the old root.
The old root's extra slot is now the growth slot for the new leaf. -/
private def prependLeaf {s : ℕ} (P : Shape (s+1)) (r : Reading (prev P) (lastPar P)) :
    Reading P (Fin.last (s+2)) := by
  let node := extendPerm (finSuccEquiv _) finSuccEquivLast r.node
  let slot := extendPerm (finSuccEquiv _) finSuccEquivLast r.slot
  have node_first : node 0 = Fin.last (s+2) := by simp [node, extendPerm_apply]
  have node_old (j : Fin (s+2)) : node j.succ = (r.node j).castSucc := by
    simp [node, extendPerm_apply]
  have pos_old (v : Fin (s+2)) : node.symm v.castSucc = (r.node.symm v).succ := by
    simp [node, extendPerm_symm_apply]
  have parent_first : slotParent P (Fin.last (s+2)) (slot 0) = Fin.last (s+2) := by
    simp [slot, extendPerm_apply, slotParent]
  have parent_old (i : Fin (s+1)) : slotParent P (Fin.last (s+2)) (slot i.succ) =
      (slotParent (prev P) (lastPar P) (r.slot i)).castSucc := by
    simp only [slot, extendPerm_apply, finSuccEquiv_succ, Option.map_some,
      finSuccEquivLast_symm_some]
    cases r.slot i using Fin.lastCases <;> simp [slotParent, par_castSucc, par_last]
  dsimp only [slotParent] at parent_first parent_old
  refine { node := node, slot := slot, first := node_first, before := ?_, link := ?_ }
  · intro i
    cases i using Fin.cases with
    | zero => rw [parent_first, ← node_first, Equiv.symm_apply_apply]; exact Nat.zero_lt_succ _
    | succ i => rw [parent_old, pos_old]; exact Nat.succ_lt_succ (r.before i)
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [parent_first, node_old, r.first]
      exact Or.inr (Or.inr ⟨Fin.last s, Or.inr ⟨rfl, rfl⟩⟩)
    | succ i => rw [parent_old, node_old]; exact link_castSucc (r.link i)

/-- Every choice of root admits a parent-first traversal matched to the avoidance slots. -/
theorem reading_exists {s : ℕ} (P : Shape s) (q : Fin (s+2)) : Nonempty (Reading P q) := by
  induction s with
  | zero => exact ⟨baseReading P q⟩
  | succ s ih =>
    cases q using Fin.lastCases with
    | cast q =>
      obtain ⟨r⟩ := ih (prev P) q
      exact ⟨appendLeaf P q r⟩
    | last =>
      obtain ⟨r⟩ := ih (prev P) (lastPar P)
      exact ⟨prependLeaf P r⟩

end Erdos548.Counting
