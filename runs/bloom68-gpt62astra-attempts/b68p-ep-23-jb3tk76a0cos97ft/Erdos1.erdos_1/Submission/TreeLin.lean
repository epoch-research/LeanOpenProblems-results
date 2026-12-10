import Submission.Framework

namespace HeightConstruction.HTree

/-- Leaves of a finite full binary tree. A copy of this type also indexes the matrix rows. -/
def Idx : HTree → Type
  | .leaf _ => Unit
  | .node l r => l.Idx ⊕ r.Idx

instance idxFintype : (t : HTree) → Fintype t.Idx
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node l r => letI := idxFintype l; letI := idxFintype r; inferInstanceAs (Fintype (l.Idx ⊕ r.Idx))

noncomputable instance idxDecEq (t : HTree) : DecidableEq t.Idx := Classical.decEq _

def star : (t : HTree) → t.Idx
  | .leaf _ => ()
  | .node l _ => Sum.inl l.star

def wt : (t : HTree) → t.Idx → ℤ
  | .leaf g, _ => if g then 1 else 2
  | .node l r, j => Sum.elim l.wt r.wt j

/-- The star row is the total charge, each other row is a child-sum difference. -/
noncomputable def plain : (t : HTree) → Matrix t.Idx t.Idx ℤ
  | .leaf _ => fun _ _ => 1
  | .node l r => fun i => Sum.elim
    (fun il => if il = l.star then fun _ => 1 else Sum.elim (l.plain il) (fun _ => 0))
    (fun ir => if ir = r.star then Sum.elim (fun _ => 1) (fun _ => -1)
      else Sum.elim (fun _ => 0) (r.plain ir)) i

noncomputable def weighted (t : HTree) : Matrix t.Idx t.Idx ℤ := t.plain.updateRow t.star t.wt

end HeightConstruction.HTree
