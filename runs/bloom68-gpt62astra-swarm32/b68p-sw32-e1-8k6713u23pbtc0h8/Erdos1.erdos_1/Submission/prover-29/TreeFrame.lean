import Submission.TreeBasic

/-! # Integer matrices encoding open and closed mass splits along a stopping tree. -/

namespace ErdosOne

open Matrix

def treeIdx : HitTree → Type
  | .good => Unit
  | .bad => Empty
  | .fork l r => Unit ⊕ (treeIdx l ⊕ treeIdx r)

instance idxFintype : (t : HitTree) → Fintype (treeIdx t)
  | .good => inferInstanceAs (Fintype Unit)
  | .bad => inferInstanceAs (Fintype Empty)
  | .fork l r =>
    letI := idxFintype l
    letI := idxFintype r
    inferInstanceAs (Fintype (Unit ⊕ (treeIdx l ⊕ treeIdx r)))

instance idxDecEq : (t : HitTree) → DecidableEq (treeIdx t)
  | .good => inferInstanceAs (DecidableEq Unit)
  | .bad => inferInstanceAs (DecidableEq Empty)
  | .fork l r =>
    letI := idxDecEq l
    letI := idxDecEq r
    inferInstanceAs (DecidableEq (Unit ⊕ (treeIdx l ⊕ treeIdx r)))

def input : (t : HitTree) → treeIdx t → ℤ
  | .good => fun _ => -1
  | .bad => Empty.elim
  | .fork _ r => Sum.elim (fun _ => -1) (Sum.elim (fun _ => 0) (input r))

def ret : (t : HitTree) → treeIdx t → ℤ
  | .good => fun _ => 1
  | .bad => Empty.elim
  | .fork l r => Sum.elim (fun _ => 0) (Sum.elim (ret l) (ret r))

def treeMat : (t : HitTree) → Matrix (treeIdx t) (treeIdx t) ℤ
  | .good => of fun _ _ => 2
  | .bad => 0
  | .fork l r => fromBlocks (of fun _ _ => 2) 0
       (of fun i _ => Sum.elim (input l) (-input r) i)
       (fromBlocks (treeMat l) 0 0 (treeMat r))

def closeMat (t : HitTree) : Matrix (treeIdx t) (treeIdx t) ℤ :=
  treeMat t + vecMulVec (input t) (ret t)

end ErdosOne
