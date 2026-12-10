import FormalConjecturesUtil

/-! # Finite binary stopping trees, their success mass and their target charge. -/

namespace ErdosOne

inductive HitTree : Type
  | good : HitTree
  | bad : HitTree
  | fork (l r : HitTree) : HitTree
  deriving DecidableEq

def HitTree.mass : HitTree → ℚ
  | .good => 1
  | .bad => 0
  | .fork l r => (l.mass + r.mass) / 2

def HitTree.valid : HitTree → ℤ → Prop
  | .good, d => d = 0
  | .bad, _ => True
  | .fork l r, d => l.valid (d-1) ∧ r.valid (d+1)

end ErdosOne
