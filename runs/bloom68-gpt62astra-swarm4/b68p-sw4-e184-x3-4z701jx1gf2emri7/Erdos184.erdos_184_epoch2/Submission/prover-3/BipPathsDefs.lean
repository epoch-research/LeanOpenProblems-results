import Submission.BipGrid

/-! # Path edge multisets for projecting grid schedules to ordinary graphs -/
namespace Erdos184.Bip
variable {V : Type*}
/-- The unordered edges of consecutive vertices, with multiplicity. -/
def pathMulti (p : List V) : Multiset (Sym2 V) := ((p.zip p.tail).map (fun q ↦ s(q.1,q.2)) : List (Sym2 V))
/-- Simple nontrivial path list. -/
def goodPath (p : List V) : Prop := p.Nodup ∧ 2 ≤ p.length
end Erdos184.Bip
