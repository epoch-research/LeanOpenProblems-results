import FormalConjecturesUtil

/-! A representation-independent certificate for the short-pole length-k extension. -/
namespace Erdos571
open SimpleGraph
variable {U V : Type*}

/-- Color-normalized endpoints: with a proper `side`, `rlLeft` has side false,
`rlRight` has side true. Hence edge chains are oriented consistently under petals. -/
noncomputable def rlLeft (H : SimpleGraph U) (side : U → Bool) (e : H.edgeSet) : U :=
  if side e.val.out.1 then e.val.out.2 else e.val.out.1
noncomputable def rlRight (H : SimpleGraph U) (side : U → Bool) (e : H.edgeSet) : U :=
  if side e.val.out.1 then e.val.out.1 else e.val.out.2

/-- There are old branches, two short poles, and private interiors indexed by
unoriented old edges. Arrays certify adjacency along the full edge chains. -/
structure RLRoute (H : SimpleGraph U) (side : U → Bool) (k : ℕ) (G : SimpleGraph V) where
  branch : U ↪ V
  pole : Bool ↪ V
  wire : (H.edgeSet × Fin (k-1)) ↪ V
  bp : ∀ u b, branch u ≠ pole b
  bw : ∀ u a, branch u ≠ wire a
  pw : ∀ b a, pole b ≠ wire a
  spoke : ∀ u, G.Adj (pole (side u)) (branch u)
  chain : H.edgeSet → Fin (k+1) → V
  left : ∀ e, chain e 0 = branch (rlLeft H side e)
  right : ∀ e, chain e (Fin.last k) = branch (rlRight H side e)
  middle : ∀ e (i : Fin (k-1)), chain e ⟨i.val+1, by omega⟩ = wire (e,i)
  step : ∀ e (i : Fin k), G.Adj (chain e i.castSucc) (chain e i.succ)

end Erdos571
