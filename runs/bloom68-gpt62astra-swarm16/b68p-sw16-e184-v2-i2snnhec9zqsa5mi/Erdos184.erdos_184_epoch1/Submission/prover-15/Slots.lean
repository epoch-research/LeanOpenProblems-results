import Submission.PackedPath

/-! Indices of core paths and of their closure requests. -/
namespace Erdos184.Gluing
open SimpleGraph
variable {V S P : Type*} {G : SimpleGraph V}

/-- Underlying path of a slot. The first path of a pair is selected by `true`. -/
def base (one : S → PackedPath G) (left right : P → PackedPath G) : S ⊕ (P × Bool) → PackedPath G
  | .inl i => one i
  | .inr (i, true) => left i
  | .inr (i, false) => right i

/-- Initial vertex of a request to the routing oracle. -/
def source (one : S → PackedPath G) (left right : P → PackedPath G) : S ⊕ (P × Bool) → V
  | .inl i => (one i).dst
  | .inr (i, true) => (left i).dst
  | .inr (i, false) => (right i).src

/-- Final vertex of a request to the routing oracle. -/
def target (one : S → PackedPath G) (left right : P → PackedPath G) : S ⊕ (P × Bool) → V
  | .inl i => (one i).src
  | .inr (i, true) => (right i).dst
  | .inr (i, false) => (left i).src

/-- Group of connectors that will go into the same cycle. -/
def group : S ⊕ (P × Bool) → S ⊕ P
  | .inl i => .inl i
  | .inr (i, _) => .inr i

end Erdos184.Gluing