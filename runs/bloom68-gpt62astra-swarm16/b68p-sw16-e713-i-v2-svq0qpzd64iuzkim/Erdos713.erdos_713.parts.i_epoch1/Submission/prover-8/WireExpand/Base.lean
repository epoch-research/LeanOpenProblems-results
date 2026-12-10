import FormalConjecturesUtil

/-! # Ordinary-label safe routes and compact decorated skeletons -/

namespace Erdos713.WireExpand

variable {P V D : Type*}

/-- A route with the two endpoint states not repeated in `inside`. -/
structure Route (lab : V → Finset P) (adj : V → V → Prop) (a z : V) (len : ℕ)
    (avoid : Finset P) where
  inside : List V
  length_eq : inside.length + 1 = len
  chain : (a :: inside ++ [z]).IsChain adj
  apart : (a :: inside ++ [z]).Pairwise (fun x y => Disjoint (lab x) (lab y))
  safe : ∀ x ∈ inside, Disjoint (lab x) avoid

/-- A compressed chain, with aligned boundary states (`src`, `dst`) and pairwise disjoint
state and footprint labels. Only interior states and atom footprints need avoid the list. -/
structure Skeleton (src dst : D → V) (lab : V → Finset P) (foot : D → Finset P)
    (a z : V) (k : ℕ) (avoid : Finset P) where
  word : List D
  length_eq : word.length = k
  connect : (a :: word.map dst) = word.map src ++ [z]
  apart : (a :: word.map dst).Pairwise (fun x y => Disjoint (lab x) (lab y))
  foot_apart : (word.map foot).Pairwise Disjoint
  cross : ∀ d ∈ word, ∀ x ∈ (a :: word.map dst), Disjoint (foot d) (lab x)
  safeFoot : ∀ d ∈ word, Disjoint (foot d) avoid
  safeState : ∀ x ∈ (word.map src).tail, Disjoint (lab x) avoid

end Erdos713.WireExpand
