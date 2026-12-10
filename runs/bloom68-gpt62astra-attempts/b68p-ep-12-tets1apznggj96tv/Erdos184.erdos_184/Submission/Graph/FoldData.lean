import Submission.Graph.RoutesMany

/-! # Interface for folding the boundary of an expanding vertex set -/

namespace CyclePartition

/-- All edges with at least one port in `Q`. -/
noncomputable def touching (Q : Vertices) (F : Edges) : Edges :=
  open scoped Classical in F.filter fun e => ∃ x ∈ Q, x ∈ e

/-- A vertex identification which is lossless on forward edges and folds only
vertices in `Q`. The load bound is needed only on nontrivial fibers. -/
structure FoldMap (S Q : Vertices) (F : Edges) (f : ℕ → ℕ) (d : ℕ) : Prop where
  host : On S F
  part : Q ⊆ S
  fibers : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x ≠ y → x ∈ Q ∧ y ∈ Q
  loopless : ∀ x y, s(x,y) ∈ F → f x ≠ f y
  edgeInj : Set.InjOn (Sym2.map f) (↑F : Set (Sym2 ℕ))
  portLoad : ∀ x ∈ Q, (∃ y ∈ S, x ≠ y ∧ f x = f y) → (Routes.incident F x).card ≤ d

/-- Ample space to realize batches of splices. `M` bounds the number of forward
edges touching the part, `p` the number of distinct images of its vertices,
`d` the terminal load, `T` the internal visit cap, and `L` the path length. -/
structure SpliceRoom (Q : Vertices) (s : ℝ) (M p d T L : ℕ) : Prop where
  pos : 0 < T
  length : 2 * ⌈(Q.card : ℝ)/s⌉₊ ≤ L
  space : ((16 * (T + d + (p+1)*(L+5) + ((2*M+1)*(L+1))/T + 1) : ℕ) : ℝ) < s / 2

end CyclePartition
