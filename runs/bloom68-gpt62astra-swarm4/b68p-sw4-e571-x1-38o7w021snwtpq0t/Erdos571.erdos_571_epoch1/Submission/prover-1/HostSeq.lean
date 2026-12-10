import FormalConjecturesUtil

/-!
# Sequences of finite bipartite hosts and dense refinements

The scale `D` is an upper bound on the maximum degree. `Dense` means a positive fraction
of `n*D` edges, not of `n^2`. Vertex numbering and the proper coloring are inherited by a
refinement, so subsequent link lifts do not require any change of vertex labels.
-/

namespace Erdos571

open Filter SimpleGraph

structure HostSeq where
  n : ℕ → ℕ
  D : ℕ → ℕ
  G : (i : ℕ) → SimpleGraph (Fin (n i))
  color : (i : ℕ) → Fin (n i) → Bool
  proper : ∀ i v w, (G i).Adj v w → color i v ≠ color i w

namespace HostSeq


open scoped Classical in
/-- A positive edge fraction relative to the given scales, with a natural reciprocal constant. -/
def Dense (S : HostSeq) := ∃ C : ℕ, ∀ᶠ i in atTop, S.n i * S.D i ≤ C * (S.G i).edgeFinset.card

open scoped Classical in
def Bounded (S : HostSeq) := ∀ i v, (S.G i).degree v ≤ S.D i

def Grows (S : HostSeq) (x : ℝ) := ∀ A : ℕ, ∀ᶠ i in atTop, (A : ℝ) * (S.n i : ℝ)^x ≤ (S.D i : ℝ)

/-- An arbitrary passage to a subsequence and edge restriction. -/
structure Step (S : HostSeq) where
  index : ℕ → ℕ
  strict : StrictMono index
  G : (i : ℕ) → SimpleGraph (Fin (S.n (index i)))
  le : ∀ i, G i ≤ S.G (index i)

/-- Make the sequence of restricted graphs from a step. -/
def Step.out {S : HostSeq} (F : S.Step) : HostSeq where
  n i := S.n (F.index i)
  D i := S.D (F.index i)
  G := F.G
  color i := S.color (F.index i)
  proper i _ _ h := S.proper (F.index i) _ _ (F.le i h)

/-- A dense refinement. -/
abbrev Ref (S : HostSeq) := {F : Step S // F.out.Dense}

end HostSeq
end Erdos571
