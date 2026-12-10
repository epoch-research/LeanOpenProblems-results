import Submission.Paths
import Submission.Routing
import Submission.Fits

/-! Shared data for cyclic lists of disjoint paths joined by internal connector paths. -/

open SimpleGraph Finset
open scoped Classical
namespace EG184

variable {V : Type*} [Fintype V]

/-- A nonempty cyclically ordered list of oriented pieces. The connector after i
joins its last vertex to the first vertex of the cyclic successor. -/
structure RingBlock (G : SimpleGraph V) where
  size : ℕ
  pos : 0 < size
  path : Fin size → PathPiece G
  nontriv : ∀ i, (path i).src ≠ (path i).dst
  separate : Pairwise fun i j => Disjoint (path i).walk.support.toFinset (path j).walk.support.toFinset

noncomputable def RingBlock.next {G : SimpleGraph V} (B : RingBlock G) (i : Fin B.size) : Fin B.size :=
  ⟨(i.val + 1) % B.size, Nat.mod_lt _ B.pos⟩

noncomputable def RingBlock.vertices {G : SimpleGraph V} (B : RingBlock G) : Finset V :=
  univ.biUnion fun i => (B.path i).walk.support.toFinset

noncomputable def RingBlock.graph {G : SimpleGraph V} (B : RingBlock G) : SimpleGraph V :=
  ⨆ i, Routing.footprint (B.path i).walk

/-- A schedule for covering the edges of `F` by rings after linking their paths
inside clusters. Edges not present in a ring are paid as singletons. -/
structure RingPlan (F : SimpleGraph V) (W : Finset V) (P : Finpartition W) where
  count : ℕ
  block : Fin count → RingBlock F
  cluster (i : Fin count) (j : Fin (block i).size) : Finset V
  member : ∀ i j, cluster i j ∈ P.parts
  ends : ∀ i j, ((block i).path j).dst ∈ cluster i j ∧
    ((block i).path ((block i).next j)).src ∈ cluster i j
  disj : Pairwise fun i j => Disjoint (block i).graph (block j).graph

namespace RingPlan
variable {F : SimpleGraph V} {W : Finset V} {P : Finpartition W}
variable (T : RingPlan F W P)
noncomputable def covered : SimpleGraph V := ⨆ i, (T.block i).graph
noncomputable def singles : ℕ := (F \ T.covered).edgeFinset.card
abbrev Labels := (i : Fin T.count) × Fin (T.block i).size
noncomputable def exits (ij : T.Labels) : V := ((T.block ij.1).path ij.2).dst
noncomputable def entries (ij : T.Labels) : V := ((T.block ij.1).path ((T.block ij.1).next ij.2)).src
noncomputable def load (x : V) : ℕ := (univ.filter fun ij : T.Labels => T.exits ij = x ∨ T.entries ij = x).card
end RingPlan

/-- A homogeneous (large minimum degree) bound. -/
def HomStatement.{u} : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
  (∀ x, (Fintype.card V : ℝ) ^ (1 - 1/10000 : ℝ) ≤ G.degree x) → Fits G (K * Fintype.card V)

/-- Absorption of low maximum-degree attachments (no assumption on the
ambient order except the upper scale N). The returned graph K is consumed
from the core; only its max degree matters to the next operation. -/
def ThinStatement.{u} : Prop := ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
  ∀ {V : Type u} [Fintype V] (N : ℕ) (_ : N₀ ≤ N) (_ : Fintype.card V ≤ N)
    (H F : SimpleGraph V) (W : Finset V),
    (∀ x ∈ W, (N : ℝ) ^ (1 - 6 * pruneExponent) ≤ (degInto H W x : ℝ)) →
    (∀ ⦃x y⦄, F.Adj x y → ((x ∈ W ∧ y ∉ W) ∨ (y ∈ W ∧ x ∉ W))) →
    (∀ x, (F.degree x : ℝ) ≤ (N : ℝ) ^ (1 - 72 * pruneExponent)) →
    ∃ K ≤ H, K.support ⊆ (W : Set V) ∧ (∀ x, (K.degree x : ℝ) ≤ c * (N : ℝ) ^ (1 - 30 * pruneExponent)) ∧ Fits (F ⊔ K) (c * N)

end EG184
