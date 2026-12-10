import Submission.EG184.Paths184

/-! The return-path interface in the approximate CFS packing argument.
The two real budgets allow both the paper's powers and concrete finite bounds.
Only eight forbidden vertices are asked for, using the four-ends path partition. -/
open SimpleGraph
open scoped Classical

namespace EG184Work.CFS
variable {V : Type*} {G : SimpleGraph V}

/-- Edges both of whose ends belong to the reservoir. -/
def Internal (U : Finset V) (e : Sym2 V) : Prop := ∀ v ∈ e, v ∈ U

/-- Every vertex other than the two endpoints lies in the specified set. -/
def InteriorIn {x y : V} (p : G.Walk x y) (T : Finset V) : Prop :=
  ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ T

/-- In particular the path is **not** the direct edge, even if `x` and `y` are adjacent. -/
structure Return {x y : V} (p : G.Walk x y) (T : Finset V) (L : ℝ) : Prop where
  simple : p.IsPath
  nontrivial : 1 < p.length
  short : (p.length : ℝ) ≤ L
  inside : InteriorIn p T

/-- The sampled-reservoir API needed for the deterministic packing. The forbidden
edges really are graph edges internal to `U`; in particular the oracle does not
need to be resilient to deletions of arbitrary edges incident to the endpoints. -/
def ReturnOracle (G : SimpleGraph V) (U : Finset V) (L B : ℝ) : Prop :=
  ∀ (x y : V), x ∉ U → y ∉ U → x ≠ y →
    ∀ (W : Finset V), W ⊆ U → W.card ≤ 8 → ∀ (E : Finset (Sym2 V)),
      (∀ e ∈ E, e ∈ G.edgeSet ∧ Internal U e) → (E.card : ℝ) ≤ B →
      ∃ p : G.Walk x y, Return p (U \ W) L ∧ ∀ e ∈ p.edges, e ∉ E

end EG184Work.CFS
