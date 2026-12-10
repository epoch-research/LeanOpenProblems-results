import Submission.HighPhaseDefs
import Submission.HighPorts
import Submission.HighRequests
import Submission.HighStarPaths

/-! # Statements for the two stages of high-degree path packing -/

namespace EG.High
open Finset SimpleGraph
open scoped Classical
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Type v}

/-- Result of closing a main path partition, including exact bounds on where non-primary edges
can come from. `marks` is the lifted-port zone (empty in the first main round). -/
structure MainResult (H goal : SimpleGraph V) (lab : V → K) (R T : Finset V)
    (marks U : Finset (Sym2 V)) (t : ℕ) (St : ℕ → Finset (Sym2 V) → Prop) where
  P : Finset (Finset (Sym2 V))
  used : Finset (Sym2 V)
  state : St (t+1) used
  old_subset : U ⊆ used
  packing : IsPacking goal P
  count : P.card ≤ 2 * Fintype.card V
  covers : ∀ e ∈ H.edgeSet, e ∈ packed P
  locates : ∀ e ∈ packed P, e ∈ H.edgeSet ∨ e ∈ marks ∨ CrossEdge lab R e ∨
    e ∈ used \ U ∧ LocalEdge lab R T e

/-- Numerical and geometric inputs after a link plan and ports have been selected. -/
structure MainReady (G H goal : SimpleGraph V) (D : PathPartition H) (lab : V → K) (L : Finset K)
    (S R T : Finset V) (N : V → Finset V) (r B : ℕ) (ports : PortSystem S R N B)
    (lift : Lifts ports D.path) (plan : LinkPlan lab D.path) (U : Finset (Sym2 V)) : Prop where
  scale : 64 ≤ r
  size : Fintype.card V ≤ r^1001
  parts : L.card ≤ r^7
  support_label : ∀ i x, x ∈ (D.path i).walk.support → lab x ∈ L
  no_active : ∀ i x, x ∈ (D.path i).walk.support → x ∉ R
  prim_le : H ≤ goal
  port_label : ∀ x ∈ S, ∀ y ∈ N x, lab y = lab x
  term_a : ∀ i, lift.a i ∈ T
  term_b : ∀ i, lift.b i ∈ T
  b_le : B ≤ r^150
  link_load : ∀ x, (univ.filter (fun i => x ∈ feet (plan.link i))).card ≤ r^630
  link_ok : ∀ i e, e ∈ plan.link i → e ∈ goal.edgeSet ∧ e ∉ H.edgeSet ∧ CrossEdge lab R e
  ports_ok : ∀ e ∈ ports.reserved, e ∈ goal.edgeSet ∧ e ∉ H.edgeSet ∧ e ∈ U
  local_ok : ∀ e ∈ G.edgeSet, e ∉ U → LocalEdge lab R T e → e ∈ goal.edgeSet ∧ e ∉ H.edgeSet

/-- Result for the short star-path stage. -/
structure StarResult (H : K → SimpleGraph V) (goal : SimpleGraph V) (lab : V → K) (L : Finset K)
    (R : Finset V) (U : Finset (Sym2 V)) (t : ℕ) (St : ℕ → Finset (Sym2 V) → Prop) where
  P : Finset (Finset (Sym2 V))
  used : Finset (Sym2 V)
  state : St (t+1) used
  old_subset : U ⊆ used
  packing : IsPacking goal P
  count : P.card ≤ 4 * Fintype.card V
  covers : ∀ q ∈ L, ∀ e ∈ (H q).edgeSet, e ∈ packed P
  locates : ∀ e ∈ packed P, (∃ q ∈ L, e ∈ (H q).edgeSet) ∨
    e ∈ used \ U ∧ LocalEdge lab R univ e

end EG.High
