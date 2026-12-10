import Submission.LateInputs
import Submission.HighStageDefs

/-! # The primary scope of a main round -/

namespace EG.High
open SimpleGraph Finset
set_option linter.style.openClassical false
open scoped Classical
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Type v}
variable {G : SimpleGraph V} {lab : V → K} {L : Finset K} {r t₀ : ℕ}

/-- Only primary edges satisfying the residual type certificate need be requested. -/
noncomputable def mainScope (d : Pools.Data G lab L (r^400) t₀)
    (S A : Finset V) (prev : Finset (Finset (Sym2 V))) (M : Finset (Sym2 V)) : SimpleGraph V :=
  fromEdgeSet {e | e ∈ G.edgeSet ∧ (∃ x ∈ S, ∃ y ∈ A, e = s(x,y)) ∧ e ∉ packed prev ∧ e ∉ M ∧
    (∀ x ∈ e, lab x ∈ L) ∧ ((Sym2.map lab e).IsDiag ∨ e ∈ Pools.undir (d.ord (Sym2.map lab e)))}

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_mainScope {d : Pools.Data G lab L (r^400) t₀} {S A : Finset V}
    {prev : Finset (Finset (Sym2 V))} {M : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ (mainScope d S A prev M).edgeSet ↔
      e ∈ G.edgeSet ∧ (∃ x ∈ S, ∃ y ∈ A, e = s(x,y)) ∧ e ∉ packed prev ∧ e ∉ M ∧
      (∀ x ∈ e, lab x ∈ L) ∧ ((Sym2.map lab e).IsDiag ∨ e ∈ Pools.undir (d.ord (Sym2.map lab e))) := by
  rw [mainScope, edgeSet_fromEdgeSet, Set.mem_sdiff]
  exact ⟨And.left, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet h.1⟩⟩

variable {S A R₀ R₁ : Finset V} {lo star : Finset (Finset (Sym2 V))} {St : ℕ → Finset (Sym2 V) → Prop}

/-- Closed paths in the first round with the empty port system; the specified protected marks
are excluded *from the primary graph*, even though no chosen first-round path uses a port. -/
noncomputable abbrev FirstStage (d : Pools.Data G lab L (r^400) (r^416)) (A : Finset V)
    (e : EarlySpend G lab S R₀ R₁ r St lo star) :=
  MainResult (mainScope d S A (lo ∪ star) e.ports.reserved) (G.deleteEdges (packed (lo ∪ star)))
    lab R₁ univ ∅ (e.used ∪ e.ports.reserved) 2 St

/-- The second primary scope and its ported closure. -/
noncomputable abbrev SecondStage (d : Pools.Data G lab L (r^400) (r^416)) (A : Finset V)
    (e : EarlySpend G lab S R₀ R₁ r St lo star) (f : FirstStage d A e) :=
  MainResult (mainScope d S R₁ (lo ∪ star ∪ f.P) e.ports.reserved) (G.deleteEdges (packed (lo ∪ star ∪ f.P)))
    lab R₀ (univ \ S) e.ports.reserved f.used 3 St

end EG.High
