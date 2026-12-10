import Submission.ComparableAbsorption30.Run
import Submission.ComparableAbsorption30.Ledger

/-!
# Bounded-degree comparable absorption: complete physical-edge accounting

All graph, history, bank and terminal-cleanup obligations are discharged here.
The geometric clearing lemma is the sole local input to this version, and is
supplied by the standalone occupied-rectangle theorem in the public root module.
-/

set_option linter.style.openClassical false
open scoped Classical
open Finset SimpleGraph

namespace ComparableAbsorption30

variable {V : Type*} [Fintype V]

/-- Consume every edge of a bounded-degree source graph using two fresh owned
spokes per token.  The returned pieces are genuine original subgraphs, and their
edge union is precisely the sources plus the newly spent spokes.  Previously
spent resources are never recycled, including after an online cycle is emitted.

The stronger shared-potential bound counts emitted cycles and terminal cleanup
jointly: the source-edge term is `|E(F)| / M`, not twice that quantity. -/
theorem exists_absorption_of_clearing
    (G F : SimpleGraph V) (hFG : F ≤ G) (N : V → Finset V)
    (prior : Finset (Sym2 V))
    (howned : Pairwise (fun u v => Disjoint (neighborBank u (N u))
      (neighborBank v (N v))))
    (hF : ∀ v, Disjoint F.edgeFinset (neighborBank v (N v)))
    (hN : ∀ u a, a ∈ N u → G.Adj u a)
    (hprior : Disjoint F.edgeFinset prior)
    (M : ℕ) (hM : 3 ≤ M) (hdegree : ∀ v, F.degree v ≤ M)
    (hsupply : ∀ v, 0 < F.degree v →
      64 * M + ((prior ∩ neighborBank v (N v)).card + F.degree v) + 2 ≤ (N v).card)
    (terminals : Finset V) (hterm : ∀ v, 0 < F.degree v → N v ⊆ terminals)
    (hclear : ClearingAvailable (Token.data G F N prior) M) :
    ∃ (spokes : Finset (Sym2 V)) (pieces : Finset G.Subgraph),
      spokes ⊆ Finset.univ.biUnion (fun v => neighborBank v (N v)) ∧
      Disjoint spokes F.edgeFinset ∧ Disjoint spokes prior ∧
      (∀ v, (spokes ∩ neighborBank v (N v)).card ≤ F.degree v) ∧
      (∀ H ∈ pieces, ColoredLift.GoodPiece H) ∧
      Set.PairwiseDisjoint (pieces : Set G.Subgraph) Subgraph.edgeSet ∧
      (⋃ H ∈ pieces, H.edgeSet) = (F.edgeFinset ∪ spokes : Set (Sym2 V)) ∧
      pieces.card ≤ F.edgeFinset.card / M + 12 * terminals.card * M := by
  obtain ⟨state, _, hvalid, hcover, _, _, hpotential⟩ :=
    exists_run_of_clearing_available hFG howned hF hN hprior M hM hdegree hsupply hclear
  obtain ⟨spokes, hspokes, hspokesF, hspokesPrior, hphysical, hbudget⟩ :=
    Token.history_physical_ledger state.created howned hF hvalid.source_injective hcover
  obtain ⟨pieces, hgood, hpair, hedges, hcard⟩ :=
    exists_completed_family M hM hdegree terminals hterm state hvalid
  refine ⟨spokes, pieces, hspokes, hspokesF, hspokesPrior, hbudget, hgood, hpair, ?_, ?_⟩
  · rw [hedges, hphysical, Finset.coe_union]
  · exact hcard.trans (Nat.add_le_add_right hpotential (12 * terminals.card * M))

end ComparableAbsorption30
