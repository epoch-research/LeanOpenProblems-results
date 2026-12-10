import Submission.ComparableAbsorption30.Complete
import Submission.TokenGraphStep.Geometry

/-!
# Bounded-degree comparable-edge absorption

A finite source graph is absorbed through physically disjoint original-edge
banks.  No output decomposition, online-step callback, or clearing oracle is an
input.  Auxiliary terminals may also occur internally in unrelated paths.
-/

set_option linter.style.openClassical false
open scoped Classical
open Finset SimpleGraph

namespace ComparableAbsorption30

variable {V : Type*} [Fintype V]

/-- The generic occupied-rectangle theorem discharges the only geometric input
of the concrete source-edge traversal. -/
theorem clearingAvailable (G F : SimpleGraph V) (N : V → Finset V)
    (prior : Finset (Sym2 V)) (M : ℕ) (hM : 3 ≤ M) :
    ClearingAvailable (Token.data G F N prior) M := by
  intro stored A B hkey hfreq hA hB hoccupied
  exact TokenGraphStep.exists_clearing_batch (Token.data G F N prior)
    (by norm_num) (by norm_num) stored hkey A B M hM hA hB hfreq hoccupied

/-- **Unconditional bounded-degree comparable absorption.**

Each owner has enough initially unused bank edges to cover all its source
incidences and a dense candidate list.  The output consists of actual original
cycle/edge pieces and the exact fresh spoke set they consume.  The common
potential bounds all online and terminal pieces together by `|E(F)|/M+12|T|M`.
Only incident owners need a bank-size or terminal-support hypothesis. -/
theorem exists_absorption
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
    (terminals : Finset V) (hterm : ∀ v, 0 < F.degree v → N v ⊆ terminals) :
    ∃ (spokes : Finset (Sym2 V)) (pieces : Finset G.Subgraph),
      spokes ⊆ Finset.univ.biUnion (fun v => neighborBank v (N v)) ∧
      Disjoint spokes F.edgeFinset ∧ Disjoint spokes prior ∧
      (∀ v, (spokes ∩ neighborBank v (N v)).card ≤ F.degree v) ∧
      (∀ H ∈ pieces, ColoredLift.GoodPiece H) ∧
      Set.PairwiseDisjoint (pieces : Set G.Subgraph) Subgraph.edgeSet ∧
      (⋃ H ∈ pieces, H.edgeSet) = (F.edgeFinset ∪ spokes : Set (Sym2 V)) ∧
      pieces.card ≤ F.edgeFinset.card / M + 12 * terminals.card * M := by
  exact exists_absorption_of_clearing G F hFG N prior howned hF hN hprior M hM hdegree
    hsupply terminals hterm (clearingAvailable G F N prior M hM)

end ComparableAbsorption30
