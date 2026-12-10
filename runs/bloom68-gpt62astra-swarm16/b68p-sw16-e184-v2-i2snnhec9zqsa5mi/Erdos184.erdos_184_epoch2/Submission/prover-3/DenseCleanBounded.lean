import Submission.DenseCleanSolvers
import Submission.BipBound
import Submission.Transport
import Submission.Greedy

/-! # Actual Bounded specialization of supporting dense peel costs -/
namespace EGDenseClean
open EGCyclePacking SimpleGraph
universe u

theorem bounded_cleanup {V : Type u} [Fintype V]
    (G H : SimpleGraph V) (C X Z U : Finset V) {k : ℕ}
    (hHG : H ≤ G) (hk : Bounded H k)
    (hX : Disjoint C X) (hZ : Disjoint C Z) (hU : U ⊆ C)
    (cov : ∀ a b, G.Adj a b → ¬ cross C X a b → ¬ cross C Z a b →
      ¬ reservoir C U a b → H.Adj a b) :
    Bounded G (k + 2*(C.card+X.card+Z.card) + 2*C.card + 2*U.card*(U.card.log2+1)) := by
  classical
  exact cleanup_solvers (fun {_} [_] => Bounded) (@EGBip.bounded_bip) (@EGGreedy.greedy_log_bound)
    (fun s hs h => Bounded.of_induce_of_support_subset s hs h) (fun h => h.mono)
    (fun hd hA hB => Bounded.sup hd hA hB) G H C X Z U hHG hk hX hZ hU cov

end EGDenseClean
