import Submission.TipDecode

namespace Erdos548.Tip
open SimpleGraph Finset
structure Rooting {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (r : V) where
  par : V → V
  order : List V
  perm : order.Perm ((univ.erase r).toList)
  adj : ∀ c, c ≠ r → T.Adj (par c) c
  ready : CyclicTips.Ready {r} (order.map (fun c => (par c,c)))
  count : ∀ v, ((univ.erase r).filter (fun c => par c = v)).card =
    (T.degree v - 1) + (if v = r then 1 else 0)
end Erdos548.Tip
