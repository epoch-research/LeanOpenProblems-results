import FormalConjecturesUtil

namespace EG
open SimpleGraph Function
universe u v

/-- A threading of a subset of the edges in which the next vertex is strictly
between the current two ranks, except at the marked breaks. -/
structure PathSeed {V : Type u} (G : SimpleGraph V) (E : Type v) where
  src : E → V
  dst : E → V
  adj : ∀ e, G.Adj (src e) (dst e)
  inject : Injective (fun e => s(src e, dst e))
  next : Equiv.Perm E
  follows : ∀ e, src (next e) = dst e
  rank : V → ℕ
  bad : E → Prop
  shrink : ∀ e, ¬bad e →
    (rank (src e) < rank (dst (next e)) ∧ rank (dst (next e)) < rank (dst e)) ∨
    (rank (dst e) < rank (dst (next e)) ∧ rank (dst (next e)) < rank (src e))

end EG
