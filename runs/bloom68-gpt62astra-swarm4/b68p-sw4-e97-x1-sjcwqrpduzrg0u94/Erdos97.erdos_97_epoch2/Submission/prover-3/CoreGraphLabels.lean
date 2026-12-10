import Submission.CoreGraphCert

/-!
# The four neighbor labels

The certifier compared pairs (target signed row, residue of the shift). Translation in
`ZMod N` does not change this comparison, so the same four links work in every sector.
-/

namespace E97Core.Graph
open GraphCert

/-- Four explicit neighbor indices, independent of the Euclidean coordinates. -/
def neighborIdx (p : Idx) (t : Fin 4) : Idx :=
  ((lookup p.1 t).target, p.2 + ((lookup p.1 t).offset : ZMod N))

theorem neighborIdx_injective (p : Idx) : Function.Injective (neighborIdx p) := by
  intro t u h
  by_contra htu
  apply separated p.1 t u htu
  have hb : (lookup p.1 t).target = (lookup p.1 u).target := congrArg Prod.fst h
  have hd : ((lookup p.1 t).offset : ZMod N) = ((lookup p.1 u).offset : ZMod N) :=
    add_left_cancel (show p.2 + _ = p.2 + _ from congrArg Prod.snd h)
  exact Prod.ext hb ((ZMod.intCast_eq_intCast_iff' _ _ N).mp hd)

end E97Core.Graph
