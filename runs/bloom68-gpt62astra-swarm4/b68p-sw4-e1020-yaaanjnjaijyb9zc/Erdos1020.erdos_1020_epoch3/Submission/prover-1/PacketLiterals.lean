import Submission.PacketWire
import Submission.PacketPrefix
import Mathlib.Tactic.ToExpr

/-!
# Compact input literals for the finite checker

These term elaborators only quote DATA constructors. They return `Tree` and
`Cuts`, not proofs. Their output is checked by the kernel and all semantic,
accounting and geometric checks on it are still proved by `decide +kernel`.
This avoids normalizing a bitstream parser during proof replay.
-/
namespace Erdos1020.RankFourFlow.Wire
open Lean Elab Term

deriving instance ToExpr for Cut
deriving instance ToExpr for Cuts
deriving instance ToExpr for Tree

elab "cutData% " ib:num wb:num d:num buf:num : term =>
  return toExpr <| cuts ib.getNat wb.getNat d.getNat buf.getNat

elab "boxData% " ib:num wb:num d:num buf:num : term =>
  return toExpr <| tree ib.getNat wb.getNat d.getNat buf.getNat
end Erdos1020.RankFourFlow.Wire
