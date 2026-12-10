import Submission.CubeDefs
import Submission.PureCubeReplay0
import Submission.PureCubeReplay1
import Submission.PureCubeReplay2
import Submission.PureCubeReplay3
import Submission.PureCubeReplay4
import Submission.PureCubeReplay5
import Submission.PureCubeReplay6

/-! # The pure four-block inequality

Write `P` for the total number of tails and `Q` for the number of gaps.
The three-tail minima test puts each downset inside one of 56 masks
(`PureCubeCover`). All masks have size at most 37, so `Q ≥ 81` already
suffices. Intersecting those masks with an upper bound on the possible tails
gives the tighter cardinality estimates used below.

The check assumes a strict violation `148*Q < 81*P`. Its state has a lower
mask `g` for gaps, a lower mask `h` for non-gaps, and an upper bound `p`
for `P`. If `148*|g ∪ ↑x| ≥ 81*p`, then `x` cannot be a gap; its whole
down-cone may be added to `h`. For a hypothetical tail, add its protected
fiber top to the non-gaps. If the resulting downset contains a complementary
three-cell diagonal, the tail is impossible and its up-cone is deleted.
Otherwise the certificate can split on the gap status of another cell.

`from_roots` sorts a witness in the first occupied cell orbit. There are
35 such root cases and one empty case. The supplied trees have 4,368 binary
splits. All tables, cuts, prices and checkpoint transitions used by the
proof are checked in Lean. -/
open Erdos1020.Blocks.Cube.Pure

theorem cube_bound : Erdos1020.Blocks.Cube.Bound := by
  apply from_roots
  intro k
  fin_cases k
  · exact fun _ _ => @root0 _ _
  · exact fun _ _ => @root1 _ _
  · exact fun _ _ => @root2 _ _
  · exact fun _ _ => @root3 _ _
  · exact fun _ _ => @root4 _ _
  · exact fun _ _ => @root5 _ _
  · exact fun _ _ => @root6 _ _
  · exact fun _ _ => @root7 _ _
  · exact fun _ _ => @root8 _ _
  · exact fun _ _ => @root9 _ _
  · exact fun _ _ => @root10 _ _
  · exact fun _ _ => @root11 _ _
  · exact fun _ _ => @root12 _ _
  · exact fun _ _ => @root13 _ _
  · exact fun _ _ => @root14 _ _
  · exact fun _ _ => @root15 _ _
  · exact fun _ _ => @root16 _ _
  · exact fun _ _ => @root17 _ _
  · exact fun _ _ => @root18 _ _
  · exact fun _ _ => @root19 _ _
  · exact fun _ _ => @root20 _ _
  · exact fun _ _ => @root21 _ _
  · exact fun _ _ => @root22 _ _
  · exact fun _ _ => @root23 _ _
  · exact fun _ _ => @root24 _ _
  · exact fun _ _ => @root25 _ _
  · exact fun _ _ => @root26 _ _
  · exact fun _ _ => @root27 _ _
  · exact fun _ _ => @root28 _ _
  · exact fun _ _ => @root29 _ _
  · exact fun _ _ => @root30 _ _
  · exact fun _ _ => @root31 _ _
  · exact fun _ _ => @root32 _ _
  · exact fun _ _ => @root33 _ _
  · exact fun _ _ => @root34 _ _
  · exact fun _ _ => @root35 _ _
