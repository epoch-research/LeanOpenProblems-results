import Submission.UnitFrontierCapacity
import Submission.UnitFrontierReservoir

/-!
# Unit frontier: complete finite local source inequalities

Main namespace: `Erdos571.UnitFrontier`.

* `unit_source_leaf_exact`: UNIT consumption with cutoff `(a+1)u-a+1`
  and error `(u-1)/d`, using the actual pruned source, with no collision loss.
* `unit_source_leaf_at`: the same rule for an arbitrarily named root.
* `homogeneous_prefix_exact`: direct homogeneous b-input promotion with cutoff
  `(ba+1)u+(b-1)m-a+1`, actual source order `K=b(|S|-3)+3`, and error
  `(choose(K,2)+u-1)/d`.
* `PrefixSource.ofDegreeTwo` / `prefixAt`: build the complete source prefix
  certificate from leaf, degree-two, adjacency, and protected-output geometry.
* `homogeneous_prefix_at`: direct promotion for an arbitrarily named root.
* `homogeneous_stem_moment`: DERIVED sharing given `(X,Y)` under the true
  oriented stationary two-step law, retaining every old whole-Q coordinate.
* `unit_restore`, `fan_restore`, `joint_restore_power`: actual physical
  whole-copy selection and literal pattern assembly, across all roles/petals.
* `joint_slides`: the correlated JS recurrence on literal typed source labels.
* `leaf_cut_exact`: the full incident cut is exactly `(L,m)=(1,1)`.
* `tail_eq_capacity`: equality with a genuine finite maximum capacity when
  the input interior is nonempty; empty-interior semantics remain explicit.
* `leaf_source_marking`: direct use of the strict-leaf/protected-anchor source
  certificate in actual-edge reservoir marking, in either orientation.

Both prescribed orientations are supported. Host nonemptiness, positive
minimum degree, `d>0`, `u>=1`, and (for restoration) `b>=1` are explicit.
Singleton remainders, absent nonport blocks, and empty input interiors are
not silently excluded. All probabilities are unconditioned stationary source
probabilities with orientation normalization only.

This module does NOT prove a universal low-beta upper, productive-label
coverage, a P2/P3-light normal form, the multi-arm absorption inequality FA,
or the final controlled private-fan base. Those are distinct scope items.
-/
