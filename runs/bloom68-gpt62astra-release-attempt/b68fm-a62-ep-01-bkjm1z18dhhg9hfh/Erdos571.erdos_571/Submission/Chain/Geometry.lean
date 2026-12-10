import Submission.Chain.GeometryDecode
import Submission.Chain.GeometryLeaves
import Submission.Chain.GeometryPlacement

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Geometry of short-pin chains

Import this module for all the results, in namespace `SC`.

* `guard_tree`, `chain_tree`, `intGuard_tree`, `path_tree` prove `Form.Tree`
  (validity, the nonempty-cut condition, and the Euler count).
* `chain_edges_card`, `chain_roots_card` are the `Shape` counts. The two
  corresponding `guard_*_card` formulas include the optional boundary flags.
* `GeometryRoles`, `GeometryMem`, `GeometryEdges`, and `GeometryBlocks` give
  role equality, side, membership, edge classification, and disjointness tests.
* `intGuard_verts_subset`, `intGuard_edges_subset`, `intGuard_inner_subset`,
  and `intGuard_fits` use identity on labels, not a relabelling of the guard.
* `intGuard_glue_*`, `intGuard_inter_left_verts`, `intGuard_inter_right_verts`
  describe the complement assembly. `guard_root_leaf` gives the private parents.
* `guard_inner_pin_path` exposes a site on a proper, positioned short path;
  `intGuard_split_verts` and `intGuard_split_edges` give the decoding cover
  once that site is fixed. Absent pieces are empty, not zero-length guards.
-/
namespace SC
open Finset
open scoped Classical
noncomputable section

theorem chain_verts_card {k m l h} (hk : 2 ≤ k) (hh : 0 < h) :
    (chain k m l h).verts.card = wholeEdges k m l h + 1 := by
  rw [← (chain_tree (m:=m) (l:=l) hk hh).2.2, chain_edges_card hk hh]

theorem chain_inner_card {k m l h} (hk : 2 ≤ k) (hh : 0 < h) :
    (chain k m l h).inner.card = wholeEdges k m l h + 1 - cuts m l h := by
  rw [Form.inner,card_sdiff_of_subset (chain_tree hk hh).1.1,chain_verts_card hk hh,chain_roots_card hk hh]

end
end SC
