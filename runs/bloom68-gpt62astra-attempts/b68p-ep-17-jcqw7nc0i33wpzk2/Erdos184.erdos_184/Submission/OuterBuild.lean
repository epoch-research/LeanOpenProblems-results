import Submission.OuterBuildQuotient

/-!
# Exterior pairing and contraction

The exterior ledger has three summands: the real lifts of the simple child,
the paired crossing triples, and the shell (left separate for payment).
-/

namespace EG184

namespace OuterBuild

noncomputable def build (g : Region) : OuterData g where
  Q := quotientData g
  P := tripleData g
  smaller := vertices_smaller g
  loss := vertices_loss g
  account := by
    change (quotientEdges g).val.map (lift g) + (∑ t ∈ triples g, t.edges) + (shell g).val = g.outer.val
    rw [map_lift, actual_account]

theorem order_eq (g : Region) : (build g).Q.V.card = g.m - g.s + g.T.card + g.us.card := vertices_card g

theorem order_le (g : Region) : (build g).Q.V.card ≤ g.m - g.s/2 := vertices_le g

end OuterBuild

theorem outerData_exists (g : Region) : Nonempty (OuterData g) := ⟨OuterBuild.build g⟩

end EG184
