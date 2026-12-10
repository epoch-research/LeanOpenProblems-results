import Submission.HNCat.BasicGeom
import Submission.HNCat.Seams
import Submission.HNCat.TriangleIsolation
import Submission.HNCat.ArmEnd

/-! The triangle branch, with the actual geometric lemmas of `BasicGeom`.
Only the two cycle exclusions are left as inputs to the final implication. -/
namespace HNCat.TriangleIntegration
open Set SimpleGraph Seams

theorem traceGeometry (M : OpenModel) : TraceGeometry M :=
  ⟨exists_sixty_invariant_regular_angles M, two_parent_exclusion, regular_sixty_disjoint,
    link_unit_exclusion⟩

theorem false_of_no_C4_C5 (M : OpenModel)
    (no4 : ∀ z, (cycleGraph 4).Free (linkGraph M z))
    (no5 : ∀ z, (cycleGraph 5).Free (linkGraph M z)) : False := by
  have H := traceGeometry M
  obtain ⟨z, _, i, j, k, hij, hjk, hki⟩ := exists_triangle_seams M
    (fun _ _ hc hs _ ha _ hb ↦ dist_le_one_of_preconnected_supp hc hs ha hb)
    (triple_closed_totallyDisconnected M)
    (fun z ↦ triangleOnly_of_no_C4_C5 _ (no4 z) (no5 z)) (isDiscrete_triangleAt H)
  exact connected_seam_triangle_false H
    (fun hc hs ha hb h₁ h₂ ↦ strict_crossing hc hs ha hb h₁ h₂) binary_active_locally_monochrome
    (dist_circleMap_sixty z) regular_parent_exclusion ⟨hij.1, hjk.1, hki.1⟩
    (pairArm_of_connectedComponentIn_nontrivial hij.2)
    (pairArm_of_connectedComponentIn_nontrivial hjk.2)
    (pairArm_of_connectedComponentIn_nontrivial hki.2)

end HNCat.TriangleIntegration
