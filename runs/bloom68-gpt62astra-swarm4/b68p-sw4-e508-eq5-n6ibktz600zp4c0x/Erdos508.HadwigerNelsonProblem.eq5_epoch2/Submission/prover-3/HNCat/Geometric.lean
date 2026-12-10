import Submission.HNCat.BasicGeom
import Submission.HNCat.Seams
import Submission.HNCat.NoC5
import Submission.HNCat.TriangleIsolation
import Submission.HNCat.ArmEnd

namespace HNCat.Geometric

/-- If every link graph is C4-free, the seam theorem forces a link triangle
with three nontrivial connected arms, contradicting the arm obstruction. -/
theorem false_of_no4 (M : OpenModel)
    (h4 : ∀ o, (SimpleGraph.cycleGraph 4).Free (Seams.linkGraph M o)) : False := by
  have H : TraceGeometry M :=
    ⟨exists_sixty_invariant_regular_angles M, two_parent_exclusion,
      regular_sixty_disjoint, link_unit_exclusion⟩
  obtain ⟨o, _, i, j, k, hij, hjk, hki⟩ := Seams.exists_triangle_seams M
    (fun _ _ hc hs _ ha _ hb ↦ dist_le_one_of_preconnected_supp hc hs ha hb)
    (triple_closed_totallyDisconnected M)
    (fun z ↦ Seams.triangleOnly_of_no_C4_C5 _ (h4 z) (NoC5.free M z))
    (isDiscrete_triangleAt H)
  exact connected_seam_triangle_false H
    (fun hc hs ha hb hlt hgt ↦ strict_crossing hc hs ha hb hlt hgt)
    (fun hw hbin hp hq hd ↦ binary_active_locally_monochrome hw hbin hp hq hd)
    (dist_circleMap_sixty o) regular_parent_exclusion
    (show TriangleAt M o i j k from ⟨hij.1, hjk.1, hki.1⟩)
    (pairArm_of_connectedComponentIn_nontrivial hij.2)
    (pairArm_of_connectedComponentIn_nontrivial hjk.2)
    (pairArm_of_connectedComponentIn_nontrivial hki.2)

end HNCat.Geometric
