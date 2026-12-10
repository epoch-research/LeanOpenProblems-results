import Submission.HNCat.ArmCollar
import Submission.HNCat.CollarGate
import Submission.HNCat.MoserSector
import Submission.HNCat.SeamBits

namespace HNCat
open Set Filter
open scoped Real Topology

/-- A connected triple-junction of a link triangle would give exactly six alternating
sectors of spares. The explicit spindle cannot be colored on the other three digits. -/
theorem connected_seam_triangle_false {M : OpenModel} {o : ℂ} {i j k : Digit}
    (H : TraceGeometry M) (cross : StrictCrossing M) (act : BinaryActivity M)
    (d60 : ∀ t : ℝ, dist (circleMap o 1 t) (circleMap o 1 (t + π/3)) = 1)
    (hp : RegularParentExclusion M) (cyc : TriangleAt M o i j k)
    (A : PairArm M o i j) (B : PairArm M o j k) (C : PairArm M o k i) : False := by
  obtain ⟨l,m,P⟩ := exists_triangleSpares cyc.1.1 cyc.2.1.1 cyc.2.2.1
  obtain ⟨T⟩ := exists_triangleTrace H cyc P
  obtain ⟨E,hE,hneg,collar⟩ := exists_binary_collars cross P A B C
  have sp := exists_seam_bits T E hE hneg (fun t ht hs ↦
    noJump_of_adjacent_collars T act d60 t (collar t ht) (collar _ hs))
  exact moser_sector_false T P sp hp

/-- Helper in the exact shape of the second conjunct of Seams.StrongLink. -/
theorem pairArm_of_connectedComponentIn_nontrivial {M : OpenModel} {o : ℂ} {i j : Digit} {K : Set ℂ}
    (h : (connectedComponentIn ((supp M i ∩ supp M j) ∩ K) o).Nontrivial) : PairArm M o i j := by
  let S := (supp M i ∩ supp M j) ∩ K
  have ho : o ∈ S := by
    by_contra hn
    rw [show (supp M i ∩ supp M j) ∩ K = S from rfl,
      connectedComponentIn_eq_empty hn] at h
    exact not_nontrivial_empty h
  exact ⟨_, isPreconnected_connectedComponentIn, mem_connectedComponentIn ho,
    (Set.Subset.trans (connectedComponentIn_subset S o) inter_subset_left), h⟩
end HNCat
