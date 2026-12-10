import Submission.PacketFamily5
import Submission.PeelSparse25

/-! Use the same primary obstruction for the `3+1` mixed-packet branch. -/
namespace Erdos101.FinitePictures25

theorem Sparse.noExact (h : Sparse) : PacketFamily.NoExact := by
  intro E P _ _ D apart fixed target q X cap qi mem dist line κ hk hg
  obtain ⟨N,hN⟩ := h.no_exact κ hk
  obtain ⟨x,hx,⟨ex⟩,hd⟩ := hg N
  exact hN D apart fixed target q X cap qi mem dist line x hx hd ex

theorem Sparse.antiBalanced (h : Sparse) : PacketFamily.AntiBalanced :=
  PacketFamily.anti_balanced h.noExact

end Erdos101.FinitePictures25

#print axioms Erdos101.FinitePictures25.Sparse.antiBalanced
